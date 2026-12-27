import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s34841 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506535) (lf 1098986069003206724) (lf 57349)) (node (lf 1035927981531652258) (lf 105565196386356) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 127556637982856) (lf 101161445752888) (lf 127556637982856) (lf 127556637982856)) (node (lf 7986913395) (lf 7748515297854340235284) (lf 7986913395) (lf 7986913395))) (node (node (lf 9814001136677396004875) (lf 107214597963816) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 133603213615283) (lf 113263388508236) (lf 133603213615283) (lf 133603213615283)) (node (lf 1513271052884099088) (lf 990902975072010314) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 70926889558125) (lf 891803992932794406) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1220629) (lf 138551552344150) (lf 1220629) (lf 1220629)) (node (lf 66524279136309) (lf 1004410478170505224) (lf 66524279136309) (lf 66524279136309)) (node (lf 12839492372788973043788) (lf 747672310303211528) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3293443) (lf 8560280135584721895466) (lf 3293443) (lf 3293443))) (node (node (lf 12684861595) (lf 98961684070440) (lf 12684861595) (lf 12684861595)) (node (lf 864795044787683484) (lf 1004403883113906214) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 15638257863) (lf 1044909887320621064) (lf 15638257863) (lf 15638257863)) (node (lf 3440961) (lf 8117477220718175928376) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597575) (lf 3506545) (lf 108858899562566) (lf 1597575)) (node (lf 3959808043) (lf 1135006070466052148) (lf 3959808043) (lf 3959808043)) (node (lf 120410282221707) (lf 103360469008444) (lf 120410282221707) (lf 120410282221707)) (node (lf 66528306159701) (lf 1098959680724140052) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13758603397) (lf 837768497676632116) (lf 13758603397) (lf 13758603397)) (node (lf 64324987412501) (lf 981897974504915022) (lf 64324987412501) (lf 64324987412501)) (node (lf 1089990970752647314) (lf 12818677840) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 141304224522429) (lf 6789203553321033809962) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1237015) (lf 100065222246416) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 74774039224328) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 9002776794681489833992) (lf 778327) (lf 778327)) (node (lf 3522833) (lf 9002857882564526833714) (lf 3522833) (lf 3522833))) (node (node (lf 221207) (lf 102260219002920) (lf 221207) (lf 221207)) (node (lf 11806492703664705601592) (lf 860288695306485802) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16175145189) (lf 6936723450620822208532) (lf 16175145189) (lf 16175145189)) (node (lf 3342663) (lf 9003056044246666379320) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1220741) (lf 3416479) (lf 990902975944425546) (lf 1220741)) (node (lf 11142328850567594852366) (lf 100061330178102) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132727140421) (lf 107758515519556) (lf 51132727140421) (lf 51132727140421)) (node (lf 1135041812513980596) (lf 765703201487142950) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13892706443) (lf 918841538850160698) (lf 13892706443) (lf 13892706443)) (node (lf 134702591025301) (lf 16912449620) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104422856248672278) (lf 120953527591004) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 909407) (lf 7305757423382114566186) (lf 909407) (lf 909407))) (node (node (lf 12416360585) (lf 1134992876326158364) (lf 12416360585) (lf 12416360585)) (node (lf 9224227823600260169882) (lf 860290892853379092) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 8560117987306438590472) (lf 1990887) (lf 1990887)) (node (lf 3195173) (lf 1044932977064804402) (lf 3195173) (lf 3195173))) (node (node (lf 1237135) (lf 1135019264605519912) (lf 1237135) (lf 1237135)) (node (lf 1630403) (lf 1004423674591936554) (lf 1630403) (lf 1630403)) (node (lf 8389533805) (lf 8560054943508725055508) (lf 8389533805) (lf 8389533805)) (node (lf 3293521) (lf 909830484191166524) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13355901063) (lf 1134996725959720976) (lf 1044950569519480914) (lf 13355901063)) (node (lf 12886327440) (lf 119859250413626) (lf 12886327440) (lf 12886327440)) (node (lf 131405532717255) (lf 1004413780866187334) (lf 131405532717255) (lf 131405532717255)) (node (lf 13872528070710259417144) (lf 9002839861568947552294) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1204243) (lf 981896882039767116) (lf 1204243) (lf 1204243)) (node (lf 135802102669491) (lf 120959097626716) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 6936642379230459625480) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105473) (lf 7748524317148222898218) (lf 2105473) (lf 2105473))) (node (node (lf 14698127515) (lf 112160655638556) (lf 14698127515) (lf 14698127515)) (node (lf 8389140541) (lf 1004418175557320724) (lf 8389140541) (lf 8389140541)) (node (lf 893029) (lf 8117450172732132589576) (lf 893029) (lf 893029)) (node (lf 3309875) (lf 8117414170323392626744) (lf 3309875) (lf 3309875))) (node (node (lf 1466531) (lf 1135039055815114792) (lf 1466531) (lf 1466531)) (node (lf 12027736546106338197510) (lf 1004413779524010034) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040714415) (lf 828743700665794580) (lf 16040714415) (lf 16040714415)) (node (lf 3539291) (lf 1044938474891575356) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 90119) (lf 3228009) (lf 9002956971651933814852) (lf 90119)) (node (lf 3825541159) (lf 918833285667848244) (lf 3825541159) (lf 3825541159)) (node (lf 50033081278475) (lf 990893079467360312) (lf 50033081278475) (lf 50033081278475)) (node (lf 7718199347) (lf 9002893894868871446548) (lf 7718199347) (lf 7718199347))) (node (node (lf 1663115) (lf 10939433000) (lf 1663115) (lf 1663115)) (node (lf 133603213598867) (lf 13690896460) (lf 133603213598867) (lf 133603213598867)) (node (lf 63227757764691) (lf 111057922941002) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727329235005) (lf 1044926379995037734) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10182981046450943836164) (lf 16107462768) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35737953542185) (lf 1004413776705437704) (lf 35737953542185) (lf 35737953542185)) (node (lf 12839492372788570325020) (lf 9002758780282980319240) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 3178761) (lf 9003056036550084984874) (lf 3178761) (lf 3178761))) (node (node (lf 12684894365) (lf 1080962874132037672) (lf 12684894365) (lf 12684894365)) (node (lf 1135011022429913244) (lf 1004411579695415334) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16577781959) (lf 8560235080896750436360) (lf 16577781959) (lf 16577781959)) (node (lf 3547567) (lf 990893079265935416) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3309941) (lf 990900776921169990) (lf 1597587)) (node (lf 129204361715851) (lf 131953475846196) (lf 129204361715851) (lf 129204361715851)) (node (lf 8634058124478226456770) (lf 990895278490615868) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68727329169461) (lf 9002956945263654748180) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 112160656195722) (lf 1080962877555081268) (lf 112160656195722) (lf 112160656195722)) (node (lf 4094074901) (lf 119860592590926) (lf 4094074901) (lf 4094074901)) (node (lf 51132995624981) (lf 134155384815696) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153060609606779068) (lf 8560090984400371990570) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1499287) (lf 9664364560) (lf 1499287) (lf 1499287)) (node (lf 138001394393267) (lf 1099000913752653832) (lf 138001394393267) (lf 138001394393267)) (node (lf 843877) (lf 801715505831755784) (lf 843877) (lf 843877)) (node (lf 3277077) (lf 7748515314347014651954) (lf 3277077) (lf 3277077))) (node (node (lf 778263) (lf 918839882200645672) (lf 778263) (lf 778263)) (node (lf 12953559225) (lf 882810541734133802) (lf 12953559225) (lf 12953559225)) (node (lf 7315742763) (lf 747678907372978196) (lf 7315742763) (lf 7315742763)) (node (lf 3260747) (lf 882808886426894396) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1006706695) (lf 3539325) (lf 990907372917112912) (lf 1006706695)) (node (lf 16040452267) (lf 12214517814) (lf 16040452267) (lf 16040452267)) (node (lf 12249124504285802504266) (lf 1004418178778546244) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 8121147447) (lf 9002776811174164250662) (lf 8121147447) (lf 8121147447))) (node (node (lf 7600842263877932630150) (lf 12483584058) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1098979476296319124) (lf 983126) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 67626206978123) (lf 1099000919389798492) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105583) (lf 8560136020396645777450) (lf 2105583) (lf 2105583))) (node (node (lf 1319049) (lf 98966515908636) (lf 1319049) (lf 1319049)) (node (lf 35738222026781) (lf 882786897200971796) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925315) (lf 7305757404690416893960) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 8560235103986494619698) (lf 3326245) (lf 3326245))) (node (node (lf 8191210140627507527822) (lf 119852807913512) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 55531042086981) (lf 93465736896554) (lf 55531042086981) (lf 55531042086981)) (node (lf 1957999) (lf 6936777493816350752788) (lf 1957999) (lf 1957999)) (node (lf 3227987) (lf 945859281344397372) (lf 3227987) (lf 3227987)))) (node (node (node (lf 22541129293831) (lf 837759151358033948) (lf 1098999263142969436) (lf 22541129293831)) (node (lf 131954281660560) (lf 918839885153534016) (lf 131954281660560) (lf 131954281660560)) (node (lf 999912930287337614) (lf 1004418178912763974) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8389615675) (lf 8560136018197622521894) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570453523) (lf 113262784593998) (lf 5570453523) (lf 5570453523)) (node (lf 100617327796375) (lf 1004384089891045384) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 666607517010395144) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658034801) (lf 909820588586516522) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698111115) (lf 1134992876326518812) (lf 14698111115) (lf 14698111115)) (node (lf 68723570810909) (lf 1044940126843371540) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443580645) (lf 7453376393276635529224) (lf 16443580645) (lf 16443580645)) (node (lf 3506487) (lf 7453367412465659838520) (lf 3506487) (lf 3506487))) (node (node (lf 1315106070263562244) (lf 11677630510) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 13893165191) (lf 990896933328093234) (lf 13893165191) (lf 13893165191)) (node (lf 62129856913489) (lf 828743702544842772) (lf 62129856913489) (lf 62129856913489)) (node (lf 3277149) (lf 891820485607211076) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1106053) (lf 3195245) (lf 1044942872938086468) (lf 1106053)) (node (lf 57728185999399) (lf 927840484922605620) (lf 57728185999399) (lf 57728185999399)) (node (lf 99739700883462732043010058) (lf 122607895412792) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16443662515) (lf 909808493958610964) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624369291) (lf 1597480) (lf 13624369291) (lf 13624369291)) (node (lf 8929061900174174208146) (lf 981896874993303628) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 102158438020456222141603906) (lf 1099000918181838922) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 114852675792889672658288700) (lf 945847188461338662) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10182981059645553156100) (lf 16912769148) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 11511056563710617616424) (lf 945860934235734024) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 139103053652125) (lf 7231889363602151653384) (lf 139103053652125) (lf 139103053652125)) (node (lf 3293449) (lf 8117396152626348228658) (lf 3293449) (lf 3293449))) (node (node (lf 14832345237) (lf 100061195714600) (lf 14832345237) (lf 14832345237)) (node (lf 516151) (lf 1004423674323501094) (lf 516151) (lf 516151)) (node (lf 66527500754985) (lf 990866692060708872) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260741) (lf 8117513249515194957880) (lf 3260741) (lf 3260741)))) (node (node (node (lf 73733) (lf 3449251) (lf 945866977925791818) (lf 73733)) (node (lf 1053944578863022218) (lf 7084387493895012302902) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8634058124478159274122) (lf 103361341546556) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 112434676543674628493180980) (lf 1044916484659019796) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3154255887) (lf 981884785264377910) (lf 3154255887) (lf 3154255887)) (node (lf 103916265447603) (lf 138552290541646) (lf 103916265447603) (lf 103916265447603)) (node (lf 64327672045637) (lf 1044957723190165586) (lf 64327672045637) (lf 64327672045637)) (node (lf 1056887) (lf 7305739408983605051434) (lf 1056887) (lf 1056887))) (node (node (lf 12416376981) (lf 9664659472) (lf 12416376981) (lf 12416376981)) (node (lf 102816351084699) (lf 765693306889125908) (lf 102816351084699) (lf 102816351084699)) (node (lf 942187) (lf 9002812823478508863496) (lf 942187) (lf 942187)) (node (lf 3440925) (lf 8117459203021131530290) (lf 3440925) (lf 3440925))) (node (node (lf 1319063) (lf 12885426216) (lf 1319063) (lf 1319063)) (node (lf 17248559289) (lf 909820589593149482) (lf 17248559289) (lf 17248559289)) (node (lf 16846250187) (lf 9002758786880050085908) (lf 16846250187) (lf 16846250187)) (node (lf 3490125) (lf 882808888305942588) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4765048839) (lf 3441023) (lf 1044956066809086032) (lf 4765048839)) (node (lf 96218744414351) (lf 105565599039546) (lf 96218744414351) (lf 96218744414351)) (node (lf 120960038027460) (lf 1044957722250641476) (lf 120960038027460) (lf 120960038027460)) (node (lf 135805928259766) (lf 9002812839971183280166) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1224996691971784712) (lf 1135009371618508858) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 31339772796967) (lf 138553095848026) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 1099005867393450088) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056431) (lf 882798990822244394) (lf 2056431) (lf 2056431))) (node (node (lf 1269787) (lf 7084387479601361141788) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 1004411578487455764) (lf 68723570860085) (lf 68723570860085)) (node (lf 8929278100447367282850) (lf 8117414143935113560072) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457321) (lf 990889781804892210) (lf 3457321) (lf 3457321))) (node (node (lf 1319069) (lf 138546787287080) (lf 1319069) (lf 1319069)) (node (lf 11953940561512599404548) (lf 1099000916034355242) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175194347) (lf 7748434233061047418900) (lf 16175194347) (lf 16175194347)) (node (lf 3408215) (lf 1098981670956695612) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1188972292462395396) (lf 10940022812) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 63225610018867) (lf 105561170018368) (lf 63225610018867) (lf 63225610018867)) (node (lf 62127843434573) (lf 108858899685446) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980599003) (lf 882796791798988838) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013707411) (lf 1135020368882270286) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 1004400582565707784) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398294557) (lf 666607518889443336) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050817) (lf 945849385739747370) (lf 17249050817) (lf 17249050817))) (node (node (lf 51131384569877) (lf 10469965852) (lf 51131384569877) (lf 51131384569877)) (node (lf 139101174472891) (lf 81371108990996) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892455) (lf 9002902895471056437256) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 8560172056890246201400) (lf 3359035) (lf 3359035))) (node (node (lf 10846928735012546469894) (lf 819754093865517108) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 13356277897) (lf 122607492759602) (lf 13356277897) (lf 13356277897)) (node (lf 13577312605488510992464) (lf 7453331363877431509012) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3514795) (lf 8117477227315245695044) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 8117477228414757322822) (lf 1597573)) (node (lf 7046766601) (lf 98961818550324) (lf 7046766601) (lf 7046766601)) (node (lf 120410416455883) (lf 1004410481660166204) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846315699) (lf 945837291111841812) (lf 16846315699) (lf 16846315699))) (node (node (lf 13758603403) (lf 878300895061114926) (lf 13758603403) (lf 13758603403)) (node (lf 31339638579221) (lf 13691191372) (lf 31339638579221) (lf 31339638579221)) (node (lf 102158438020456222074355730) (lf 120952655151184) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139105067245757) (lf 9003001991155533185062) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10537312389) (lf 85771570872336) (lf 10537312389) (lf 10537312389)) (node (lf 12953526455) (lf 1004423672310235144) (lf 12953526455) (lf 12953526455)) (node (lf 1135028616763637916) (lf 7748398197666958622728) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3408145) (lf 846774591849726002) (lf 3408145) (lf 3408145))) (node (node (lf 270363) (lf 1080963973643681832) (lf 270363) (lf 270363)) (node (lf 1564855) (lf 122606687453222) (lf 1564855) (lf 1564855)) (node (lf 13282196222757368004648) (lf 1098953083654602760) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3211591) (lf 8560280143281303289912) (lf 3211591) (lf 3211591)))) (node (node (node (lf 565253) (lf 3187075) (lf 1098989367538090058) (lf 565253)) (node (lf 7315365931) (lf 105565330604086) (lf 7315365931) (lf 7315365931)) (node (lf 59928820162635) (lf 891820484734795844) (lf 59928820162635) (lf 59928820162635)) (node (lf 138554908754148) (lf 6789167522324991524902) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9731956871) (lf 100066497855542) (lf 9731956871) (lf 9731956871)) (node (lf 134702859460787) (lf 1080983764853276756) (lf 134702859460787) (lf 134702859460787)) (node (lf 65426781003847) (lf 1099000918718709842) (lf 65426781003847) (lf 65426781003847)) (node (lf 1007727) (lf 8560118005998136262698) (lf 1007727) (lf 1007727))) (node (node (lf 1515671) (lf 864776894657396764) (lf 1515671) (lf 1515671)) (node (lf 7010609527555859234970) (lf 1004400583371014164) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990885) (lf 7453313342881852227592) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 909824988512075826) (lf 3359007) (lf 3359007))) (node (node (lf 1269911) (lf 112155958018088) (lf 1269911) (lf 1269911)) (node (lf 581699) (lf 945849386612178986) (lf 581699) (lf 581699)) (node (lf 7584194667) (lf 7231889370199221420052) (lf 7584194667) (lf 7584194667)) (node (lf 3178833) (lf 8117459208518689669180) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13355786375) (lf 1335363) (lf 1099005860212703312) (lf 13355786375)) (node (lf 12953444497) (lf 113262180548666) (lf 12953444497) (lf 12953444497)) (node (lf 61028331806791) (lf 1098986074036666436) (lf 61028331806791) (lf 61028331806791)) (node (lf 13872528070710259515496) (lf 828753596270444582) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1187983) (lf 13087801408) (lf 1187983) (lf 1187983)) (node (lf 93696104730989123407757334) (lf 122605479125012) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139035) (lf 6124985639985762959368) (lf 138003542139035) (lf 138003542139035)) (node (lf 1958111) (lf 882798992701292586) (lf 1958111) (lf 1958111))) (node (node (lf 6107389979) (lf 864776895999770652) (lf 6107389979) (lf 6107389979)) (node (lf 4362575925) (lf 81370236452884) (lf 4362575925) (lf 4362575925)) (node (lf 7047258181) (lf 7305793433487435923464) (lf 7047258181) (lf 7047258181)) (node (lf 3359023) (lf 1098976173398786098) (lf 3359023) (lf 3359023))) (node (node (lf 1581217) (lf 16107044904) (lf 1581217) (lf 1581217)) (node (lf 1026932878448541828) (lf 882803389875388466) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040943823) (lf 6936804515414115024916) (lf 16040943823) (lf 16040943823)) (node (lf 3391835) (lf 9002956967253887303740) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1187977) (lf 1135014318951071772) (lf 1187977) (lf 1187977)) (node (lf 102816619602099) (lf 131954281152576) (lf 102816619602099) (lf 102816619602099)) (node (lf 1513271052884099148) (lf 111057050402890) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 16846250203) (lf 9002893904764476096550) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013756563) (lf 138551552344148) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 846751503112175624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718556749) (lf 6936723444023752441864) (lf 68725718556749) (lf 68725718556749)) (node (lf 3187075) (lf 1098971775352045610) (lf 3187075) (lf 3187075))) (node (node (lf 10478164998020038606868) (lf 819754091852234792) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115557138589) (lf 1099000914557960212) (lf 106115557138589) (lf 106115557138589)) (node (lf 6912794663) (lf 909801898767892488) (lf 6912794663) (lf 6912794663)) (node (lf 3506491) (lf 8117459206319666413624) (lf 3506491) (lf 3506491))) (node (node (lf 127005875364007) (lf 8855274923874838855732) (lf 127005875364007) (lf 127005875364007)) (node (lf 1908933) (lf 882810542673657912) (lf 1908933) (lf 1908933)) (node (lf 16175194345) (lf 846758101054357524) (lf 16175194345) (lf 16175194345)) (node (lf 3260771) (lf 945863679390908484) (lf 3260771) (lf 3260771)))))) (node (node (node (node (node (lf 90117) (lf 3539303) (lf 8117513256112264724548) (lf 90117)) (node (lf 1035923583015338118) (lf 8855301945472603127860) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 122607895183416) (lf 1663051) (lf 1663051)) (node (lf 8255348851) (lf 8117450179329202356244) (lf 8255348851) (lf 8255348851))) (node (node (lf 1171595) (lf 102265520603176) (lf 1171595) (lf 1171595)) (node (lf 102816619585683) (lf 8855365009061525962828) (lf 102816619585683) (lf 102816619585683)) (node (lf 1513271052884082704) (lf 1004423676739420234) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 70926889492573) (lf 909818389563260966) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 46732801122323) (lf 14631067738) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737953558569) (lf 891787499385962504) (lf 35737953558569) (lf 35737953558569)) (node (lf 12839352759550854397980) (lf 8117315064743311228936) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3318163) (lf 990885383758381098) (lf 3318163) (lf 3318163))) (node (node (lf 14832345243) (lf 98961818288168) (lf 14832345243) (lf 14832345243)) (node (lf 1135012671898730676) (lf 1004406082137194534) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 15638257831) (lf 74774039101448) (lf 15638257831) (lf 15638257831)) (node (lf 3473729) (lf 8560199078488010473528) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1204363) (lf 3539313) (lf 1098987168514834502) (lf 1204363)) (node (lf 7181033515) (lf 981883680853770292) (lf 7181033515) (lf 7181033515)) (node (lf 129206375243915) (lf 122608163618876) (lf 129206375243915) (lf 129206375243915)) (node (lf 68727597867093) (lf 8117513229723985657876) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85771571773572) (lf 107214463991860) (lf 85771571773572) (lf 85771571773572)) (node (lf 4094107701) (lf 13825114190) (lf 4094107701) (lf 4094107701)) (node (lf 1089990970752647314) (lf 7248535632) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139104664395965) (lf 6936777505910978658346) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5838921751) (lf 105562780467216) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 122604674187272) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 6789203534629336137736) (lf 778319) (lf 778319)) (node (lf 3424531) (lf 7305793456577180106802) (lf 3424531) (lf 3424531))) (node (node (lf 221199) (lf 981886979388424232) (lf 221199) (lf 221199)) (node (lf 96718788228421268288241696) (lf 1004403883382341674) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131957033582820) (lf 7231871355800711905300) (lf 131957033582820) (lf 131957033582820)) (node (lf 3162443) (lf 1098979471933669432) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1613957) (lf 3441021) (lf 9003002010946742485066) (lf 1613957)) (node (lf 11142328850567594819598) (lf 12214501430) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928820162629) (lf 122608700489796) (lf 59928820162629) (lf 59928820162629)) (node (lf 138554908639412) (lf 8117333095634495160358) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 11745222791) (lf 927843788759089210) (lf 11745222791) (lf 11745222791)) (node (lf 134702859460757) (lf 1135039055815114836) (lf 134702859460757) (lf 134702859460757)) (node (lf 12618104422856248573974) (lf 122610311331932) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 115457138689183988937637950) (lf 7453331375972059414570) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1220745) (lf 6862999529118679597084) (lf 1220745) (lf 1220745)) (node (lf 1548349) (lf 846758100181942292) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 828737105475076104) (lf 1892547) (lf 1892547)) (node (lf 3227941) (lf 97863783284786) (lf 3227941) (lf 3227941))) (node (node (lf 1564823) (lf 13825065000) (lf 1564823) (lf 1564823)) (node (lf 1663171) (lf 1044928579018416170) (lf 1663171) (lf 1663171)) (node (lf 7584194637) (lf 765693307761541140) (lf 7584194637) (lf 7584194637)) (node (lf 3342673) (lf 8117477222917199183932) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13356032135) (lf 89620666974236) (lf 9003056058540317540434) (lf 13356032135)) (node (lf 16107700398) (lf 12483231802) (lf 16107700398) (lf 16107700398)) (node (lf 113813078204559) (lf 108858027147334) (lf 113813078204559) (lf 113813078204559)) (node (lf 13872528070710125199416) (lf 7305757421183091310630) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 3422724115) (lf 13691543628) (lf 3422724115) (lf 3422724115)) (node (lf 101717107859607) (lf 127558314950719) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191345281055680184474) (lf 7231790284410349322248) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658067577) (lf 8117459198623085019178) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550627475) (lf 8043708243428550230044) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311901) (lf 990896931314827284) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564549) (lf 8560172030501967134728) (lf 7852564549) (lf 7852564549)) (node (lf 3326259) (lf 8560136028093227171896) (lf 3326259) (lf 3326259))) (node (node (lf 434217) (lf 138546787581992) (lf 434217) (lf 434217)) (node (lf 12027736550504384708614) (lf 97862910869554) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8855513644349823500462) (lf 7748461254658811691028) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3178845) (lf 9003056046445689634876) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 155655) (lf 3309929) (lf 8560280149878373056580) (lf 155655)) (node (lf 2751782921) (lf 112162266251316) (lf 2751782921) (lf 2751782921)) (node (lf 58829174300683) (lf 1004423675531460664) (lf 58829174300683) (lf 58829174300683)) (node (lf 16577896691) (lf 891794095449096212) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476787339) (lf 13086933032) (lf 11476787339) (lf 11476787339)) (node (lf 6863008549520194945170) (lf 1080976068271833164) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 63228026200147) (lf 122609103372362) (lf 63228026200147) (lf 63228026200147)) (node (lf 68726792364093) (lf 91266713518118) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10182981059645553156114) (lf 16107724912) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 66524816023605) (lf 105012487913480) (lf 66524816023605) (lf 66524816023605)) (node (lf 139103053766861) (lf 6567806576947399835656) (lf 139103053766861) (lf 139103053766861)) (node (lf 3211529) (lf 6936804531906789441586) (lf 3211529) (lf 3211529))) (node (node (lf 14832378013) (lf 1135006070465789992) (lf 14832378013) (lf 14832378013)) (node (lf 1135012671898681500) (lf 1004413778718703654) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 16577781927) (lf 945830695786921992) (lf 16577781927) (lf 16577781927)) (node (lf 3178821) (lf 1044936275599687736) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 9003002008747719229510) (lf 7158066364012550996100)) (node (lf 837765199679471754) (lf 12080578612) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8043708269824413548682) (lf 1004423675799896124) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 112434676557187077582389300) (lf 8560280123490093989908) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 112160656146564) (lf 1135014320561684532) (lf 112160656146564) (lf 112160656146564)) (node (lf 7852236853) (lf 8855419053356566134862) (lf 7852236853) (lf 7852236853)) (node (lf 64327135158341) (lf 990907373118521426) (lf 64327135158341) (lf 64327135158341)) (node (lf 1139548161054572732) (lf 9002812842170206535722) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12282159251) (lf 9664380944) (lf 12282159251) (lf 12282159251)) (node (lf 103916399583387) (lf 747678908379611156) (lf 103916399583387) (lf 103916399583387)) (node (lf 942181) (lf 7748434226463977652232) (lf 942181) (lf 942181)) (node (lf 3293461) (lf 8117450195821876772914) (lf 3293461) (lf 3293461))) (node (node (lf 778255) (lf 105558753935400) (lf 778255) (lf 778255)) (node (lf 12953559201) (lf 882798991828877354) (lf 12953559201) (lf 12953559201)) (node (lf 7181262891) (lf 7748380189865518874644) (lf 7181262891) (lf 7181262891)) (node (lf 3293515) (lf 7748515319844572790844) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1543577607) (lf 3359103) (lf 1044950569250865232) (lf 1543577607)) (node (lf 11745419407) (lf 12214796342) (lf 11745419407) (lf 11745419407)) (node (lf 13758980293) (lf 990899676537126980) (lf 13758980293) (lf 13758980293)) (node (lf 7986667575) (lf 801731998506172454) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 13087752250) (lf 1187857) (lf 1187857)) (node (lf 1098981675319574676) (lf 16912449622) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 51133398212635) (lf 127550597431391) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105567) (lf 846770195682263082) (lf 2105567) (lf 2105567))) (node (node (lf 1515681) (lf 8855247889082935050268) (lf 1515681) (lf 1515681)) (node (lf 68723839311931) (lf 1004410478975811604) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925283) (lf 7453331357280361742344) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 945853785531105330) (lf 3162407) (lf 3162407))) (node (node (lf 2214830097) (lf 688168) (lf 2214830097) (lf 2214830097)) (node (lf 46734412128261) (lf 122606955888682) (lf 46734412128261) (lf 46734412128261)) (node (lf 7584211023) (lf 7231925398996240449556) (lf 7584211023) (lf 7584211023)) (node (lf 3277139) (lf 990895278289190972) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9740061023700435124228) (lf 864780749122306076) (lf 1099005860212736104) (lf 9740061023700435124228)) (node (lf 16107700368) (lf 9298077853035035983936) (lf 16107700368) (lf 16107700368)) (node (lf 1071978770998050958) (lf 1004423676470984774) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8255135803) (lf 846767996659007526) (lf 8255135803) (lf 8255135803))) (node (node (lf 82814444134824463330082835) (lf 981897981551394894) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135801968418983) (lf 1004393985495842824) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 7748299118475156291592) (lf 1810525) (lf 1810525)) (node (lf 8658034753) (lf 8560199070791429079082) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698373275) (lf 10469687324) (lf 14698373275) (lf 14698373275)) (node (lf 8389107741) (lf 1044916484390510612) (lf 8389107741) (lf 8389107741)) (node (lf 15638241477) (lf 891787498379329544) (lf 15638241477) (lf 15638241477)) (node (lf 3522871) (lf 882806687403638840) (lf 3522871) (lf 3522871))) (node (node (lf 1368103) (lf 11677646894) (lf 1368103) (lf 1368103)) (node (lf 1035941177349128326) (lf 1004423675128807474) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129722695761) (lf 9002839851673342902292) (lf 62129722695761) (lf 62129722695761)) (node (lf 3293533) (lf 9002902928456405270596) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 9003056050843736145988) (lf 1138821)) (node (lf 57727112241161) (lf 927840485056823348) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291179273090748661770) (lf 1099000916973879352) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577880275) (lf 7748542319452104507412) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624500363) (lf 131952334995496) (lf 13624500363) (lf 13624500363)) (node (lf 8929061901273685835922) (lf 13690912844) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102157552558725185994768402) (lf 115454224498751) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 114852675792889672121417788) (lf 9002956955159259398182) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537312403) (lf 16913031292) (lf 10537312403) (lf 10537312403)) (node (lf 11511308769138242388008) (lf 945830694914506760) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 138553297944780) (lf 7305676339897124077576) (lf 138553297944780) (lf 138553297944780)) (node (lf 3326217) (lf 8560118010396182773810) (lf 3326217) (lf 3326217))) (node (node (lf 121508719730837) (lf 100061329932328) (lf 121508719730837) (lf 121508719730837)) (node (lf 516143) (lf 1044957720237375526) (lf 516143) (lf 516143)) (node (lf 66528037642281) (lf 9003001974662858768392) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293509) (lf 8560235107285029503032) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630585349) (lf 3473785) (lf 990902974870585418) (lf 4630585349)) (node (lf 8633913991695749628042) (lf 837769591886659638) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1679437) (lf 122608163848252) (lf 1679437) (lf 1679437)) (node (lf 112434676557187076642734132) (lf 9003056024455457079316) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 5301739535) (lf 12215148598) (lf 5301739535) (lf 5301739535)) (node (lf 101716973740181) (lf 119852807929940) (lf 101716973740181) (lf 101716973740181)) (node (lf 51132995510293) (lf 115455969452114) (lf 51132995510293) (lf 51132995510293)) (node (lf 1056879) (lf 828755795293700138) (lf 1056879) (lf 1056879))) (node (node (lf 1237141) (lf 138548129792016) (lf 1237141) (lf 1237141)) (node (lf 138001260109995) (lf 1004396185324437524) (lf 138001260109995) (lf 138001260109995)) (node (lf 13060808272824844976194) (lf 6936804508817045258248) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3473693) (lf 8560181060790966075442) (lf 3473693) (lf 3473693))) (node (node (lf 1319055) (lf 105561169854504) (lf 1319055) (lf 1319055)) (node (lf 9445602264933595545760) (lf 1004413778987139114) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16846250155) (lf 6567806583544469602324) (lf 16846250155) (lf 16846250155)) (node (lf 3539277) (lf 9002893916859104002108) (lf 3539277) (lf 3539277)))) (node (node (node (lf 9597689991) (lf 3473791) (lf 120953527566416) (lf 9597689991)) (node (lf 131403384971431) (lf 8855301948771138011194) (lf 131403384971431) (lf 131403384971431)) (node (lf 1695823) (lf 107764958199876) (lf 1695823) (lf 1695823)) (node (lf 66528440393785) (lf 6936804525309719674918) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1225023080250851336) (lf 1135014320964337722) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 65424633258023) (lf 16107110512) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439179) (lf 134153237332076) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056415) (lf 7748515309948968140842) (lf 2056415) (lf 2056415))) (node (node (lf 3959660571) (lf 102265050841116) (lf 3959660571) (lf 3959660571)) (node (lf 4094124061) (lf 909832138022010900) (lf 4094124061) (lf 4094124061)) (node (lf 1876069) (lf 8560136001704948105224) (lf 1876069) (lf 1876069)) (node (lf 3506473) (lf 9003001997752602951730) (lf 3506473) (lf 3506473))) (node (node (lf 10805813393) (lf 704552) (lf 10805813393) (lf 10805813393)) (node (lf 11953940565910645915652) (lf 1004403883919212594) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175194343) (lf 8560090972305744085012) (lf 16175194343) (lf 16175194343)) (node (lf 3424599) (lf 8117513251714218213436) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1188972292932182020) (lf 13087506460) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 11289920815357227335731) (lf 1135012667535818816) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 44535523155985) (lf 122608834936902) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980598971) (lf 7748515307749944885286) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161191059) (lf 1335380) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 860288693024784392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605901) (lf 9002677715489687502856) (lf 68725718605901) (lf 68725718605901)) (node (lf 17248952513) (lf 990885382684540970) (lf 17248952513) (lf 17248952513))) (node (node (lf 10478020867438799962132) (lf 138548935098396) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 103916399665309) (lf 122605479493652) (lf 103916399665309) (lf 103916399665309)) (node (lf 7986815079) (lf 909801896888844296) (lf 7986815079) (lf 7986815079)) (node (lf 3391803) (lf 882806689282687032) (lf 3391803) (lf 3391803))) (node (node (lf 10847144907794660253702) (lf 100067638165556) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1908935) (lf 1098983324385181746) (lf 1908935) (lf 1908935)) (node (lf 13577380161132323242064) (lf 846758099175309332) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3162467) (lf 8560199085085080240196) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1138823) (lf 3441009) (lf 909835983628353606) (lf 1138823)) (node (lf 57728185999369) (lf 981883680853753908) (lf 57728185999369) (lf 57728185999369)) (node (lf 129206509478091) (lf 1004411581171810364) (lf 129206509478091) (lf 129206509478091)) (node (lf 16309182643) (lf 990873288056635412) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537279621) (lf 11678277678) (lf 10537279621) (lf 10537279621)) (node (lf 4094074931) (lf 138552156323916) (lf 4094074931) (lf 4094074931)) (node (lf 133055538421954) (lf 122610311200848) (lf 133055538421954) (lf 133055538421954)) (node (lf 139105067049149) (lf 1044926380263669798) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12147990677) (lf 864770297587630096) (lf 12147990677) (lf 12147990677)) (node (lf 12953526453) (lf 1044909887320743944) (lf 12953526453) (lf 12953526453)) (node (lf 138553297830044) (lf 8117333079141820743688) (lf 138553297830044) (lf 138553297830044)) (node (lf 3440913) (lf 8117414167024857743410) (lf 3440913) (lf 3440913))) (node (node (lf 270359) (lf 100063611633704) (lf 270359) (lf 270359)) (node (lf 1564847) (lf 1098969576328912934) (lf 1564847) (lf 1564847)) (node (lf 13282196226605860044840) (lf 6272640663966070390804) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3227975) (lf 990893080339775544) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122437) (lf 3219847) (lf 8117513259410799607882) (lf 1122437)) (node (lf 892989) (lf 864791192066850870) (lf 892989) (lf 892989)) (node (lf 51132458688581) (lf 1004411581708681284) (lf 51132458688581) (lf 51132458688581)) (node (lf 1135041812513980596) (lf 6936741474914936373286) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11745239183) (lf 1135007172595253302) (lf 11745239183) (lf 11745239183)) (node (lf 134702322573461) (lf 1135026961187029076) (lf 134702322573461) (lf 134702322573461)) (node (lf 47834326425623) (lf 1044956066809110620) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007711) (lf 828755797172748330) (lf 1007711) (lf 1007711))) (node (node (lf 10805747849) (lf 918820090991149084) (lf 10805747849) (lf 10805747849)) (node (lf 9224227824150620029098) (lf 860288693830090772) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876163) (lf 828737103596027912) (lf 1876163) (lf 1876163)) (node (lf 3440927) (lf 9002920932959310135346) (lf 3440927) (lf 3440927))) (node (node (lf 1269903) (lf 13690830888) (lf 1269903) (lf 1269903)) (node (lf 614467) (lf 1004418177033715754) (lf 614467) (lf 614467)) (node (lf 8389501035) (lf 7453250299084138692628) (lf 8389501035) (lf 8389501035)) (node (lf 3211601) (lf 8560181066288524214332) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11208351879) (lf 864780748316999696) (lf 134148204101712) (lf 11208351879)) (node (lf 16174817455) (lf 12482936890) (lf 16174817455) (lf 16174817455)) (node (lf 61028197556295) (lf 1098986069003329604) (lf 61028197556295) (lf 61028197556295)) (node (lf 113643749955258445950943288) (lf 8117396146029278461990) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10805715081) (lf 1080969474624847936) (lf 10805715081) (lf 10805715081)) (node (lf 93696104730988573316399126) (lf 122606687084582) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 120410684874907) (lf 6272559592575707807752) (lf 120410684874907) (lf 120410684874907)) (node (lf 1958079) (lf 9002893906963499352106) (lf 1958079) (lf 1958079))) (node (node (lf 10537361555) (lf 105563585773596) (lf 10537361555) (lf 10537361555)) (node (lf 35738221977629) (lf 122605479264276) (lf 35738221977629) (lf 35738221977629)) (node (lf 860261) (lf 7453367386077380771848) (lf 860261) (lf 860261)) (node (lf 3457327) (lf 7231970454783723536440) (lf 3457327) (lf 3457327))) (node (node (lf 12953329809) (lf 983080) (lf 12953329809) (lf 12953329809)) (node (lf 1630279) (lf 1004410480989077554) (lf 1630279) (lf 1630279)) (node (lf 16040943791) (lf 7231952420594004721684) (lf 16040943791) (lf 16040943791)) (node (lf 3440987) (lf 8560280145480326545468) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1138699) (lf 98966985670696) (lf 1138699) (lf 1138699)) (node (lf 100617462112403) (lf 12885884992) (lf 100617462112403) (lf 100617462112403)) (node (lf 1513254010252525584) (lf 122609103142986) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 16846250171) (lf 891803991053746214) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161240211) (lf 119859854393430) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 1004406080123928584) (lf 1515577) (lf 1515577)) (node (lf 51132995575837) (lf 7231871349203642138632) (lf 51132995575837) (lf 51132995575837)) (node (lf 3195139) (lf 8117513241818613563434) (lf 3195139) (lf 3195139))) (node (node (lf 10478164998020239958036) (lf 837768490630152232) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 139101174472885) (lf 860280998456541222) (lf 139101174472885) (lf 139101174472885)) (node (lf 108203214782563847118569510) (lf 9002920909869565952008) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3350935) (lf 8560181064089500958776) (lf 3350935) (lf 3350935))) (node (node (lf 127005338427527) (lf 9297996781644673400884) (lf 127005338427527) (lf 127005338427527)) (node (lf 1613961) (lf 1004410481391730744) (lf 1613961) (lf 1613961)) (node (lf 17248952553) (lf 9002857866071852417044) (lf 17248952553) (lf 17248952553)) (node (lf 3309923) (lf 990899676335702084) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 155653) (lf 3178857) (lf 8560235113882099269700) (lf 155653)) (node (lf 1035927981061849222) (lf 9298023803242437673012) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50033081294923) (lf 945860937456959544) (lf 50033081294923) (lf 50033081294923)) (node (lf 7852679251) (lf 8560172037099036901396) (lf 7852679251) (lf 7852679251))) (node (node (lf 1269899) (lf 105564055535656) (lf 1269899) (lf 1269899)) (node (lf 133603213631667) (lf 112155958083660) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728595) (lf 1044946171204460618) (lf 1728595) (lf 1728595)) (node (lf 68727329366109) (lf 909818391442309158) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 46732801187861) (lf 14631329882) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524816023607) (lf 1004411577682149384) (lf 66524816023607) (lf 66524816023607)) (node (lf 12839492372788972978204) (lf 8560036922513145774088) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3326211) (lf 9003001993354556440618) (lf 3326211) (lf 3326211))) (node (node (lf 121508719730843) (lf 981883680853491752) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808194401697948) (lf 882796792805621798) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16040911047) (lf 1098953083654373384) (lf 16040911047) (lf 16040911047)) (node (lf 3506497) (lf 909828287046959160) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335435) (lf 3178869) (lf 8117513257211776352326) (lf 1335435)) (node (lf 102816082649227) (lf 12080300084) (lf 102816082649227) (lf 102816082649227)) (node (lf 129207314800843) (lf 945859282216828988) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727597867061) (lf 8560235087493820203028) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 918820095555354756) (lf 12080930868) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 3825639445) (lf 1135020364117213262) (lf 3825639445) (lf 3825639445)) (node (lf 51132995625029) (lf 14966161488) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153060609606975708) (lf 7231925411090868355114) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1237139) (lf 112159850332176) (lf 1237139) (lf 1237139)) (node (lf 103916399648939) (lf 1098983321566609416) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827035) (lf 6936777487219280986120) (lf 1827035) (lf 1827035)) (node (lf 3490067) (lf 7453367409167124955186) (lf 3490067) (lf 3490067))) (node (node (lf 778267) (lf 12482723880) (lf 778267) (lf 778267)) (node (lf 11806492703664705601568) (lf 860290894329774122) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925227) (lf 7305658332095684329492) (lf 1925227) (lf 1925227)) (node (lf 3195211) (lf 7305793462074738245692) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221666949) (lf 3473789) (lf 1044946171472969802) (lf 13221666949)) (node (lf 11745452199) (lf 100063611879478) (lf 11745452199) (lf 11745452199)) (node (lf 59929625501773) (lf 945863686705791044) (lf 59929625501773) (lf 59929625501773)) (node (lf 2023543) (lf 8560054953404329705510) (lf 2023543) (lf 2023543))) (node (node (lf 13892706439) (lf 927848738104918074) (lf 13892706439) (lf 13892706439)) (node (lf 846777897163571348) (lf 14630469718) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1794139) (lf 1098999263142838335) (lf 1794139) (lf 1794139)) (node (lf 2105595) (lf 846770193803214890) (lf 2105595) (lf 2105595))) (node (node (lf 1515669) (lf 7084360458003596869660) (lf 1515669) (lf 1515669)) (node (lf 35738222026805) (lf 1004406080929234964) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892515) (lf 9002839845076273135624) (lf 1892515) (lf 1892515)) (node (lf 3260709) (lf 1098976173398556722) (lf 3260709) (lf 3260709))) (node (node (lf 1826967) (lf 1080977167783411752) (lf 1826967) (lf 1826967)) (node (lf 1728707) (lf 1044957720505810986) (lf 1728707) (lf 1728707)) (node (lf 8389501005) (lf 9002776801278559600660) (lf 8389501005) (lf 8389501005)) (node (lf 3162451) (lf 8560199080687033729084) (lf 3162451) (lf 3162451)))) (node (node (node (lf 7305658333200028598407) (lf 810737553593761820) (lf 1098993765584830546) (lf 7305658333200028598407)) (node (lf 16107552912) (lf 138550948364346) (lf 16107552912) (lf 16107552912)) (node (lf 131405532717199) (lf 122608834707526) (lf 131405532717199) (lf 131405532717199)) (node (lf 2056315) (lf 846767994779959334) (lf 2056315) (lf 2056315))) (node (node (lf 5570207763) (lf 13691805772) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669479) (lf 12818677855) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 7305577260705321746440) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067569) (lf 8560181056392919564330) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111123) (lf 113260167282716) (lf 14698111123) (lf 14698111123)) (node (lf 4094074909) (lf 990873288258060308) (lf 4094074909) (lf 4094074909)) (node (lf 958565) (lf 882780301003620360) (lf 958565) (lf 958565)) (node (lf 3359031) (lf 846777892263657528) (lf 3359031) (lf 3359031))) (node (node (lf 335877) (lf 810743596075876398) (lf 335877) (lf 335877)) (node (lf 98531217821735768159698950) (lf 122607492530226) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974385) (lf 8117396136133673811988) (lf 1974385) (lf 1974385)) (node (lf 3195229) (lf 1098981670956924988) (lf 3195229) (lf 3195229))))) (node (node (node (node (lf 155659) (lf 3342697) (lf 990899677409542212) (lf 155659)) (node (lf 7046766631) (lf 8855355988668131672116) (lf 7046766631) (lf 7046766631)) (node (lf 58829979607051) (lf 1044957721445335096) (lf 58829979607051) (lf 58829979607051)) (node (lf 16846332147) (lf 8560181044298291658772) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624270987) (lf 119857706909736) (lf 13624270987) (lf 13624270987)) (node (lf 8929061901273753084066) (lf 112158239785036) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 63228026216531) (lf 1098989372571549770) (lf 63228026216531) (lf 63228026216531)) (node (lf 114852675792889672658419804) (lf 1098969576328790054) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10182981059645083369476) (lf 1335416) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524279119913) (lf 74773166686216) (lf 66524279119913) (lf 66524279119913)) (node (lf 121510733389981) (lf 6789167505832317108232) (lf 121510733389981) (lf 121510733389981)) (node (lf 3227913) (lf 828760193340211250) (lf 3227913) (lf 3227913))) (node (node (lf 121508719763613) (lf 864791188308672552) (lf 121508719763613) (lf 121508719763613)) (node (lf 532543) (lf 122606687223846) (lf 532543) (lf 532543)) (node (lf 15503777959) (lf 9002956938666584981512) (lf 15503777959) (lf 15503777959)) (node (lf 3195205) (lf 101162318168120) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1089541) (lf 3375481) (lf 1044943972449714246) (lf 1089541)) (node (lf 1053944579064422562) (lf 138550545711156) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8634004080183119200394) (lf 1044938474623066172) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 112434676557187077582258228) (lf 990873289130475540) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 112160656195716) (lf 837769597188259894) (lf 112160656195716) (lf 112160656195716)) (node (lf 64325524299797) (lf 131955220676686) (lf 64325524299797) (lf 64325524299797)) (node (lf 46734814781461) (lf 1004423677276291154) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153060609204125884) (lf 6936804527508742930474) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12282159239) (lf 119856431841296) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393259) (lf 1004393986301149204) (lf 138001394393259) (lf 138001394393259)) (node (lf 876647) (lf 8117369107938839773192) (lf 876647) (lf 876647)) (node (lf 3326229) (lf 882803390747803698) (lf 3326229) (lf 3326229))) (node (node (lf 86441664369572614215221262) (lf 105558888153128) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 17248559293) (lf 1004410480452206634) (lf 17248559293) (lf 17248559293)) (node (lf 16040943819) (lf 8560036929110215540756) (lf 16040943819) (lf 16040943819)) (node (lf 3342667) (lf 8117450201319434911804) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2617319431) (lf 3383707) (lf 115455969345616) (lf 2617319431)) (node (lf 16040452263) (lf 138550679928886) (lf 16040452263) (lf 16040452263)) (node (lf 14832738507) (lf 1004423676336767044) (lf 14832738507) (lf 14832738507)) (node (lf 16577880247) (lf 7748434242956652068902) (lf 16577880247) (lf 16577880247))) (node (node (lf 44531361898505) (lf 1080966176089964602) (lf 44531361898505) (lf 44531361898505)) (node (lf 1098981675520925844) (lf 131956025983066) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 104575551798932480008470554) (lf 127558314983528) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105535) (lf 7305793452179133595690) (lf 2105535) (lf 2105535))) (node (node (lf 1515657) (lf 9297969746852769595420) (lf 1515657) (lf 1515657)) (node (lf 4094124085) (lf 891817739512496148) (lf 4094124085) (lf 4094124085)) (node (lf 1990851) (lf 846751502105542664) (lf 1990851) (lf 1990851)) (node (lf 3309863) (lf 9002956961756329164850) (lf 3309863) (lf 3309863))) (node (node (lf 4362346525) (lf 131948912214056) (lf 4362346525) (lf 4362346525)) (node (lf 11953940565911115702338) (lf 1098983323848310826) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7584210991) (lf 7305712375291212873748) (lf 7584210991) (lf 7584210991)) (node (lf 3293523) (lf 1044938474622943292) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1188959098322862084) (lf 927831143905607708) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1466419) (lf 113262583201856) (lf 1466419) (lf 1466419)) (node (lf 1071978770998018190) (lf 1044943972181205062) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980599027) (lf 9002857875967457067046) (lf 16980599027) (lf 16980599027))) (node (node (lf 10134659219) (lf 13825761358) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418967) (lf 860280996443275272) (lf 135801968418967) (lf 135801968418967)) (node (lf 51133398294605) (lf 8117233999950018412552) (lf 51133398294605) (lf 51133398294605)) (node (lf 8657969217) (lf 909820590465564714) (lf 8657969217) (lf 8657969217))) (node (node (lf 8043618171440365453450) (lf 119857237147676) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557187765) (lf 1044957719029415956) (lf 106115557187765) (lf 106115557187765)) (node (lf 16443547845) (lf 8560181037701221892104) (lf 16443547845) (lf 16443547845)) (node (lf 3211577) (lf 7748515317645549535288) (lf 3211577) (lf 3211577))) (node (node (lf 30239724216359) (lf 9298239972726016966702) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630405) (lf 1044957721042681906) (lf 1630405) (lf 1630405)) (node (lf 70926084186193) (lf 7231970434992514236436) (lf 70926084186193) (lf 70926084186193)) (node (lf 3342685) (lf 909834882237677636) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1098986069003436100) (lf 1204357)) (node (lf 3825541129) (lf 8043708256622689763380) (lf 3825541129) (lf 3825541129)) (node (lf 99740291233316286277107722) (lf 882810542942093372) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577880243) (lf 909808495837659156) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537279627) (lf 10939727912) (lf 10537279627) (lf 10537279627)) (node (lf 1482805) (lf 119860458373196) (lf 1482805) (lf 1482805)) (node (lf 102158438002440724053245970) (lf 115455096930384) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 114852675792886373586534460) (lf 8560280133385698639910) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12147925139) (lf 1135039058432458864) (lf 12147925139) (lf 12147925139)) (node (lf 106115288719541) (lf 1004418174752014344) (lf 106115288719541) (lf 106115288719541)) (node (lf 121510666272924) (lf 7453250292487068925960) (lf 121510666272924) (lf 121510666272924)) (node (lf 3440907) (lf 828760195219259442) (lf 3440907) (lf 3440907))) (node (node (lf 14832607389) (lf 981884780365135912) (lf 14832607389) (lf 14832607389)) (node (lf 1581247) (lf 105014501408806) (lf 1581247) (lf 1581247)) (node (lf 13282196226605860044900) (lf 1044909887589253128) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3342661) (lf 945857084065988664) (lf 3342661) (lf 3342661)))) (node (node (node (lf 172037) (lf 3506553) (lf 1044946171204337738) (lf 172037)) (node (lf 499755) (lf 7527136373262611120182) (lf 499755) (lf 499755)) (node (lf 44535388921925) (lf 1098981670956818492) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104664576181) (lf 1098959680724369428) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5301985295) (lf 13087719478) (lf 5301985295) (lf 5301985295)) (node (lf 134702591025331) (lf 704596) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327672045589) (lf 122609640243282) (lf 64327672045589) (lf 64327672045589)) (node (lf 1056863) (lf 7748461266753439596586) (lf 1056863) (lf 1056863))) (node (node (lf 12416376969) (lf 810733698323644444) (lf 12416376969) (lf 12416376969)) (node (lf 138001260109979) (lf 860285395295158292) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892581) (lf 7231952413996934955016) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 9002902918560800620594) (lf 3490077) (lf 3490077))) (node (node (lf 1564833) (lf 1135012667535654952) (lf 1564833) (lf 1564833)) (node (lf 1597507) (lf 105014769614890) (lf 1597507) (lf 1597507)) (node (lf 15772246187) (lf 6789167512429386874900) (lf 15772246187) (lf 15772246187)) (node (lf 3359055) (lf 891816085681651772) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10134560903) (lf 3506559) (lf 1098999263142838352) (lf 10134560903)) (node (lf 131403384971407) (lf 9298023806540972556346) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535523139655) (lf 107759388057668) (lf 44535523139655) (lf 44535523139655)) (node (lf 70926621122617) (lf 7231952430489609371686) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1225023081257508878) (lf 927847087293972544) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 93696104730989123407855654) (lf 138554572243056) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003542139083) (lf 134148204101727) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023663) (lf 8117450191423830261802) (lf 2023663) (lf 2023663))) (node (node (lf 6107144219) (lf 8855274910680699322396) (lf 6107144219) (lf 6107144219)) (node (lf 8389107771) (lf 909808494965243924) (lf 8389107771) (lf 8389107771)) (node (lf 7315726437) (lf 846751503984590856) (lf 7315726437) (lf 7315726437)) (node (lf 3391789) (lf 1044932977333436466) (lf 3391789) (lf 3391789))) (node (node (lf 12953329821) (lf 14630469672) (lf 12953329821) (lf 12953329821)) (node (lf 97926681115943859833552900) (lf 1004406082942500914) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16175194319) (lf 801722104780570644) (lf 16175194319) (lf 16175194319)) (node (lf 3490135) (lf 8560235109484052758588) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122439) (lf 1080953531236483100) (lf 1122439) (lf 1122439)) (node (lf 11289920813158069854226) (lf 12885606464) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 62127843434513) (lf 1098987168514957382) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315739) (lf 8560172046994641551398) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013723795) (lf 1597524) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 1004403881100640264) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398229021) (lf 6272640657369000624136) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304157569216) (lf 1044928579018293290) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 85837127663781805736280084) (lf 95663149137960) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100906021045) (lf 1098983322371915796) (lf 139100906021045) (lf 139100906021045)) (node (lf 7047274567) (lf 8117477194329896861704) (lf 7047274567) (lf 7047274567)) (node (lf 3440955) (lf 9002893914660080746552) (lf 3440955) (lf 3440955))) (node (node (lf 10847144912192706764806) (lf 7084387492795500675124) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1630345) (lf 1099000916571226162) (lf 1630345) (lf 1630345)) (node (lf 13577380161132323209296) (lf 8117414150532183326740) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3195235) (lf 909834884116725828) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 990900775847329862) (lf 1204359)) (node (lf 10920940896786378440712) (lf 12080283700) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 113813212455051) (lf 909830485197799484) (lf 113813212455051) (lf 113813212455051)) (node (lf 9224480056519836713138) (lf 1044916484390387732) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13758505093) (lf 13087653934) (lf 13758505093) (lf 13758505093)) (node (lf 3557187605) (lf 1135019264605880396) (lf 3557187605) (lf 3557187605)) (node (lf 119860928987282) (lf 127550328922192) (lf 119860928987282) (lf 119860928987282)) (node (lf 141304224719069) (lf 9003056034351061729318) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12147925125) (lf 9664004112) (lf 12147925125) (lf 12147925125)) (node (lf 105565532897460) (lf 1044957718224109576) (lf 105565532897460) (lf 105565532897460)) (node (lf 1826911) (lf 8560054936911655288840) (lf 1826911) (lf 1826911)) (node (lf 3457297) (lf 8560136024794692288562) (lf 3457297) (lf 3457297))) (node (node (lf 270351) (lf 1135007169977434152) (lf 270351) (lf 270351)) (node (lf 1581121) (lf 1099000915765919782) (lf 1581121) (lf 1581121)) (node (lf 13282196226605860028456) (lf 6567788569145960087572) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3260743) (lf 9003002001051137835064) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000343173) (lf 3375485) (lf 9002956974950468698186) (lf 10000343173)) (node (lf 164933992415274) (lf 918834387595395126) (lf 164933992415274) (lf 164933992415274)) (node (lf 59928551710789) (lf 909834883244310596) (lf 59928551710789) (lf 59928551710789)) (node (lf 138554908754100) (lf 7231889380094826070054) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 13892722831) (lf 864793393975787578) (lf 13892722831) (lf 13892722831)) (node (lf 103916265447573) (lf 16107044948) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426780905495) (lf 1044957723861254236) (lf 65426780905495) (lf 65426780905495)) (node (lf 974959) (lf 9002839863767970807850) (lf 974959) (lf 974959))) (node (node (lf 12416458901) (lf 85767544438812) (lf 12416458901) (lf 12416458901)) (node (lf 9224227824150620029082) (lf 828743701672427540) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876131) (lf 7748461248061741924360) (lf 1876131) (lf 1876131)) (node (lf 3490079) (lf 945853783786258482) (lf 3490079) (lf 3490079))) (node (node (lf 1564827) (lf 1080976068271767592) (lf 1564827) (lf 1564827)) (node (lf 680003) (lf 990896932791222314) (lf 680003) (lf 680003)) (node (lf 7584194661) (lf 765693305882492948) (lf 7584194661) (lf 7584194661)) (node (lf 3244369) (lf 891816087560699964) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13355835527) (lf 10939924496) (lf 8560280157574954451026) (lf 13355835527)) (node (lf 16174669969) (lf 1135009369000935482) (lf 16174669969) (lf 16174669969)) (node (lf 100949364644900102929465358) (lf 1099000917779185732) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13872528070710259515448) (lf 8560118003799113007142) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1187977) (lf 1135012670153392192) (lf 1187977) (lf 1187977)) (node (lf 101717107957927) (lf 107764958093380) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855771) (lf 6567707497755597504520) (lf 138003407855771) (lf 138003407855771)) (node (lf 1827007) (lf 7453376411968333201450) (lf 1827007) (lf 1827007))) (node (node (lf 10537361547) (lf 8855301932278463594524) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311925) (lf 945860935041040404) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852630117) (lf 882780299124572168) (lf 7852630117) (lf 7852630117)) (node (lf 3162419) (lf 846777890384609336) (lf 3162419) (lf 3162419))) (node (node (lf 1368227) (lf 16912449576) (lf 1368227) (lf 1368227)) (node (lf 12027736550504854511682) (lf 1004411580500721714) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911055) (lf 7305739396888977145876) (lf 16040911055) (lf 16040911055)) (node (lf 3473755) (lf 990895279363031100) (lf 3473755) (lf 3473755)))) (node (node (node (lf 5033385995) (lf 107214463729704) (lf 5033385995) (lf 5033385995)) (node (lf 133602945179827) (lf 138551351017536) (lf 133602945179827) (lf 133602945179827)) (node (lf 12396716465226540220432) (lf 945866978798223434) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16846119099) (lf 8117459196424061763622) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161436819) (lf 1335382) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558581) (lf 882810539452432392) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718556701) (lf 7305658325498614562824) (lf 68725718556701) (lf 68725718556701)) (node (lf 3219847) (lf 945849387484594218) (lf 3219847) (lf 3219847))) (node (node (lf 10537361557) (lf 864790088797028392) (lf 10537361557) (lf 10537361557)) (node (lf 139101174472861) (lf 1004396186532397094) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040927463) (lf 945830694042075144) (lf 16040927463) (lf 16040927463)) (node (lf 3375425) (lf 891813888537444408) (lf 3375425) (lf 3375425))) (node (node (lf 127005875298439) (lf 7527136372163099492404) (lf 127005875298439) (lf 127005875298439)) (node (lf 15637979273) (lf 1004411580903374904) (lf 15637979273) (lf 15637979273)) (node (lf 140753663541480) (lf 7453367392674450538516) (lf 140753663541480) (lf 140753663541480)) (node (lf 3342691) (lf 1044942872669454404) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 548869) (lf 3211625) (lf 945863681135755332) (lf 548869)) (node (lf 8486322024707295297670) (lf 7600977391653600460852) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 43435877294091) (lf 1004418177973239864) (lf 43435877294091) (lf 43435877294091)) (node (lf 7852679219) (lf 882786898073387028) (lf 7852679219) (lf 7852679219))) (node (node (lf 1400971) (lf 112161125400616) (lf 1400971) (lf 1400971)) (node (lf 133602945163411) (lf 981896874993287244) (lf 133602945163411) (lf 133602945163411)) (node (lf 50033618231379) (lf 1044957722653294666) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329366077) (lf 990883183661285414) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10182836931262867980292) (lf 1135026965952036954) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524279136297) (lf 909801897895477256) (lf 66524279136297) (lf 66524279136297)) (node (lf 105181121517887267174711324) (lf 747672312182259720) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3350935) (lf 1044928579286925354) (lf 3350935) (lf 3350935))) (node (node (lf 10805813397) (lf 12080021544) (lf 10805813397) (lf 10805813397)) (node (lf 1135012671898730652) (lf 1004410480183771174) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040911015) (lf 8117513223126915891208) (lf 16040911015) (lf 16040911015)) (node (lf 3522881) (lf 945857082321141816) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597579) (lf 3277173) (lf 9002956972751445442630) (lf 1597579)) (node (lf 129205167055019) (lf 119858847760436) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410416439435) (lf 1004418178241675324) (lf 120410416439435) (lf 120410416439435)) (node (lf 66528305913909) (lf 945837292856688660) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 112159850840196) (lf 13087703092) (lf 112159850840196) (lf 112159850840196)) (node (lf 7852204085) (lf 13825130574) (lf 7852204085) (lf 7852204085)) (node (lf 64327672045651) (lf 134148203995216) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153060609606975676) (lf 801734197529428010) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1237127) (lf 113259361976336) (lf 1237127) (lf 1237127)) (node (lf 103916399648923) (lf 1098953083654496264) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827023) (lf 7231925392399170682888) (lf 1827023) (lf 1827023)) (node (lf 3178773) (lf 882803388868755506) (lf 3178773) (lf 3178773))) (node (node (lf 188431) (lf 1135009369000722472) (lf 188431) (lf 188431)) (node (lf 11806492703664705568800) (lf 1004406082405629994) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315742795) (lf 7453232284685629177876) (lf 7315742795) (lf 7315742795)) (node (lf 3244363) (lf 7453367414664683094076) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1105927) (lf 3506557) (lf 1098989367538319434) (lf 1105927)) (node (lf 11745452175) (lf 1135007169977679926) (lf 11745452175) (lf 11745452175)) (node (lf 59929625468997) (lf 945863680263340100) (lf 59929625468997) (lf 59929625468997)) (node (lf 8121147479) (lf 765703203366191142) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892968591) (lf 981891933633462330) (lf 13892968591) (lf 13892968591)) (node (lf 1098981675520925874) (lf 16107044950) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 51133398278219) (lf 1098999263142862940) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105591) (lf 8117414162626811232298) (lf 2105591) (lf 2105591))) (node (node (lf 12416458889) (lf 810733700471226396) (lf 12416458889) (lf 12416458889)) (node (lf 4362575931) (lf 882810540257738772) (lf 4362575931) (lf 4362575931)) (node (lf 1990891) (lf 7231970428395444469768) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 8117513246216660074546) (lf 3309861) (lf 3309861))) (node (node (lf 1564815) (lf 113257751363624) (lf 1564815) (lf 1564815)) (node (lf 1613893) (lf 105014769844266) (lf 1613893) (lf 1613893)) (node (lf 110016824881924623630630988) (lf 6789203541226405904404) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3195219) (lf 909830486070214716) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1122313) (lf 819744752848519196) (lf 1044956067077619804) (lf 1122313)) (node (lf 131954281660560) (lf 112163071557696) (lf 131954281660560) (lf 131954281660560)) (node (lf 1071978770998051014) (lf 945864779774967878) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8389615707) (lf 8117414160427787976742) (lf 8389615707) (lf 8389615707))) (node (node (lf 3422773267) (lf 1135019269370642508) (lf 3422773267) (lf 3422773267)) (node (lf 135802102669463) (lf 860268901815189512) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029609626) (lf 7453151213295266594824) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067521) (lf 891806191956049962) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550627467) (lf 10469670940) (lf 12550627467) (lf 12550627467)) (node (lf 8389107765) (lf 1004423673115541524) (lf 8389107765) (lf 8389107765)) (node (lf 827461) (lf 9002893888271801679880) (lf 827461) (lf 827461)) (node (lf 3424567) (lf 9002857885863061717048) (lf 3424567) (lf 3424567))) (node (node (lf 827433) (lf 98967723868206) (lf 827433) (lf 827433)) (node (lf 15503843527) (lf 1004418177570586674) (lf 15503843527) (lf 15503843527)) (node (lf 62129856946257) (lf 8560117993903508357140) (lf 62129856946257) (lf 62129856946257)) (node (lf 3244381) (lf 891820483728162884) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 9518817189505810874372) (lf 3178861) (lf 9003002007648207601732) (lf 9518817189505810874372)) (node (lf 31338833174537) (lf 9298077846437966217268) (lf 31338833174537) (lf 31338833174537)) (node (lf 99740291233317385855918146) (lf 101162318291000) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16443662547) (lf 9002902902068126203924) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476885643) (lf 1335336) (lf 11476885643) (lf 11476885643)) (node (lf 8929043885775664726162) (lf 1135019264605585484) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 50033618214931) (lf 1098989367538212938) (lf 50033618214931) (lf 50033618214931)) (node (lf 114852675792889672658419772) (lf 8560235097389424853030) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 83418980840616371454885892) (lf 1597560) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524816023593) (lf 122604673957896) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103053766813) (lf 6936741458422261956616) (lf 139103053766813) (lf 139103053766813)) (node (lf 3260681) (lf 7748461271151486107698) (lf 3260681) (lf 3260681))) (node (node (lf 12684861589) (lf 918834384642424872) (lf 12684861589) (lf 12684861589)) (node (lf 516155) (lf 1004418176765280294) (lf 516155) (lf 516155)) (node (lf 1908841) (lf 8560280116893024223240) (lf 1908841) (lf 1908841)) (node (lf 3227973) (lf 1098979471933440056) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409359877) (lf 3424633) (lf 1098987168515063878) (lf 1409359877)) (node (lf 1053937981793255562) (lf 9298239976024551850036) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8634058123378647646346) (lf 105015977803836) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 112434528969722038816768052) (lf 9003001981259928535060) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1171471) (lf 864791194952532022) (lf 1171471) (lf 1171471)) (node (lf 7852171285) (lf 13825409102) (lf 7852171285) (lf 7852171285)) (node (lf 64327135158293) (lf 1044950569250971730) (lf 64327135158293) (lf 64327135158293)) (node (lf 1056891) (lf 7231952432688632627242) (lf 1056891) (lf 1056891))) (node (node (lf 10134659209) (lf 131951059927056) (lf 10134659209) (lf 10134659209)) (node (lf 138001394393243) (lf 860280997248581652) (lf 138001394393243) (lf 138001394393243)) (node (lf 942183) (lf 801715507710803976) (lf 942183) (lf 942183)) (node (lf 3391773) (lf 9002893911361545863218) (lf 3391773) (lf 3391773))) (node (node (lf 1319067) (lf 981890277923356712) (lf 1319067) (lf 1319067)) (node (lf 12953526433) (lf 1004411579963850794) (lf 12953526433) (lf 12953526433)) (node (lf 16040943787) (lf 747678909252026388) (lf 16040943787) (lf 16040943787)) (node (lf 3440973) (lf 8560172059089269456956) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4764803079) (lf 3408255) (lf 1098993765584617552) (lf 4764803079)) (node (lf 16040452239) (lf 7527136375461634375738) (lf 16040452239) (lf 16040452239)) (node (lf 14832738501) (lf 1044942872669577284) (lf 14832738501) (lf 14832738501)) (node (lf 16577781943) (lf 801732000385220646) (lf 16577781943) (lf 16577781943))) (node (node (lf 44532435656713) (lf 102265521111098) (lf 44532435656713) (lf 44532435656713)) (node (lf 1499191) (lf 14630715482) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 1099005860212703327) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056439) (lf 7453367404769078444074) (lf 2056439) (lf 2056439))) (node (node (lf 828750302433935496) (lf 100066027552796) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 33539064504349) (lf 891794096455729172) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990819) (lf 7748479262460251439112) (lf 1990819) (lf 1990819)) (node (lf 3326247) (lf 8560280139982768406578) (lf 3326247) (lf 3326247))) (node (node (lf 4362346513) (lf 8053751848) (lf 4362346513) (lf 4362346513)) (node (lf 11953868503918561476612) (lf 1098971775352168490) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7449731119) (lf 801722102901522452) (lf 7449731119) (lf 7449731119)) (node (lf 3342675) (lf 103361341423676) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9740061023700435124228) (lf 981891931620196380) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 32439284441139) (lf 12885590080) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092016033906830) (lf 1044957722384859206) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980599019) (lf 7453367402570055188518) (lf 16980599019) (lf 16980599019))) (node (node (lf 10403094675) (lf 13826023502) (lf 10403094675) (lf 10403094675)) (node (lf 135801968320663) (lf 1004396184519131144) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718605909) (lf 8559955857719852957704) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050865) (lf 9002920928561263624234) (lf 17249050865) (lf 17249050865))) (node (node (lf 1286173) (lf 131951865233436) (lf 1286173) (lf 1286173)) (node (lf 106115557187741) (lf 105013293449236) (lf 106115557187741) (lf 106115557187741)) (node (lf 134155989721284) (lf 891787500258377736) (lf 134155989721284) (lf 134155989721284)) (node (lf 3326265) (lf 8117450199120411656248) (lf 3326265) (lf 3326265))) (node (node (lf 56628540153895) (lf 7084369478396991160372) (lf 56628540153895) (lf 56628540153895)) (node (lf 15637995717) (lf 105015306715186) (lf 15637995717) (lf 15637995717)) (node (lf 13577380161132323242088) (lf 7305757411287486660628) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3318163) (lf 7748542345840383574084) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 909835981749305414) (lf 1335429)) (node (lf 7046897705) (lf 113261777895476) (lf 7046897705) (lf 7046897705)) (node (lf 99740291233317385788735498) (lf 882808887433527356) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846315731) (lf 9002920916466635718676) (lf 16846315731) (lf 16846315731))) (node (node (lf 13758505099) (lf 138549404860456) (lf 13758505099) (lf 13758505099)) (node (lf 3825639475) (lf 131955086458956) (lf 3825639475) (lf 3825639475)) (node (lf 102158438020455122562727954) (lf 122609640030288) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139105067245789) (lf 990883184735125542) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 99516339626131) (lf 138551552344184) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416639157) (lf 990866691188293640) (lf 12416639157) (lf 12416639157)) (node (lf 138553297944732) (lf 765686708812726280) (lf 138553297944732) (lf 138553297944732)) (node (lf 3375377) (lf 9002839868166017318962) (lf 3375377) (lf 3375377))) (node (node (lf 8117414157133615939732) (lf 12214255656) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564859) (lf 91266713640998) (lf 1564859) (lf 1564859)) (node (lf 13282160193960349040680) (lf 9003056017858387312648) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162439) (lf 9002956965054864048184) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 111057922818122) (lf 4630683653)) (node (lf 892971) (lf 864791189650931766) (lf 892971) (lf 892971)) (node (lf 51132727140427) (lf 1099000917242314812) (lf 51132727140427) (lf 51132727140427)) (node (lf 139104664461493) (lf 6567806593440074252326) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9731956875) (lf 1080963977066709046) (lf 9731956875) (lf 9731956875)) (node (lf 103915996995733) (lf 14630469716) (lf 103915996995733) (lf 103915996995733)) (node (lf 64327135043605) (lf 1098993770618060882) (lf 64327135043605) (lf 64327135043605)) (node (lf 1007735) (lf 8117396148228301717546) (lf 1007735) (lf 1007735))) (node (node (lf 1237129) (lf 837755296490520604) (lf 1237129) (lf 1237129)) (node (lf 138001260044443) (lf 801722103908155412) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925349) (lf 7305739390291907379208) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 909824986633027634) (lf 3522845) (lf 3522845))) (node (node (lf 1826977) (lf 112155823800360) (lf 1826977) (lf 1826977)) (node (lf 565315) (lf 122606955659306) (lf 565315) (lf 565315)) (node (lf 1126030764498567338) (lf 6936741465019331723284) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3408207) (lf 7748524327043827548220) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11208302727) (lf 3539327) (lf 127550597431376) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 9298077849736501100602) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028331806795) (lf 122608700719172) (lf 61028331806795) (lf 61028331806795)) (node (lf 66528306077753) (lf 7305739406784581795878) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1225023081257508872) (lf 12886237248) (lf 1225023081257508872) (lf 1225023081257508872)) (node (lf 93696104730989123407855638) (lf 16912449656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733373595) (lf 134155384815724) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023647) (lf 8560172049193664806954) (lf 2023647) (lf 2023647))) (node (node (lf 3959644171) (lf 9297996768450533867548) (lf 3959644171) (lf 3959644171)) (node (lf 68723570860061) (lf 1004413777510744084) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852597349) (lf 9002857859474782650376) (lf 7852597349) (lf 7852597349)) (node (lf 3457325) (lf 9003056040948131495986) (lf 3457325) (lf 3457325))) (node (node (lf 1319057) (lf 1080983764853276712) (lf 1319057) (lf 1319057)) (node (lf 15369609413) (lf 882810542271004722) (lf 15369609413) (lf 15369609413)) (node (lf 16175194287) (lf 9002812830075578630164) (lf 16175194287) (lf 16175194287)) (node (lf 3539287) (lf 945859283089244220) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1122437) (lf 1134996726765027356) (lf 1122437) (lf 1122437)) (node (lf 11289920815357093109778) (lf 119859653066816) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 62127843418129) (lf 1099000917913403462) (lf 62127843418129) (lf 62127843418129)) (node (lf 16846315707) (lf 882796793678037030) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161207443) (lf 13087211604) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 846751500964691976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605853) (lf 6789149491433807593480) (lf 68725718605853) (lf 68725718605853)) (node (lf 3162371) (lf 93465736773674) (lf 3162371) (lf 3162371))) (node (node (lf 10478164998020239958042) (lf 11677319208) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 139100906021021) (lf 1098959680724262932) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274535) (lf 8560199052099731406856) (lf 7047274535) (lf 7047274535)) (node (lf 3473723) (lf 891813886658396216) (lf 3473723) (lf 3473723))) (node (node (lf 100617059360903) (lf 102266661453876) (lf 100617059360903) (lf 100617059360903)) (node (lf 15637995657) (lf 1004406083345154104) (lf 15637995657) (lf 15637995657)) (node (lf 13577380161132188991568) (lf 8560136008302017871892) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3228003) (lf 9002920942854914785348) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1044943972181082182) (lf 1335431)) (node (lf 1400875) (lf 1080962874132299828) (lf 1400875) (lf 1400875)) (node (lf 129207314784459) (lf 1004413780195098684) (lf 129207314784459) (lf 129207314784459)) (node (lf 2007157) (lf 81371108868116) (lf 2007157) (lf 2007157))) (node (node (lf 13758603409) (lf 878301994975412276) (lf 13758603409) (lf 13758603409)) (node (lf 7852171315) (lf 113255469711438) (lf 7852171315) (lf 7852171315)) (node (lf 133055068520594) (lf 127558314950736) (lf 133055068520594) (lf 133055068520594)) (node (lf 141304224719037) (lf 1098969576329019430) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 810733704834072708) (lf 98965710602256) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1531963) (lf 105012488142856) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 765686710691774472) (lf 778331) (lf 778331)) (node (lf 3490065) (lf 846774593728774194) (lf 3490065) (lf 3490065))) (node (node (lf 778273) (lf 864793387331960872) (lf 778273) (lf 778273)) (node (lf 11806208975238779568160) (lf 860285396771553322) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16175145191) (lf 6789149498030877360148) (lf 16175145191) (lf 16175145191)) (node (lf 3293511) (lf 1044936275868319800) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 3391869) (lf 8560280153176907939914) (lf 13221568645)) (node (lf 1433647) (lf 927841584434233398) (lf 1433647) (lf 1433647)) (node (lf 59929625469003) (lf 1004413780731969604) (lf 59929625469003) (lf 59929625469003)) (node (lf 134706416615604) (lf 7305676356389798494246) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 11745222795) (lf 918836589504331834) (lf 11745222795) (lf 11745222795)) (node (lf 134702859493557) (lf 983124) (lf 134702859493557) (lf 134702859493557)) (node (lf 12618104422856248672326) (lf 120959097733212) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 974943) (lf 7231970447087142141994) (lf 974943) (lf 974943))) (node (node (lf 1319061) (lf 10469310492) (lf 1319061) (lf 1319061)) (node (lf 9224227824150619963546) (lf 1004403881905946644) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925351) (lf 8117396129536604045320) (lf 1925351) (lf 1925351)) (node (lf 3178789) (lf 990889780731052082) (lf 3178789) (lf 3178789))) (node (node (lf 1826971) (lf 112158239719464) (lf 1826971) (lf 1826971)) (node (lf 1614019) (lf 990885382885965866) (lf 1614019) (lf 1614019)) (node (lf 68727060930637) (lf 8117333085738890510356) (lf 68727060930637) (lf 68727060930637)) (node (lf 3260753) (lf 9002902924058358759484) (lf 3260753) (lf 3260753)))) (node (node (node (lf 11208417415) (lf 13087408144) (lf 9003002015344788996178) (lf 11208417415)) (node (lf 16174817425) (lf 12482953274) (lf 16174817425) (lf 16174817425)) (node (lf 100949364644899552838074382) (lf 909835982755938374) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13872496543863466164280) (lf 828753598149492774) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1319057) (lf 112163272949836) (lf 1319057) (lf 1319057)) (node (lf 101717107957911) (lf 122608834625599) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407790235) (lf 6789068426640514777096) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445859000902036996286) (lf 891806190077001770) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550643867) (lf 9298023790048298139676) (lf 12550643867) (lf 12550643867)) (node (lf 4362575901) (lf 945837291984273428) (lf 4362575901) (lf 4362575901)) (node (lf 7315693637) (lf 7748515291257270468616) (lf 7315693637) (lf 7315693637)) (node (lf 3277107) (lf 7748479288848530505784) (lf 3277107) (lf 3277107))) (node (node (lf 1400995) (lf 131949449314344) (lf 1400995) (lf 1400995)) (node (lf 12027664488512300269574) (lf 909824987639660594) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911023) (lf 7453313349478921994260) (lf 16040911023) (lf 16040911023)) (node (lf 3490139) (lf 9003002003250161090620) (lf 3490139) (lf 3490139)))) (node (node (node (lf 5033517067) (lf 100066497314856) (lf 5033517067) (lf 5033517067)) (node (lf 102816485367955) (lf 927853679062138956) (lf 102816485367955) (lf 102816485367955)) (node (lf 12396716465226540220432) (lf 1004418179181199434) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2072701) (lf 8560181054193896308774) (lf 2072701) (lf 2072701))) (node (node (lf 7748434236364146507923) (lf 1597526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813353) (lf 882780300131205128) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718491165) (lf 7453232278088559411208) (lf 68725718491165) (lf 68725718491165)) (node (lf 3285391) (lf 9002956957358282653738) (lf 3285391) (lf 3285391))) (node (node (lf 103914386186389) (lf 918833285130780712) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100905971869) (lf 1004400584578973734) (lf 139100905971869) (lf 139100905971869)) (node (lf 16577798375) (lf 990866690986868744) (lf 16577798375) (lf 16577798375)) (node (lf 3408193) (lf 909828285167910968) (lf 3408193) (lf 3408193))) (node (node (lf 819750800901554310) (lf 864790090139303988) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1908873) (lf 1004413779926663224) (lf 1908873) (lf 1908873)) (node (lf 1990771) (lf 882786896194338836) (lf 1990771) (lf 1990771)) (node (lf 3424615) (lf 107759387934788) (lf 3424615) (lf 3424615)))))))
set_option maxRecDepth 524288 in
private def p34841 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x440a873c3b921cd42f602190bc9477143c51d42578736095a237c52708dd08ae0ef822a845f077c117422d83be08b2836c3c320d9138629284e088630f0c218442b878610aa214c3c30851190e0f0864288d3149c23444678a4e119a236c52708d90bce1cc82f285ef0e6417b42f987320be224dc3c509350d061cb834086770e5c19d4339872e0ce2102c1dd040908060ee8200840f0774103423183be08c283ec08b20f90a2e0f0828a851f0784147449d878a12720ffc1dd03fd0bc61cc82f085eb0e6417a429383c20a4a146c1e105190a460f082908467077c11943eb87820faa216c3c3085910be1e1842e89430f1425043b3872a0eca4cdc5d5133513a629284e889cb149427244e38a4a138a273c52509cd46261e09188a2ab0f148aa513983be44e2875c1e121d5429e0ee90a6a33f0114844519d806e0f4a8cdc10f224f449c1e9519981ca45b28cbc5690b4646562a0863a8ed31da43eac7f10fa91d9e4188766a32718bc8c8c3d30f2620a2749c0e322d939ce7398e92a31f091c045822ea31b1cac414518b80b6461c101518980c616341f55187818602fc01543d3876e0f4a8c2c5430042080a24fc3c5093d39ce8c28dab096e39ca8c2c4af0956368a8c1c4af2005460625b84af20091cde3c48736a2ff05643358487099d45f60eb814ea2f719cc19d51798ba617442a849af873204a4178482f906220ba4d6c9ab135a121c4d751778b06168a8bac24d0bf2098a8b9c75d0f1545c6717900f095a417a8b7c6c70d9e1a928b6c3b7006e043489383d2893f186c24f4e939b623a4c2568e78a2d72de465c84ad18b93ece6fd8fd9095a3eca24fc0fd093d45a62788ace899b055424384cca2cf0f0c2da8550a2cb010485543d980860f6219ec3970679458e0d781b9029d45860db81c5029d457e8a8915d83a206e40cb515b81e612828acc6c90d51455e02b8204a2ab149424d51538b16161c36f515183a2053a8a7c3c501e6127a8a6c673067943b637790eca2971bc41d95149878a127a8a3c071228b202c388c7ef0e21450e09482f6a2833fac7fb8455200144fe0ee8583040144f61ca81d906f60eca19fc397067d44ee1cb8673067d44e62da8093046144de2ac8598a26b177c2ed8550879f0edc1e751338ab20f4a898c6e50d2144be2af83d48f271fbc3c9512da1660432395c7ef0e5544ae2fd85f90dbd44a6351863ca24f1e54396c77b0e59449689284b509523632892cd87095e364a4d9c58d136505d60828174a2471bc4354483f8b9a0e4c0588240903320fc4208818a24317342e085f2a23f1b9c1d1511d876e110c2af83d0a2371d7439351198782149c1f5475d90721d7288bc5c10b862a6a88ac21504163952889c5650ac24052888d1111ffe158c82d51118aba157c80044a381fa128a16bc39105ad443e01983d100da4436385878ca21700cc1e8510985ba26ca883c089085544160b0815d08551d6642687588e5f210439750f38c9243ca056c66f0cda1542054c0a9002602b2101c1dd0405440e044842c936707744d951018b6210b421480250cea154287fcd5d1b0610f46b950fd8ad2168a87dc1a301a943e6338850f0d5143de2e685f488d7149c063846aa1eb022421750f3872207b42e68243034e0b62878c04101de00aa877c66b02b20c8233dc3970cf643b62e886dea1d7186c07e828ea1d3156c0f450e78af201441f150e58e821c2e41d870aa1c703c4870c041031e047a86fc04f00e1437633986dea1b7065405550d98dde1a9286bc0cb014d435637c878aa1a71a1425a8630a1a300ec06e80a6a19f05bc08750cd814605f40c381c8a1971e3c409c82b102543262f28264a18f062406d80a2a18b1a1c31846ff8dfe209c31847a38f4620e43c550c38f4620e439f50c1827604bc0e450bf8ac600dc25b83d4a17b153429c83d9889e0f6285dc6190cfa0a4285cc4af01ca043a85bc3bd0c0a039424b50b5821e42ce3a28729902a1ca2858c661215f1d94426882ca15b19c427250ab810e028a854c439000d428e1e190a2a14f160c171805f0409429609881c8a14716d4049842ca123021c122822e81df03bc07681c88e971d7441c88248d5b42443a5446b8bc211aa355c6ab0d8a1ab2845c061005541de0f082bb20ed001e0038003211542863038274a13f04a418b814ea13b149c235474fa0fe0722383c7070e9d426e3a6879f8fde1e7a84cc24504c9425e36185f51096213440b509590721e8a3cbc3bf07b11be637c8796a1271e5c848c839100942261df9088a11f1e643d2476f8e0e1dba3e5c6ff0f9542360038001100f15d41f046fd8dfa201a3afc6ff0ebd1e6637e8798a117169c20950898ada0f623d5c0f1023d1c0e38187aaa10f1ba432e508590721d2a841c5770b311c7640f871ca10304b4095802aa0ff049c092802a947719c40b084e49367018c102499b8a4a106423543a5871a0e92321c2b301e20a3a31ec6430a7218f24c6c98d06160bf4184899a931b263451d82ff13652636180830d131941f60ee8251045541ee1ac834d14a141de0788611051d41d683b907b20e941ce83982a3052e3c6283dc2a7052e3c8283bc2a320ed41e636686c502be0cf283ad07520ef0aac14d8f16a0eb3c2c14f8f66a0e73c3414d8f5ca0e3016c02f81c8a0db010c836506f8082047a836c44b07b1) (ReplayFast.packedGroup 6 0x183c31c527d806a043293dc397073203f607e861b052549e62b5927780861e5a93ac0dd04c149ce1cb839b24d549c6308828ca4df064483747698ed2491a936c94512860d2c4a6526b810e08aa859c10d216643a2934c575009e0f8a933c03524cb043485981e8a26f15d489b526390061d12930c5fd04c5497e02b81fea4bb0e3c33487f8a4b7121c20284ed2075185630c86148d2719a434952599bc20abc7c75257806208542b282a724ab01c4929d0e503d1422e0e480f7211549460b5867d09c9493e05b80b9005549360a9924b8cd20c82924c64f05f1491e325812305b1470e1b58221238549162b383d2a4874204015827b05e91cce40a8732a1e3021c0ef90f0a48313dc2788ac0a47f192416c5117a22e2b542e28a96a47b191c32e40f781f603dc0e4523b8636053a91cc93108e62aba91bc39702be07228f7c0c50baa47ba91ac15f067d48ce0b0841f09cd47ee11785d923f548c6569893108ea2aba917c5e1018e11b290ac123242946c61a3822123611dce3b9877ea3a70ddc8e9522d82be4532915c6110c7d05d60aa84f102e943ee0e5871f0e6a43ea914c03b0145488691081650515489e02681f4a44343ac910828ca44b16cc11852238cce1a4a85dc2912176186c27252218c32139290fc6cf21760bd290ec2f10c9a0a4290dc0f1051548661e283c309c5485e0af8196a42b192c16b4421884205a4273521388324832908c629020a38ba907c6e50396431e2e090c6a41b1b1436484e7241706ec84e52098e6e05da903c0410145133e0aa84cea40b06ec27352038dfa1cf2900c5ff0e7547fe37e878ca3fb35441058e66a3f716d484e51f99aaa082c73551f7834205da8fac53723e7151c31f51f183a2065a8f7c3e908d947b611b8ec4a3d719bc11851e984763bda8f3c6ef0d51087e10f833ea3cb36041068d00a3c708d47e751e18ad218fa8efd13908a147761d281770e6a1e128edd1bf07a547660ad815d005517ce2e185f2a3af183c8a751d583920ba412b47b78fb21eda8e9c15f227547462b6863ea39f1b1c36786a888bb10142e7845c8c2b185436f51cd8b9e09022ccc59923971bf43a051c98e061c928e3c0b10b9a431a8d2c3632349471636a8256a387054c3348322a243073c89051af823246ba8a1c161228547060f491bf8e921e528dec1c1029d1346335840509a146ee84082f69047208c06a51b98cfa13a28dbc64b0246130a8dac12905e946ce02080a4a2430e9489080d4851319dc0b1828906811cde39b8848a36305643358322a35f044c01551ad8b0646ae02b8202a1f743ec0bb51a98bae17f28d3c5830405469637383a4a3170584273517f8432360a8a1c41909cd44ce20c846aa20319a442085cd0442205c3ac877122020902359c4190bef05ac33e84e68be317dc35985f0a25f1a4c35c85f2a2431c7c3c2511f817a266a887c15302ed442e04480aaa203068c19150f382aa199c24384cea1db1f2c3c850d38cce133a866c05300aa0722380c7010e49431e06a85f310471c8441150918baa11b242bc5d50bf9215607e861b0521214e02090cc90a30e648a1484f876e443a426c30721e5212e0ee918a899b147c26648418dca448241dc55d21a520e60e580d09063147c8bf482b806644ca413c66f21d9207e1c6911e903b0edc8974807876e442a3f8c3b9100d1fbe01d90c68fbf0f0c880478983be42421d3c38d074d09061c98240882f0eec20b43dd87720f721f1c3b907c50b661c882d884870e4c12144138776104a16dc39105b50b561c882d487470e341d143a1871a0e821cfc38d073d0f461db83d0879b0edc1e643d5876e0f5224ac3bd09290f7e1dc83de87c30ee41f043e587720f92248c3bd092112661de849889270ef424944d18a3e134222ec52308b91e1e3c487868ed71e243b547218f121c820d6c7f1035903ae3f880ea8e6b1fc439a47b18fe21ec23bdc7f10fbd1c7e3f8871e801f1dec00747498ef61d22389c77b0e251d8e3bd87628e031fbc38047eb8fde1faa3e0c7ef0f811f363f787cc902b207c40e475b903e1d6a3abc81f0ead1d4640f87508fef20c43fb470590621c123e9c8310fa51f6642087d88ee721043b9475590821d523fcc84d0ff11c5642687148f6b21343da4771909a1dc23b2c84d0ec9200e40a88268fd320543f447e790561f9a3dec82b0f791e9e41587a68f7720ec3dd476d90761db239dc8390e751bde41c86f68f8b20e43e246c390a61b0a400c8570d851ffe42786c28ffb215436147fb90a21b0a3fcc84b0d8515ee401857a8fef1ffc2bd47f5900215ea299c7f90a651fce3fb85328e7b1fd4299473b8fe614ca39cc7fd0a651c963fd8532835b1cf40d647238e7606b238ac739035903ae39280ea8e0b1c8c07540818e2a0202007c705001d1c06380800e8df71bec00746f78dee003a8d1c0450f2d0c861c7832086470e3c19144cf8a3e133a25fc521097d130629084c089871484261445f8a46117a208c3bb082110561dd8414881f0eec2074497877a125a8c7c1df231d45ee1cb917aa15b1494856514b872a452a8d0c6d122b1455e0ee915687b30efc1ec516783be459a8a6c3972299456e1e2915aa27b0c6c89e51098b1a4422882c3c32209441e1e191068947186c25150f5878643d285fc3b7217d42ee0f090baa1df0e3c87751038786)) (q (ReplayFast.packedGroup 6 0x115466684390b4e103c263926119794c462b683fb163a33340a28c0d07da2d746378bed254f08542b08031052e4a9a37fc6ff0f214c3e11f80cb04c14c362a384a0978b3334985823717894c2e29285272613024c2da8430a60f184414853058d46145a981c01b01454c0622a8c9ea5ff149497152fd864a0e028c6d18d0c614bee35482bf0d4919063088640a39b02d48e652f98da61b2c0c9919f0d4d4bde0a292f316d916f62de92f58db21b2c2fe45bd8b7a2b1c2938aa7152611c464f52f3896e12b466892f1a5d232c22decc9f25de10cc2938aa7158e11d44958079013e2c7455a896b09e232f42278ccd18a210042de91891726013442752ef8a4a2b12976c6ed07414bae3ca871321bd4b9e29292e6a5d3183c8aa52e781e61272972c72d021d4b8e1e284a2a5c30abc0f452df8cfa05ac19f52dd86ea453286ec6ef21b9446e07186070542043488d8276a5a747fc2cb52cb81ee4522962c31f04614ace02881f2a5170a7c1578cdca507151c11852818daa17f293dc3a9070549d61928230a45719c427051dd8a7e080a854c5b5085d334e1228202991b052c09c81c897df144c0b0851a97d3144c28d8bd782c213a25e6c00b00e12f1e1928290977b0a7c6e74bb58aea013c1f04b958aea2e525d2c2dd04092e7e33986a6968f15dc91347cf968e1f3a5b7c6cf0d8e2da631b86a696bb0aec9154b538082047c5a6c02301552cd637583a324361972573cae715e52cbe13a875d0e7d2bce93992d295cf2e945798ae6964b0afc31e4aed857e44a2573c397072a2bb45738b35096612dc5f48b9f17e52b9e5768b2f15ce12cc5b74ae795da2cbc5ae8ae7176a12dc25680e3053a2cbc2b38039076e2dec0ca8b4d03d21cfc9418cb716a60534592804d0dee01fc64684d3218a2d8e2a3849a96a70e5c1ca82c907012d360ca8b7b072e0e54105928121522c92573cb7b16d22d8c9418b75169a082c8548ae6969b2dec5a9857907e62d325aecbbd16dd2d4e2b38039076e181c14f84ab03d22d7439f873b0b4a16ac8628b52977b2dec106856700720a7407184b3096e07a43a3872b177a05bc0834bbd872e0e541c38cd30d462ed611b8cbe974307348ee4b2fa4e60e5c1ca8b2f096612dc5de8bcd173f06549404aeda4e62fbc5979273173e0a7493d8ba124ea2f34939856700720e6c1ca8bb504c22bb45e381e908862f5c3a3527b96f60e641688209132149d61cc8395057e0c72669c23719a544b60bb86610e6320bc3984b6f846e2dba5f7c23716de2fbc2b3803907360e5414e927501c644b2617c0e90c12125a5d2d27b185e49cc5d24c2f846e30ba942c0e3020d49ee11a823b24e62f1a93ac1e915da098290dc787106d4316226928498b309dc3b1873898a71bac1d34c458f2a1cb40844c058a6e151c31c4bf9898e125a383c7070f292f5e3c990be97531e545a3c72d02192d0621980aa95e72bcc2b3856118a52bce579928a9677005401180a69623006c0534afd802a008c0524af395fa2ea493d8b7b15e608245888b5d17f20e5c1cc8611051a0ae45a0823b16dd2c465bd8af30412032c57e803924f60a940f487470e561c4490d8b3b168e12b406e8b10968f2d1c5bd803904120a949324b4781c24b1259dd27b096e03749658b1095e72bf45d48aed019600e493d8b3b00f22bcc5a384b7055e476a5a3cb47019649ec5bd8cb717ae2c92579cb7b180a2bcc5ebc4ad17ad2cee93d8b5d16762d1c5fccb750956032c5bd80dd15ce2f5e02692be968f0e5c1cc8611056a0a32576d27316f6082c06e8aec95fb2ea493d826d16f631145a38035218a4a2c5eb8bf903d2082c57e4bf9895e03948964bd7819609b4862803516f62f5c62c82b517f208240f487470e22486c57ec0dd15f9486e026806aa18b0a541578bd6982b12bc30290c497530e5c1cc92b32436151c15b9275182a4b7411a8ba8a4eb050c93a52dd872e0e6c116527587320e5c90d82b3052a41dc93d8b7b25be49d4026803925ba495296fc03923b64b765bd820904162bca93acb1109562c92854c39b072a49d25cac04f21512dee36d86cd16f62e5296dc57525b317ac2cb52d780de4b568a2859695db2bb411b8b1ea5a72ea411b8c52a15311541f0508f88aa42a4847908ca5a315d42cb52cfa11e104a966c60f22914b2e072810ca5134a240f452c9831e02aa963c54704654b160728397073249ec1498611196d4b0e88683d2a5830a9c0f452bf80660f4c886806ea57b1e7c39252bb84364ae601992b78f2a1c4c038528d845a4a3411552b58e22437a959c397073203c414952b186062912957c4d309354ab625b8e92a26f00e489b81e8a553013c95452ab806a085492a52a984324952953c04f24a918ee2a3863aa26f1d0437e9136a3b7476c0f44bd7872e0e6462c927117ad4a9601992a3809e4a4a950c397073616d40498232a53f1f543fe529d80620a7c874529ba4c620ea948d1cb0b2d2dee9488b7aa53316ac20952978e7e07a294ac7cb0f3916662ad859921d14a4e8728070a167038c14e90b28f9b1f343a3529187320e6c89f528f806a0a94859528d8a7e006c103528b87360e5413052898e8e1e4c1e852878aea0f72942c4d321e94a0e0ca8397072a4a063518386a4c315b41ec4b9587360e5493041b5838606d40a74b7ba4e62dec11b8b94a4ff) (ReplayFast.packedGroup 6 0x4d722c8c5770aea01249a485910ae22e242b9c29d054a04249ad9340892b0a5c2c840498b1e47048c985750aee012456f8c868213149c9a540498aea15dc8e0814526223144668803315b615cc294852f0a3a4ba498b84ad01ca0f4c3c587950f8a1cb43898495092e04240aa821900e601c40e5804b00921c8c26151c18aea15dc2c881c50dae149c2c793412382321c9a885a9052e4d648c482f726bf41dc5bf535180ce4d42628c5910aea15dc1f68c5126820a949acc591052a15d42c785a9052e0a8c5ee92f7a1c6306a8e0c2a70b2131462c7919307da164414a85750aee2b7c643856d0c7e184414e8bdc95bf0abc2c8c5750aee163c97b814d2692464c2ba857718a2321c2b8859119a20fb45c492f70a5214bc292802f1d261cfc3a3875d0e562b7c8e0931726be12728e0c0e5095e0432628c59119a215d42bb852925d20fec98b934901ca00bc628810d0e521d14749c21903d131462c88c5119a116462ba85772382164425b84ad26b2321a2c8d1c10aea15dc29485270b2246247498b7f25fe466498b4591a38200dc29492f70aea15dc2c88c8707a61e2c3ae852f0ae22e2456f8e9317ba184415a828f26bf00741024adf859e0b745ee80e304e916468e080370b212b6e2938adf23122b6a2c8c5290a5e16428e0d2f70b1e464e0a285a88b23464c1e985912381498e93181e8a6bb2e249adc05717494d669749316a6af306c8c48b82a6ab1e3c9a9c8130b8d4d360c88514a6972f748c48b7ea5ef4d349a892f698a30fb462853178a4e2e3c8c48c68a5ef4bdc9a586d30d96163c2d480f10576010408f818f03221aa431e52f78aee15d49a0934d2692086c643865700624bdc98b5351820245829a7c21703d14d369a592ff0aea0fd4634814326224d3401a80e50a520434394879107f60f4c668534d895a0fec6684c518aea4ba463484ad095233449308c50a6974d2c0e286d705ea15d42bb857122c20fd48ab8b88a697071436b82f50aee15d49a085290ae2085c0a19349006207a43a3871126962e24038804704094d2e88c804700e14d262938b0523122baa97bc5750a5207a43a387410f261bf42ce85eb25ee33441f68c64a5ef14a4292852707a210cc21e910725ed4d0e2d480f1052a0a9c9a093431712306c9a3c2dd268b0ea418e53438a4e46248708b82a683149c5fe918917014cfe10c929ca67b4214384533b841a086457551db8072476a99cc087045d4c560c79314a66f0a549738145180e0a5c1518be721c6309a998d331052e0a8c5ea533197ee0a6c5e9532f8e261e8292ac04d24a94cb60a184008b5316a45b94cbd85ba0a322d4d331197a01f42ad8b5b0b524c445bc932d07761fcc409873d0dfa10e42f585950b8e4cbc3428b4b15c62d9a65ec5a919794c962928527011210c22d4c5a70b522d5c9858b32997b32f49925335875209141304cbd80fa1b643658525197a2d2c9308b6726662d5c26385fd16b617ac56653338a4a149c2259106997b32f4998cb57261608dc5994cbd8ab64c441de8039087a0f443c5873b0c122ce43c686fd16b617ac2cb82371666085c1068219167e2cb465e8ae8a65f1fcc39288130f26171c31183cca65b1494302860716c24b8c59c51ff8436201c8ff92d8a657335c664868b186d4ca60c7838aa64f322c2638cb498b303a43048c58a64b4ba45b0532389ee2ada98bc5270aee15d498b5321890e2a8a98fc45516d94c762bb804d042607ca98dc55907a14c66293804f009a4c5e639918917314c160c9852526094c561d482bd07154c4e1d4826aa623149c2bb8575165a46245a8530188aa2a8297bc5270aee15d45c5918918c14bce0a18b14a5e346242004cd18a4e15dc2ba8ccd970e462461d4cbd80ae0b7412281fe9963086486f4c9f898e2ada643c527173a462463b4c6f81e20a42628c5270aee15d45c8918918d5303629284f115292fb630880f105760a423fdc82f0ff52f16226910696db01442bc83e0963b18148c690b892c714942938455098e258a552c525093a455400e854122311c8e3e98722897310f42d387c90f961e9c3c8841500062072247c059223101f6666807d18a2157c2928c9f09722a94606848f19620f1425192e925ce12745f68cd116da03842dec2a122d9123e666807d18a2157c5e28c87087a16f4247848d197a2c74637878b079931be666807d18a2157c5e28c87087a169c1dd9095082611546378059223215c439d4cbd999a01f4628855f178a321c21e85a70776149c01988070f164254209845518de46245c9804d0ded303625c8bc5190e149c2048aa28973333403e8c510abe2f14643843d0b4e16f497b92f3181a2db49738cb1090e050c58e8033100e08543c58795212a1c4c20a800900e101f603e84b915c71b4c3658525089e144c28a81950d4d2aee22a8aa8954b149455b44b9897232c403e8cd1199a2f1464386d30d96149465e86a5094e131c3428aba8977169c21f84c7081d12e69738b6d178a321c292849d22aa00742a08539223231bc980807d19a2333436986cb0a4e0f6465e86a5096a1a14552407da5e2187c5e28c87077616f457186d90d96147429383fb163a4c445b6916101ca00bc17d83ed193e17f463784bb0972013c98987ad0e2601b406580cf019a48c4007865f00fa20bc3915313993e2f1464383ed18de))) (q (q (ReplayFast.packedGroup 6 0x6dc292858f0f5616a40a282c3057630441d98bf10072085c4d6860901d207a489b8305165d1eae14a8559081646621f1c58f07c605142d480370ab2102c1e987950e5a10343d5876893af0ad439147ab821200dc2ac840b07a61e543898cb08e471b4c0df861105ba3144147828d075200743914769829a05142d480e524fa0a54154829d15f64d1c57843e387c6085c244c6d90d96163c10c8af5028617f460185a90bd6102c55e43e382121564206858f07c612242d4803707a61e543a481e905520a9414e823717a62e8c5fb85bd864a128e043848b848a08aa244c3c707b6163c99643e38212163c20584a50b52010401c83e3052a1224605829705462fac6688c2a89130a54020930503221eac99843e38ab20ee402484a3252e1be439d80490a4a1224245860907c6288c02782bb02862bc2251c5590b4a169c99281e9254a050c584440d82120ee402481c50dae163c20685a925ce156c5c784a30b7a1da40a28b8105ee085c83b8b7f0c12275c5c3803903d22e6439f8adf0e75275e2c7840d0b524b9c5c785bd0ed205145c082170db21b2c292933324c22e2c5c685fd17222e6426385eb13ad1da65ce84ab094e2e1c5718b908b7b163c20685a9028a2e0410b86d90d962e342fe8b990bd62732251c4a3173a0a9c0a28b808947071436b814517020bdc14b935e881b04242058c61081a2e1c2ac803907a61e54389916d054a2e040a68aeb2676437a246c325071110362518b8f18c2102c08483fb15d62e340179333171610342aa8b98881b013c1dc80490a4a149c22a8a9f15422ed424687a10f32003c206873c8947102c0808109038a1b5c2928527078a121425182f90b7a2e1c1fd8b8d22aa12748b0854700460bec2188b8b08aa2a7c51f864b02461da426045bd8a4a0f142518b7f18c2102c2ac92e90b7a2e72630c52501ca038c5c792e316fd2df69308ae2891f1b4c0df805705ba2e9418e81ff0a820a341d4848e95730fec0a68bfa8e4707fc247c245067d102e247840b0e460a541548ab925d212cc2568cad2252309a55cd2e918923064254912918991c8e20580350ab6123c084872315724aa45804ab9a5d200d42ad84ad25522c52391c40b25d200d42ad80490a4e1c8c256814d180e085c0f487470e821e4c37e83d10b2e325c3afc47113851c8e01a855b091e05345fd821703d21d0437e80490b2e310c2f58c56881700d42ad848f02120ee402485250a4e1c8c5c38c5d055e12bc62483c5094612748aa8bdb01c2008c00e85410bfe151c2188c3f08162c048ab82cf040609d43af8533048a16ac5d647238ab6123c0808109077201242928527096e45ac5ce83c5094612748aa8bf501c2008c00e85410bfe151c14e843119221c8c13a82cf0409102e2ad83b9009e3a4c39f86f90dee1cec2058bb48e471d7c29985a719ad123e247853922aa15b45718ab8891f0fec08483d90e46123c2548b15192e156c10c8031009e01c4389880d25b632d2247cb191936156c10c848f0e26203496d8cc295732ae466484af19592ae625a84a919711c8e1df85250a4e128c974849d22aa008c2a384310e4612d45948bf5192232a42ad821900620a7422a857303d11c8e6648b191936320c5f5821908aa4a742b9cbb50f3e1d1a247cb19005e437a084c58f0e4616a408492e7262d04262c78723091e4d24018855b00920ef455c8c870c0a2df45c485730e761cfc749933f05564d0c08445738b4a4c942b98c6096fb149c8c48ab9190e18141de855b00922e6456f873b100a446256fc5a50b4e4c945c54ab9877a1c8c56f858f0a4a149c8e08ccd0ada4ccc1ec92f5157246245c58c9f17212ae62928c7316fa318463284c70bd62ae28e0c72315be123c9a482190ab60124293882b0f1a1bf488c918918e64b646325119891e4d2410c855b00922e6496c8b8c999b149c6664cd1831e1eaa56fc58f0b52156c24793490092149429392e7262e2b7c8c48cd1187612946358c73028a06449a08515086647fc6324cd18b1e16a497393170a4e156c56f918919a20ef42479349043201241e3933316fa31cc63084c718ca169c97792d90912480a668cc87094e12ac6358ae318752b7e2c785a925ce4c5c24793490092149456f8b87094a2e445cc814503224d0428a843323fe2e3256fc3ed17111c8e293872315be4c5c25784ad0952321c5be918907da2e1a5becc3b24c231aa56fc52525d212748aa8c87003a150425a84b7223231ac85e8c3a8e471c8c2479349006208642ad8adf24c91c8e07280e30e464c5c30d810895bf0a5415782a9054a0a7464393410212184456f83a918a22e645c4823716fa021c1928231052214fc00e911898a30b7418e4adf8a4e4d5a2b8c2190ab60a94947800b2555123e1fa8b89091e14fc3c4857095b71d1c39581068e47149407080e509424c5a2c8c18f240d15ce2d58789175d15c65d7823718e5123e2b881090e464d042478b890b1e164414a857305464bdc2d44591891e16441fd8c3a8b2315c408487232682085c2ad803903d21d1c3c98039091e1494293931b0866441c630843518c915c62478b8900ae071436b826d029a0bd410244958eba1cec13b85a5258901262c785710aee15d40249349091e16442d48adb021212540a0934095b715c42bb857500924d2424785910e464d649a04723891e) (ReplayFast.packedGroup 6 0x4ce29d6c6d10d920dfc35353aba4ba19a41ab883d0d2143ce29090f30cce1ffe3ec87fe8afb15f42d14adf8bba2b7a9d4c6e30c4619729d3c019004e02aa9d2c16b070d4bae0c180aa8d630c14975427d84fa46d2331c60f0c7d197e33186b10cbd4e8e1a586690c461a429d0c0c903914e7e28584e6a73b189c31289d0a737022c1174a9da29213a23dbca9d0c4e283a05ac4d10f6e02d29ccc62914554e5e0728722a72b121c82753938a221aa239bc50f23151a562e284ff02f21cdc34a539180460074064538f86f62da29c6c12309814e2e0279269265e01ba9c4c36d270f0a4c164474d8e9a4aca9c2c1b905f11bee38586faa21f0d4c887538389ce13840b29148a4a713b453b406ba4a601aa8a2c04f228a4b429c0c33103914dfe07c81c8950714f429d8a82a6fb05ac0b184a0a6f700e40f45379905e19629bbc3770d514dd601880391a214ace2bc92b2a16342c4923537384de3c629b8c11b240d4dbe07c932ca6db4cf498e536b839a0d8c40f536982aa4824911528ba51633cc14e8d3082f70c94164417982f206640bd4b698da21b245b45367864a0e1a9b2c05f04092f1e15c8bc6a6c7113c0555361810a439a9afc19508a14d7622880a6a6b72ae41b790aa95172a2c2e08a8ea6b3142c352535782d60d029a8c06304054d3e8868072a603017c980534b8b82170c4e053438aee4c74356c6ad0b2d0e8e1d19341a436198299bc16b02c20e22996c32705214c9e37186250cb94c0e0089302a6230c9455c50e78302028a3cfc43d100d1d363a6879f21cd4c061718204906f02140c080aa833720b441b87650f0e0b640cd83a2a5f30cac11852f781e20a3a97ac195015145168a2806ea5e7008c05152ef81ee1282975c6490cc14b6e019806f221a201a96cc15f06794b4e22691028ff71fec33052cb810e029a5a9c19116a54b1616f80f5051d4aae019804d263a4cf403749e18076029a4dec9bd0b8a27824cfc9b506aa267a954c23f26714a9630380e304ed4a76842931ca52f4b4c1e8528f8e0e4c7249cc9b506d624e2932c0e32141493600d822e98b314e429a82dd174a007414943bd877a316258ec4af163948ee97492ca982b155496c42ad855a3052859c035216548ce10d928ea4230a94955510186aa4402901c4fd24213a4e2ad8e92a3ff037491447ab806a1eaa4d6c4a9135943761cb90dca3e7144497c51c18aaa4b6a22ec1d9247502d605a845c89a3056426850f389e243ca266c4f1099944de2b39136981b13ec6064b4784262d1a8d2c357249946662869232a2af07348d251438a1a450a415c3b7105544f605e909097271bc489e4a3b8a4a28ea206c40d172544de01c83d0a2330e0c1c5815f0681438e2ac8806a16b010c225910a944712bc5114f2389a610ba707c0ef023d373620e80c108d1334e2ac8039269d33462be857f0dbd32c630882b50c7d327e2c18cd285af192416b4c6582c21392630c5ad0861017602e81c897f3074c05c81c897e3038c3914bbd977a0a741578f44977b2ef47104bb7976e0a7c14e8e0e976f37341578f34971f3fac14f8f22971b18541484b7f8a4e02f40e447c98fce1f22597cb2f088e10f47e14b2f9f5a10fc7d34ae38a422b2256fc5d90aa12aee30886389573021c1184aab8d921b443524aa183aa0eca541d07f029d28fe21c84551505288e01a82af1639275e648930b17a126b60728bf892c70ad4147448981ca038c5f343e38b4e171a0b8c3e3091205c462b4723806a42d40f4417187c612240b88c428b7b063c8b2417187c612240b881090b1e16f42d4814517f61c8c8478c3f26161da611b8bac8e47156c96d880d0e9243a411b823b052e2eb460c89ad17b516f61f184890ab604240b892db101a1d2420680350f5643a45fd829d13ae2f6a244c171081a1b64365858f091216f420587230bfa1da42f58abc8ed300bc2b88c0313ae42cc5f247238b7a15b49748ca508160424292852707b24ccc6618c8b264e4c022dec1090ada4ba429285270b7a32941ec93331986322c9938aba8b7b163c2d48145091205c420685bd0ada08dc11d8bb718461e2416191f28b7b1554084840d25b6201440686f90e922ed422a855526662ffc0188e93046e08ec14b8bb3183e16f45f044898ada0fec97481090a4a149c2c78b1507b24ccc97a8b2316322c2458785eb08aa131c555417187c6085c0b8821915722c020b8c21712c605c4974840d266649841fd8489057e1c8c08485250a4e08643b48b1916122c3c57884c708aa0a7450a49638b1e16a40a28489891230420b8c21702020f8c9748109036e06fc10c876915722c0457d933324c22c245878b19032e05c44b149ad864a2fb2391c2bf268d123e19282f487c704242ac83e3091e102c01b83d30f2a1d2439182170f570a940f4472382120f8c24780370ab2102c1e987950e9210349748c070ed23a4c14a829d0e462f9a3b4cc07029a2c52247c5590b1e16a49738145180e00e499b821703d24a9497943e38212163c1f187ab091e16a40a28c11042e26b414b82a317e2438c619448f8f560f8c2ac840d0b1e102c01b83d30f2a1cb42478219042e1da4608448f8212156401b840b07a61e543a4840d03d20a9414e92eb18222fc42478b22935b15642c785a9007207a43a387110286437c59147ab852a0f8c08485590d96)) (q (ReplayFast.packedGroup 6 0x82c73052ab841639ca66ed07f22f912e625c86db0da21b6436a80d901be44ac66e83bf25564d8c930942525f62da4447536380861b6c36886d90d924eb435386a506ea113c41b8b4d039204e409493e1217a4e1a955c043077e175c36886c903ba507ca29942500360dfc9b186a499bb1b4436a86db0db244ac2ea85d308020f0466e92ab2849337636886d50db61b6489584010ba6175436493ad0d4e1a941ba8cdc9bc7376c6f584ab1bc545b607284ad22d9505635392610d514e3e2ad906aa6ff357ca228e72897312e436886c926fe4e3c1df83f9089e1aa435292fb06f60ae431a941516d2223ca154b699cba2da410b82091a092da65b48d409cbb085472e54158daa07742c39135276e08029c7c4b9271e512c351857d289a10042c283c10bc24aaca0a544b897215f49bf809f271e4f1c1bd8263080216141ba85e10176037c66e538f89721b4436486a90d4a0dec31a857d080251ac1314e5d8432082c72e537f897249dc9c7944b28ce060c04a809b097215f431a86db0db210041e0946d003e2e4c9bf546d95be294c83f8bf8a8d70f042f09135003e294aa33c4b9271e50849d3863515be4f3c2be84010b0a4f5aa30d0ff086a110c6bc50118ab615842b39010a8af10d4742544b89724e3c31a86d10d921aa41bf837b274e5084a15d13504c5507e2c38202a71f12e42be93ad0d921b449e786a706f64dfe200858527ae178413152ab803e4f5a5b4c20d19ed12e606c80df09721b6c36c8b6900860f5c41b81c906ea18dc29c93e128ae04e4a154cdd99ba4f5a6d5c213255536966d284b7095a3e5a6d2cf75095e3db266ec6db0db2006c00e8061279e0724285816c897350b429a80df28962da429e853b07e612e402082bd27c204cc04b93f1278112e69c782630bc214d406f944b01b212e2380c05100fe1c02617ce5f046e38e225cc5390c6e2da41ba942d0a6e1b2436886a515724eb42a98295019612e42198097013a142c541941f056230bc6af8dab19e208dc66d4c2f87e6154ca2380311ce651846d28da3009e213a25cc53725a62ae429c8553052a032c3688b4d0a2a515c8a484c526fe13a441b802d185e357c6d58ce319d633c467384b919b936ae6d3916d01c603946954da79aca367611b8d109abf357c6718ceb095633ca6afcd5f096e12b46c64d5f9ace12bc6af4c2f8aa6511c73994611b56369c6ce8daf1b4612e625c8c2ea8c3511ca309466a8d31c4c03654679cee08dc71e54478416511aa32c6070c61518e22193e6a8c30f4c3ca871300da002c8b64b4d802a2d32a2fcd1d041a33d2a2ec6050c61516ea2d8d53041a33e2a2dc20b043239a2a2cc7a3082551161059444a8af4f8418b812922f9515610c806aa84b18dca1254538da21b243538b69284b18d48bc434986925092a28d451289f0854a2754519cb2082c69d54498bb243d44ae51e5a8924792a27c2091a0151365c98262a8970934131820106f60c548a553e1828a04cc08d93e09c8b08641058e44a89308641058e88a88f01340355445809a510a129c25327b5510e2b0806b806201aaa20ced9046a3ec29a7c80700664d3aa04c1e1281150fe027804d1d0150f601a8ce2a87715840f44073806201caa1cc2c50d460b22a1bc2371c8950d66aa8fe11f6200cc87191bf1d25509ea13895aa86708dc6865431846e3aba73dc04f009a39eaa17c3491195505636886c90d4e2da4a0a542d8c6e15baa15d37f059150a636886c90d4e2da4a1452fb8da21b2497d54298c6a2b7aa13c35314a150960a98ba0a4371bac90d83a6a84703dc24e5421802e0094055541f8db61b649774e039c4612ac701541d8dda0e9a9f4c64727d10b5632482d4a83720542f7541986be0d1c4a9470f90061c3a9dad17b276a45329f0c14f27c2047405544bf8c8e12faa0bd417088210dc7d354179f8610d47d6537fa6fe0a4aa0ac63522690b5e16b81a10641486e90d865ea82701440fa54118c6a0b2aa07c34f06a2257a9fdc6eb27f54eee27693ba955b11cc556540da43648f2a05c2a91c413c2e6ec829d1e1550269bf802aa80f046c8a854058a2e1142a01c11b05994f4613c93d10679500614082c4a7ff0fa403253fd86620b1a9fdc6e314f94cb636d86d90daa0be40e4932d26ff1b6c36c80f526fd3d3e715829d1e9d4fe614d8f44a7ef3c6414f8fd094a716141f54a038c220a3a4aec0bd08d125564aa8a0314a60d3c4ae53f58dd629e29f9c47112c90e8e37583a2a7e302e403253ef8ac248429f6c4f114ed0d161a2835b06ba255a9f5ca7914da11c4533506f81e241ba9f4c64914914f9e2af92daa7cb29bc53e8a012406256a4aac95512960d244fc495586b60d144aa53e38b5a10b29f0c6db0db24f7e042808303914f7602180a2a7b716bc11753d984de48529ebc3eb08014f5604781c8a78341fc9e0802aa7a705f405553d183720bd29e7c011003602aa9e6c3c524a2241a9e5c5af0459283e2e085c3141d4f261fd8450a78f1b4436486a6a5b30dcc14092d8a78b078417c417586b605d29e1c0f124dd4f0608a814e84fb0c5c13e53bfa5be14529dec1cd06c6207c90d93a88bc715042a385e2a777148c268866b0ffd4ee65ae82f4a76f0bd4179812d04054ed60b3822e850b1b4436a828505f206e41a053b380de1c443b053b183ba078417953af8b5e) (q (ReplayFast.packedGroup 6 0x4c4c6074c25896e2aca5dfc4d3190a10d4403878b212a2f3c665417782ee11fa559c51f0a422aca0bbd4c90886532c3e28177095633520bbc14302ed2ee611f82649663147c62d4177a992110c84a8bcf298214dca6894bf0bca08ec598823702ee3074a668bb09663309411b826b26b62ee20bbd1370f2a08ec3c887e90e5a179403385370a3e06940cf81ab01a21c643978237166217045df94cf096e14040bb810aa99f2d0ca66c26b26b700ec9ad4bbf854e0abca664b318a3e2cc425b90c50b8214045df54cd96864c4c59e54c980ce154c360819f03561ad401c90ed24f25344a5f85ef10421c7c06854c78a461484023805907be31c293cc44124f143b625590eca983032ca6084b10956531c22194d0a98f032c2a98523007249e4a6783d0a4f310d493c54c18196154c6678441088610d401c927921db0f4c8768cd4a4f314dc934ccc1191243146594cd58a3e14843028490999f148c23d94b90799036e01d90f508c6022426b81c901b60292156c191032a2d241568c1696ff181456e853d0a76147c290849901c203945a48041032200ac0528127027e2dfa3e4c51f0a4218142538ccf0f921242667c51f0d0a129c2804c8f811200aa63ac08700552c9e28f852109561814593881c98b71a142804b27a1da124223fc47f164e533462d4b2788fe10cc93c83fb164e333c23f843307da49a463a92770aa6335410c94c0973710cc93b49b98106022484e447fa98e316ca698b2708fe333c5cd87b9212a33545e78c8f0896086429089b8979f148c28f85a7081d2e6e23f94c9199d2dde03787130f8511fea638c5b0ad611fc5bb94d3164e00bc2918bcf0f421e6c38987bd08f217948bb83ef173631d410590de979f534c59394c718b6148c2908bcea9a7531c62d94d329aa1ee437c94c718b64a1c1f88c74a50f148c2909286a9ab531c62d94c929a70ff466754c98a465322a63c47f16ee00dc29194d3199e1564a6354d38a4614841f983ff18ea2c9c02783df0df2532e3c59136a98f532c1e847ab842e1eaa61ad0ed0a3e14840728492968342543f1447f99aa531c62d847f199e53746478b410a46147c29085a7081e1e943cc94d4979f0fbca69447f99aa17aca6e8c8f1682148c28f8cd50b4e103c3d287bb08fe032c11b823b179e16f461a54dd9682531c62d80450a463354a6d87970ad6333c2f584790f721be4934c52107f60fb4593926918e9536e291852129ae536620c8aa6a9af147c2908ac4a9ab0ff41f78b2729a731d4663c04f07bd2d066638b41191d331e21c8cd4968302245a08191198e111466a4b41a98e316c0228b40a98f148c290856702862c9ca638c75009e0f7c37c878b299a201aa68c52329a1531ea6694bf07e6531c66754d1a26e533ea5c847aa99b110c66a54bf8a4652faa65c78d0f76532623c94c78bd63352a62c567256f00cc95b83d084eb182413a54c38b4e1052a60c6f9100a170c96852bb809a4aea912c475142d42a604990a8a0e3005c01280a69b9741c41034917855e0a7c6e548f7865a4892455c6150519228e45188f9122e189c45548a3a73223dc31288a2a733188c9cc46138c2e184c36f4a8f855e1c8a546ca8f1412189454654bfa26e52e423c50afa15e4ea2a5ec583040952ee24194b98f7a1e3aa5bc60d0c161b7aa06c1cf0dd650341d354b583960dac0bb468d8ce60d02333c66709de1a32a59c1cf06c20e92a58c1cf068e0e921a5cacb0696297a50ac33d01fe19f433b849a942714942938a13142a121c50854af8e5e1dfc1cf54ad84ce527606385e1293a11aaa55c379154152a635e85f4a94f009421754a586e648d2a51c5890dbd52869ce94a082bb0464089839b230e07240ae91aea94328ac4e7862913c5527e0ee8256a93b44e412b51c5a38a0be2a4dc1cf0749486e094814e95b700d456d81e8a017073c90d5005a01612a4802549987860efc22854978c1e126aa4ad4712025524e9a083a6a6d3072c1b59368a92316c4214548f86f20c6c550548d8da21b142fe548b8b3e1684056417182e201f2088c567095a0394933410b822200140854f2981ca038c794548993aa277427b893e9447159451142ad8aba0ab29fac6e927e93a4e0188e9284fb193413e52d98cee4b6239bc6710e6d4d462c69350a33319e48cc522d86ee48b2845c3c1211547561cd91d4946b17842ea8262931f263ca448a3514d15226181830f147928d61838a34a90f3e2c1068e58a90b171c86583cca907171c3dd8810a90310e47b4547f84123a22730c20d1cc151f672d820d1f3151ee11b8ee4a2171134885547988e223b225cc079097151de732820d1f9951d602b941e8fcf14043f3878ea8e713d455b52898ace00e49445471a0c612b4719546f8ac600dc25b91910c651d7e4ec875f137526461828990934705540a989a2a75b4eb4181830f1495340e681821904163a522c3c587040151b6729820b1a6551ae13c917aa8cf08dc75c54538ab6013c035498f937e26a4182898ea89b51346ca82111a0d513610d820f1d3536ae6a18e5f1ee636ac7cf544ba89608541048d06a897350c1058e5ea8573a2c1058d82a84f509c74d820b1b29509e10c820d1a0d5066a0c9426a7c326c41af893ea75b29ec1838a38a70f26c44cb830513b54d8e25883d4a53301fc94c4d039a0608346c752fb842a) (ReplayFast.packedGroup 6 0x42d20bbc55308f615ec2f5876302ee1dd4749933f04760a5415787a9216a06440ca8b428f532f7c60e8b55032a41ba3bac47b0bd61d8c02185230e7e1d1c37c87c1250e120406581a907da317a2bdc5eb0ec615ec0bb80430a46320404487750e8e1f0486b84808eeb3a4c11d82af18522d940c790b48ed708642f5852308f21f0c3dd87c10e9220444058e930b3a165c312852d0b8d1d8e2918439179e1b0623c86878f761e922bdc5eb0a46111434284790f761f04408880b0b8e14b4282c219182905de2f585230866113c22584790f721f0c3df87c1212a1d243f4880b179e320410c8e9302ee2cc20d5c0eb08fe06ac0014501811243420d5c53708f606ac23d853d0a7614dc1fd85eb0a0a4a1c28045058086148c28f85210f3a1e6c3e587bd08f2111421c8b17160e022496990c523de2c4c015860501c212620d5c5eb00861b04291819f035614141ed92870f361be43de880508f212048e08433088a10e406580d107f6083458b8b070e2e4bd404492d321ea1d6457c80a5245e143c121868713d914161fd850187da2c0a23dc55308f60fec59085050a023a4c5b882ab031e30c2282c73f0df24a1c1f68c7088f70f5c2bd847a8a030abc3d58e93181e0534590447b8a420fec1f68b2118e200c410c938a84e71d1c388807281d7000c2b58ccb08fe148c28f804301d610cc227844b197632143428bcf0f521e943f487bb0a0a11ec0b780cb046e42ac5e140eb8006010c2b58ccb0a6e11fc28f827302de14040758cbb0d0a1d8c282807b01121f8c6429095298503ae0ca80eb185a1a1c54d47638a46147c34285050fca1eec86b847a8a0305bc2228439197632148628191032a32bc5b58c2d0d0e288a139c003008615ac66585230a3e02ac03d8089190a169c21c84170f4a1eec2bd847a800714dc23f8523000609cc280843318aa10e461e8089218a4b4c87a8c4709ae2dfc3e387c50f7620943b585c309011c1610b92c08a0309cc001847f0a6e148c62a87050f7211ec0658501089a30f45e787ad0ec608ec60b8195046e2eac55c9165063e0c945a48bd9122e4a92280c0cb25ea140a156c2ad19aa029425785008ed7032c29b90c5188e0ab405447058a6e42543e28bcf187a022486292d3089a10bc62384d716fd09ce001847f18aa312c22286850a46147c1398c3d08a22f3c3d487a50fd21eec282847b02de15ee06580a884e70224001847f18963154222827315fe037401d8c4b18aa1a1456e853d0a76147c28e857b2452439c3f7816f031e43342828b4900561fb425a8035055e03849724273800609cc6278c550a6e148411b8bab26721e2411f8b8504161d341f98c388af73154281c23b182d14060208b4884e7000c625847f04e610462228c5485b305bc0854273989614e40408c5483e7022402080a68353022405340818a4617ac3e48479188e1efc3f48b31096a453c5a4400388fe14e42a98081000609cc01b81a9088212c41e6878b03e61f1466a41a98a72154c6608b65088606a43dd878d079a12ac8a78caa84e714e42a990ed03e60f4488e8441198107ce3c687bb0352330465984410962126c291852101b6114420c8a9e8353148c22185eb08f103b61578e9281b714845424003810211fc29e853b0a6e154c28e8003095643b466a802d006600dc3e387cb0f321e4494383cd0866110c21a8b7118e22b945908c890322531c04492d3005603b406d400388fe020427585370006110c21a92688007148400184b71569000e29c8523000611e42f58cb3229e2dc2001c5390a6e154c291851f0f721eec84a878d21c60f440018411035207cc8a78c7c83e714dc8628143162505de313859c81d7147c2878a94810311fc29b81770a061e2c280909501022c842218bcf00722c9c58390c516250206275878d0f761e2c84a90850aa6148c01990ed03e6110c23d847901961e2c84a8bcf0aa600cc8768537010201a49448237055e03ac0d4cb55218a2d7a040c795047613ac39685530d7e06940cf86b501020abc90885c128de44b413940818a421e2c37c852307be032c84a8bcf00661e54389870524ae01c410580810c0e08dc59580eb8e6602240438bb081031dd429086f90a460f7c11d875d076e154c36086bf0d7606940d48081046e16e4191873b048215ec3b582d88103148437c852307be42545e7855321da0edc36086bf034a06a40d582370b72020439d86f701d61fd2382c0cb0a421be429183df0aa600cc8768713076e1b0435f81a50352495c038820b0fee16e439d86070e0a003c03d873316572d3c59e8b3722122caa399c191240d09ce25b82af02150906303829f04e507ce29b86c10a46147c0d586b524f252fc93485ef0822103c40b800900fe14b43ac8bc904821e245cb820b03e5140e2a985030066201c876911d24f1140e5908039223914063c887e90a022c8458b844309622cc2280c5390aa600cc8768501096212dc655914f16c914062a9803321da1e443f486c10a3e06940cf86b51812316c93c8cc1297e1404281868902e61ccc2f74c5b8f221fa43c5909508862f3c5988ccf16ca3204065823b185202242c84c098f1a1eec3c887e90aa6148c62d84431662333c23c80cb0bca08ec1578c29251208549898c0898b7154c01990ed0a3e49e466094d1297e0abc28080cb0bca4a2434482151862))))) (q (q (q (ReplayFast.packedGroup 6 0xc34e86c50d92183c0d284190a72187c35d819f0d6a148455a8acb1526146c4958477158e071e379863d14ea4b641a587ec834b119c231909c81b7036c2bd4177905e4ea20b2c3052779036e001851f0a422b140b2817701b625ac0d286390ada0f7c549841908a10696306860f18c9036e2908acb0a3a13f457087e50a422b2c28f8ac50d7606940cf8ac7038e036c54941c79596187c3598a5f06ae07ca0bbc52102ca2b2c47e88ff0a3e2b14001861f0d7614740d2819f02ee15b42b48857158e1194549851b17de1e743e084770b7e109c269892b0f7e02f40e3446589d61064286896b03e60d0c1ab8a5f069f05ac310849f0fed07ce904913082ef13ac571800302ca18f42908acb0a3e2b1430f86bb0c721834307817715261064899850d09d218844f5896b0376297c4cd8357158e44c4421883d04fa1d9c3ac8a49109a274a0bbc00302ca18e4307860d09d6147c2908ac50866146c5f78bd720da147c2908ac50006183c3068bd7084e182c0b28acb11fa23fc28e87c102ee17542328ac708ee16fc49587bf038f074c3a741658a3e148456280030a3a19c439e89ed0a1e142c0f98165213a119c0e380bd08c652dc57e914882cb148428f8ac50a162a4c3ce850f12d6000c39e867111fa23fc56f94290c1e2894274810502ca49bc54241f38a42147c56280030e7a27b42858a930a1e25ac0f9856d0ad250b4512810516a62a120f9c51f0a422b14001873d13da135c2858a930a1e25ac3388a91150a467c5ae833d14be07cc512834f182e110c61841f38a3e148456284250ce223f447f80030c6a50a40f985509523147c2908ac5084a000c39e89ed0a162a4c287896b0ce223f447f8105144a18d4a14855120da07ce28f8521158a14743e081f319a216242fe846d158e02f423b892a950b000c5b8844324c22d224f6c51f0a422b1433886a88e7b147c2908ac50ce2000c351873d08322a4c3f183de8e7b4e0c307873c902305ac3fbc67d06791fb63f688490f0e0e923faccb3095a31523f6c8fd11fe1a4427c8a930832450c23383e708c11f962ea94b70c7215a42fe47e38ada41b23e4c53d0a9e18e21eec91d08ee27620f9c51d03e61f0436f84d507b91f0656e844315c91efe6598c55095a01045b8417780061474a5b86390dbe15a426a8cbb189605dc66047a98ad218e23cec0030ada1e74644843518a91e7621c844318791dae0b2802a8ec7107c3b144638376118c274447fa94e1542156c3e70bba11b2001c51f0a42000c562408188ce25742ea82648007000c040847f09021dac156846708d21b443bac1bb09d11dae24080030f3a119c00184810f3a17543b585210eea2b1a3cec57b010211fc1f983ed07ea313c58d856309622efc65d47758a4225743a6892b0a1611dc549476b8af611fc2908acb0c462b8a3b1c50b08a11d3623384690da2481239ec4e109c61b44905462182d646e2240c5230a422a9a230c6750cf21542208c5d52139036e2df8cc08007536c06d85211526000c1fc83df83e60f766258443198107ce2208410800702040018cbb088241b462740f3817a11b206dc51f0a42036c56285230a42536206dc47f00060204a6b84d301b60ffc1fc82ad0a4614840798c471626319c019804f07be1be43c5911d196503ce23f808129ae134c156800301b60ffc1fc851f0a42181407983dd0f421e7438987cb19aa126425584af000a002c57f8b4900da032c0f940f3987203cc58143dd8a4614841ee83df0a52000402790ed15fd036e15685230a4231b465780db07f6313c2b184ab21da3354000846081b732bc1568c6d0a4614842008b1b01b6013c66a8461a52a0f7a156c3ed07ea0fcc58d8c4f195e03ce019856321d9036e8d183f9195e12bc5b5408188fe163c06d85eb02ee0ab4040848101e610e461e862125a611842908ab5158e2b8c2fe86230dde2b2a310c5230a42535c2128aa68a07134c5b18f2281e71204040847f01b605dc28f85210c4230f439e87b90f8a03cc623860519aa126425780e101d22d249378bd9056e140a39ec5eb0a4611e2310c5eb0ec5186e122935089030fb41564081855a0fb406d8177189611fc06d8177088a1f2462382ad0bd6148c04084790c361f0c1fa8bd90e924cfc57f42ad81b605dc2f58523055a12046258c39088a4a1c0d584788903036c2f5847f0aae000c29183fb173611e43dc86f9250e1dac58142ad81b605dc00182ad07b230e2156c0db0bd61d8c23f81770aae000c29183b90aea4a1c3ce879b0df21e6440187cb0f7a201423c84810b2a10cc065862107b2311c61e8089055918862ab83d9187a134c8628ab30b4a188439e41778bd6110ca5f40f38a3e148422684d31521036e23f80db02ee31542bd84b1096e12ac6608b71196603cc290849d0a162b2c3118ac88af7148455a417781b610cc291851f0a420fec590844b19120fb463892870f361e9c20781770b4a2f243c48b972672084c11f874c83571ef43cd40db81b6000c93b40db98aa11fc2ab80db007243b206dcae50aae14740d58c89086a15ec66080db096e2dc40208191028a050c09f8133181e2c849ef821b014a032c9a741ab835611042bdc4b101b506ae2018cb3198249a4269854722b630945b841778a46147c03f85ab082d03ae5e78b411661000e001847f01d605dc0d5447b832a) (ReplayFast.packedGroup 6 0x485a47dc5210a3e23ea635c62111a5319e12f885e8fcb0d8c3f24c5fa85e21ca62dc62111952eae2e585cd11de2eac44e4c5584ba217a627c8730a222392626c319051d312e0df86de83270b0c0c94c478ace4dea61ec15f067130e60728ada8933148428f8498882f003c3d68416985700642198c2a832700a400c81928f3f157c3cf4c2d8af2504a614c6cf0d4d30762858bc897d70f041e1895c96e30f041e18b7097832f044894a5f94be096446c4a5f91b22fac60e8c29114e078c4484a5794be295a615c027014d30a65c9887306f20c6c2a6853b032218e41664c2585ca081260ec16f17611a4e2e08692982f06bc1d94c0f853a3d4a605c90f0dd2242a345d4271a061a2ca2d4c0983aa0df48a54beb804e0efc00c83c326b92f7e8298ffb17b310f48194bc987860f149154bc388e623ba5e0c87309ee24125dfc87309fa23d25d8c0270032028a359c3bf07821acc2004bab8bc20f041e180c708dd2ea682e84ad1c552e7e5cd8fdd046e3b1a5cdc23504763c0a5cbc45111c92e4625484a519c52e160b0921896ff13e4276890696e317542334b6b83a2046c0cb4b678ee643ba5b2d30710aa03e4856411782b6045c0cb4b6383aa0de40cb417b82f60b325afc1d1246d2d5627e8960969f3e3c1518fd096930054009818502d92d0e6fc82af1fc92d06a5c847c967b0c644d74b37812210c2597c9b7138225fc901893a96574f7c9d04b2785d24e02590c43d1efd2c6e30784a096330e6c05f809103912c5e3788b9e962708bc1158b078b660cf20c9c193023d01660ef8059078200ec63a4b0388862c0a318d1910c612c0e21c8ff295ff11cc5364af995760b12572c47313852b8e01b83d0816f02f405b842c95c315642bb929695bb159c8ed4ac38baa294a559c0bd082127be2c18a9e90330c1c4f745ef903217ba54fc12926c92a4e893810a9523076490d4a8d976a426c98e44d58b6213542174a85812616d41174a838c26128252fc29f05560abc6e44a5794ae0a741548f2094af37ec14d8dd694270a54a504a079fbe12dc7d649fb8de20df49c9463b8a6e18ea4f6d261032d0d169368345281e25424f5c9fb068e281248bc0e10941213601b8ba88fef185414947f5820a1c643978172833b092c10140d7848a47743c440d381a6067406b47ed8dd21e043c1882f102a52a433047e58dce055427b8ba08fc719cc89147d9840207fc29f924c85af0d4416b47d18456022c9ea47c19bd212b47b947bf9b4a378a3dbca8d27321eda3ced417165e3f3a13ac0e904e91dae36a947505ed1d3e1b0834714ad1cf648b8f2f053a3822393c55f0ab2158c83546bf8b86171456146bb8a7e14dc2d146b588aa118a359c5430a76168a2dfc5450a7a168a282c1df293d133e13d82f0891715dc2cb4465872e0e64159828a84ef326c13b84cf1632119466186b3047630ac2828c830916313421e852708a216fc0f1820b042a2e446059189057e31ac22a8a068d67011c0268171193e2e422dfc48b189a14146418cc30ace133c58c92b90f3d14169858464899f330c01d848b046e2f04985808701ba4d72245cc9b09160fb46354497901a3052245c277198608ec61583fb16324ccc64180430ac211542458b67031e0b0c08f80f117d64a9c0a28c0a89172c6402792e9195a15b49088c0b057e284c658829d17d509de13b8465892e2f02231c43528b244da13bccc90a0a0abc23184cf2616320c1dd84650aca021c35985bf17d61aec3ae849504ee1ad418f848b17211aee15780350aca1cfc0f486bf0d761e245c846bf8aca0abc01a873f03d214fc35d8b91048a46ac58c821907f201f235dc20d041601f41fe8b188b7f021c15780352616320c1dd84650aca4bfc1928cad046208ac2d2824517221ad439d87270e7e42e40f4816f041616fa35ac0490af201f41f78c6a8d67332428282af006a118c9858c83189a12dc661843d103a1e54396927c8c1b1594931945c8a0b3324267850500fa2d9c98580870082063c055860b87f21142282cb672616320c1dd84650aca0124043818f1986169c39d91ff100a2c642828c9a8b7f47fc58c44cf985608ec6614497846e330a231c0e501c6118a232c6070c0a118e5f592ff1959117607284af084f181424b43df87be375c2558dd087bf12dc2568f4c85af19a4137830105ae1924416932685af1d943b882d686971a3c35c85ee838f13bc41841a589e2133a0cfc7d90fa1000e001848082d305a43b540db8076323a001d4d7033e036c36486c500061afc29081c7242610648a1869d0c7a119c84e81a50c7206cc0e080c1229e2ad44b58ac9159645241fa80151506117417d93bd14e9071e0e3800301b6535c0cf852106961bbc31c863d0ada1e741ef84d30a36046c55a8acb150a17143fa434b8006036ca6b819f0a420d2c34e851b0c7a1bd43e486390a7615b43ce84d3084e0c6c08d8ab5158e2b2c23b85bf12561efc03c8cdc86970f7c06d94d7241a1f8c00141f3861e27520cfd4d703e6036c36286c90006183c0cf84e5037611b41f683de83e7036c36286c90006183c0d28419038f1484549419f81b6000c34e86c50d92183c0d28419084e153c2a686bb033e1ad42908a930a3607cc23681c7158e11dc31e892b0dea074c03c83e90636026c9e041c795962ad429c86c90c3e071a0f9c0bd01b6)) (q (ReplayFast.packedGroup 6 0x350a1d1c64b0d85071e8e4840e8327159c88940278eda1d02010c36f154100660c9802707820efc03c84010b1e008400c81c7013e21cc0e6890f18e22244187835f0745071e0eb8a5f038e236200cc0191195009e00c88cb176200840c9851111ea243c013854906ee474c0af822f14be217c47f8b6b114e0e16313830b2819081e0ec83190de20dc41d941c797263132010c913078a23d448786230042153429d863900320f0c46588ff0c424e5448241a1890e13040d090d2834b064428b419383262392010c8f5034a00841c241a58042081c0d2854d0a7618e4487802707820f0c1e283b508aa0f240e38623095612dc4788e2312ba481a0e3c0210a9a14ec31c83c9078a071c82f43c980320f0c1e28bc1177e31aa0e3c207034a153429d8639076a115400c83c3078a12941e488c50c42071a1e4c3bf078a45c40a18b710d650ed61e083c5076a12c42559024876b0f041e29027094a40aa010c19300420efc1e18b96838f23a424388ea8043243c22d8207034a153429d86390326071c1da803702020f140108d8d026e07441e083c5204e115465b8cb90a92060c83281c9223a1e2c84a918f25323bfa010c3c1078a409c22a8021077e419488e878b0df242545da8b6d253251c47398c9f1dfd0ed62a6853b0c720f140e381911c51071e1e4819300320f0c1e281c6840f064c00c83c3078a081c1da81c7121e0f2c22dc62312250f2e2a6853b0c720efc1e290090793241424388fe876b081c0d2854d0a7618e40c983bf078a2e141e483b5201e4024263949911c10ed60af88a306e62daa103c1a50a9a14ec31c890f077e0f141c283b507920f2c3118879279a13c4103900287970efc1e2900f2012131c43784fd27990f262a6853b0c72006448783bf11a6231c31184ef201d0ed62a6853b0c72006448783bf07820f0c1e286210e9a234c462862322810e1600c83c3078a316c28b41a58a9a14ec31c8019121e0efc1e183c5034a3fbc7fb862311a618844838207890e24020e3c50d0c4223020d2c54d0a7618e41e181c7034a0f1481e84a5040e12b40c88e1686a3159c42741c7834a0f0c1e288a3095612dc08d8e12834b153429d8639034a0d4425881c686a306942a6853b0c720f0c1e2903d094a071e28b8206834b00641e183c518b5064e47a81c7034a153429d8639032610cc00c890f077e0f0c1e288cb0c42144c48982070c4610d480741c7838e064c5b8843300320f0c1e283511196188428a91d309a2009c2a4825d045d0d460e38b71179223d448288ef191223fa103c3bf07860f147f8903b0956410a0c9c20711ea0efc1e183c51fda40c41a884ad094a40e4708903303263f0411d903686a30efc1e183c51fda12ac818420780320f0c1e28c5b038e2dc410342338c920c1432e4207920a101447741c79856037435941a5886617cc27c86fb10f105de0aa84f500530d7c5d0401991ea116c348854d0a76006431c831f121e00a401080270a920ed41df854307820f0c1e2862309f2071c149817714be08cc1038351121e1a4422d84f9038e05dc46c8a5f063e00a42a68293086614ec00c86390a360e140d2417798e205da1c2c37903220b2a0bbc6e3274622d4421830502ed069622d84330032146c0e38691121e188c2a6853b0c7206921a8d04320be403c8158f531e0a3a6430480e907920f2c2bc85ab0e0106960108543040e00a41df83c5032a49bc7d98e7306a206920e3c1c70ffe2e141c247ff838e116c34884f9121e188c21986e3003200a428d8c8f0ffe23649d188ff108620bc91e830f11211ffe36287fe88b7116c1c2c38510e51ff61ef8f2e88b71ff45c2845a8ffb1ff447247ff8252523c18c921e8ffb143422dc8f5038f0f041e288fb121e1a4437186690a9a14ec00c8639071e0f0c31188ff18e224140e384870ef640f481387fd08b62eac4778b7112151bee2758b8516fd1a4600c8912870b0064489816f177e23d42a6853b003218e4334890f0dc60d5c3118691107a1dc48d28843105e05bc18f83bf078a1bec7d987ff070a0e7452f8849077e0f143df826d230a26bc73981a505a20c344404849873a297c1df83c505f6053491e8d5f230a4aac44547ff8dc60d5c33486230d2221243c387ff05f60c6c9b588d88fff0d5c31186e30cd21a4441e8771234a09b416446fb8cd2243c37183570c461a444238735020205e22f9c5f309fe13ec47c45f391ce13f446f401980320f1451d8c1d274d173e37d807089a32f0c42f41a59132227c0f6887c816b191c3ff88308033241400c81a511ca02d448786eb11ea13b45b888ef09a232ac3f085cf0f0e2274a588c54816b239447a84ed14be236444e8b7111de02d463e8c6680330694487843302b20c7c1df83c308a213ac627851100321bac62f8ba080330f0c1df84510a22009c00c88d904be028a0d2c90b0be62414605838f121e147c3358c7111ea2eac3fe877b11fe121c0d28433189e5262361c487271917ce5f588e51216302c1c7890f120a147c3358c711756217c3618477102a17ca5f5c8e517d623bc6058c9b120a32ae1c7890f18e24eec47a4c9b8b96242a647c3c3078a13a45f784e099130f0c1e2925a989b1534014854906e24ed4626914a990b36cc14f8dc499070dbc61e4c818752516a63ecb71178531d637994aa98e3191c47f4c6d86e6) (q (ReplayFast.packedGroup 6 0x13420b8ec28eef05543bc822110d6077c765877720e120f62208fb08ef321dc464469390ee2324349886b02aa077c1108ecb02aa0b4c11f82610eef21ac0aa822110c2171406e809f119e234c443469390ee21ac4308155004a005c34988690442028c06e88cf11a6218a349c87710d62184169815503be234445e822102a6470c76387790eee1dc439a875b107a52d4349885b11b6231444f48d190c205548ab877d0eb21dc48e188d1046e009400b80a310ee21ac44d48c5802e2312468c87710d605540ef8ec7239a230c765887710c2009400b85c1119a028c462d10b1565227e8e688d490ef07840ef833902be0f144308877111b2234438487783c2077c19c815f10ee2184373815110d62e844384897804a005c051488d89ee240a43bc2d303be23bc457886b03ba23ac169815503da2212435c86105a607840ef836106d6227c61e886a90c30b4c0f081df11ba21841a3835f11a230f443b4861911a21840aa81df112e23140f688bb11de234411088cb91a6037468748c583ba077c475488d82aa0b4c9874875a93621723dac00318411c560aa85ef847e098225ec12905f10c0e0f081dd07420bec181888e88bf055411f82628727148c3da925d0e2a12f422f42d38bde21d4462815503ba077c169888d0b82226c46581ed0725223616985ef02aa07740ef889711a207b41108e3b0ff308ec72342d38bde21d40aa81dd03be0b4c44b81ed11d605542f788c504be21d4169889703da077c0ee80dd11be16fca13866584723912169c1e103be0cec3328c83078a0b3c0aa85cd03ba1b942e082d311b20e4e11a8e4685a705541c981e103ba30c47358f1f03da0b4c44688630ff213dc41e92228bdf055443a85cd03c207740ef88e1078a320c47788b110ce21fc45d84f706d61b942e08e6b041a17ba470c875118a239445d88e10b82226e0aa81dd03be39ac76580dd04423554105888290eb231412f81551126245443a81ed116e23bc466835501ba226a477c1e103ba077c19d83390d9e4e1243ac1e103ba077c47488cd190621d41b588eb9c7608dc73548e982aa07740ef822106aa38ea473c1b1076517be2f7922291cb07840ee8b3c91c322ec1aa88ac91bf07740ef823519e923660aa88cb06d607b443348d383ba077c1058e3a9143078c45048cf82aa077c1aa82211a1d232e0f081df06d60d544418c8310c5231648888c503c2077c1b583551192320c438489b8a7a15142d1889a918b223c0128017118a242437980a302aa07840ee81df190623241108e3b03da078c459c8b310922292462c155047e432245ac1d922950c0e18189af116522762c985f4913707746408b6890cb21941a6836510d12196450835310c9226618b81e103ba26ba0aac155111d0e9682982371de5055644d815504ba0e9442e468d86fe2daa1d2c1dd03be226c0aa85d704ae06ec12d81e111ae0e9444889110d1a22721d2c89b02aa09740128017074a028a41cc68d07010e963c0882f113605540ee85d703be096c12b81c1074a235c479883922a20bec48688fd0dd6191c9d486611222163c28248398236231a1d2c155113607740ef825b0bae095c03388c5113607740ef825b11ae073c2eb8257015e22d443888390e3a1e0c44c83a4918b019c46b81cf015e0784068871d0f062244488922d113b2324a5888998dd62432448c6e72965141637785fc82ab226c0aa8891113a232c0ee854520e202ec28280dd28424794462819521fa2aac44c48cb82aa238a448c8e31212226c4489478913b077444e88cb01ba4792465c1551136227405d85050da21b242a290fd0d4e037488b88c583ba50aa44ec89d0b7e23140ee948703ba51fa462c1dd0b1e085ca43489d9212226c44e88cf04d5055644d8155118a242446988cb113a2364467c5bf03be0c6c18c88cf0b263f3411a8ef4919f078445c8a2b119e0d349b948d983c214f401281dd0a8a005c83981d9135e452c2d1948711b228ac44080a291b30c1c2c988bb115a0d547e648cb82aa232c46248d390ba226c448847511d9232e012801701460de446348c584d605560aa88c51212226c46585c11221232e12c88d31196027c45a48d3878a027c1c348cb83ba39ac10580dd1aa9231e0f188a4918b0554285889b0176141425c83c50da21b2412c86a9013e0e020aac89b04b2027c45a81551183240c460887082ab235c48486ed1206055443848c189e223ca0aac155174122d61a1889d114e21ac1a988bc914f0d1c1af88689147073ca0e489f91ba0d5445e489d83c2077c19c833b03761b4428248998b86171448a4891818e1784282419f833e20c2445c54f0a7a18fa440c1e102360de4162487d9d7208dc7cf46938dca1a4a43cce6d0416355a1e2c16b078921ce2ed825690df0c6c31e485f803202548d74849862a52aa3ffc6cf0d8e0db460b833c8edb0a0c1a0474d8032026c8ec47018bc24f8a37dc37d22451b0e2b394468d670cf419c86918b664ce232ec38d0dd6191c94f84be8be70914131454d832202248d945498a5a4d522a1c4b3095a3e4229dc5d70ed5116e01b845a89a300dc072845b988a0f4a1e5c4f109fa2b421e4c1cd0396248a1e2c1e103be19f41a043c3818e02f4130436389d2138c338851a86bb0d8c1ae835b12d10d8e5108363128d0f069558d5e877f1f144d643b5a866) (ReplayFast.packedGroup 6 0x14942938431180a4caa470c52515962b442438ac091a713ac36986cb0d511dee9738c490ace00e41e8814507e60ffc3ca8c0718d22c54389804f042a01c2346c8d311c2282c27581bf11ca1a343bd48e191a62382474cc1f17c2063c14e8b5691cf11648db48e591a61494471ca95153613bc54448e183c626ea46fc2af1971237646e8b79053e2ce246ec2af053a2fd246dc04d009e042246cc61d0331235e0088b1091ab18143038c4925fe2f6a469c8d311aa111421f8c7a91ab322c21b8ca491a7149429391068ef714943bd896712c213b44b6477b8a4a30341918a888343211c3bd88430fa60682468c64b27191ffe18a87ff27a20bd436288e6919f11d455e48cd895a12bc7d892611fc9232e1ca86f30c2523260c490aa8c63159c01c84ab0c611bfe2b184b1088e1a1437f881c918f0a4c14782b125bd231622692f49187282c2798a26917f252427b8a26917b1cfca1d48bb855e371a45cc67126b122260128888910f009444348b7804a223a02ec06100b922ce27b9368916310bc2d886a8915f07ac8a9858302e122b6062802a9153025404d823c914f1a8c307937d2299229623a891c80030004005810c91434af41f04885804a2212137c6710d4d066e375826f060a19240cd489f810a4f4a2ced25125a618822cdc59d0a52166a2c2c02f00e1067e2c294a281b7067c1d140198032036a230c01908c105a600c8168913700648ec415d8032057244bc0192375224e00c948a911b006466e488180325022435c0192849219e00c93c09097006456f48258032493a3f6c01924851dfe00c91ae8ec300648784755803244d22a8c0191095105e00c9178815b006405643c58032420211ec01920fd00ae00c802a833300642a841578b261fb2012c0e70686055411f8025002e231c14a886b104a0bec1d482bd057e0c5c131815701ba02ac0cc81ed078a22e445786eb07421dfc3aa823d04161d820ccc025002e02ac073815503c207740ef8867063e08841c38e371b36392467a86ef03ce4ab471e844f0d4a105c0cc486783c207740ef81e510ce08dc71b8d9b1c92446c25a84b71c86113c71e486783c207746d78e4f1d3e446c25a84b71d2e113c73b4825910221aa1e2c0e702aa0884456882506e60f141b6886711621f94457486b918e055411f8025002e098443580a2910301e444048838abe213a412c0e7115a0dd445d4761886605540f081dd03be08dc67a8d0b19b634840f680e30c0e42843b0875d0f26209485f883b1a22113c68d488183ba077ca2582371102082c10a8c2e910307740ef8d0d041233d243dce4528bd21de25c850490eb1eec23e4871837a312a436c6851a411a561b586948e0b156c382486b863622023b6c1630ed921a62c483ea90cb19c49cf486386322a423d5c55b0f55133e09584ce90c30dd4a35485d810e23da232c0f108c9216e0018b5890b3000c62047f980062c323bcc00319391dde0018c988eaf000c60047158006328a358c00318f11a4e0018c948d07000c65345ef8006318a2ddc019047e05548c34545878e518223fd44901e5117e307923a864713eca3943038432514a169c0c527fd05d60e6817484df1bac358415782ae027c47189110b8a09bc3ab878305a6097c46b42d381ce0d0c373830284df039c1a18155047a078c11088a506e623220d1c55f0b8d055e073837f118d039e0aa823f03ba077c0738157064611fc0d186ef044238ec44782d303da078c45982608347117c23f832302ae039c0aa81e103ba077c37881a3044238ec75181ed04de1a4a0d1c8e508fe0c8c0aa853d03ba15140ef887f0442068c71d447f83c2077c073917b11910c8e0f081df01ce45ec191834711910c8e46b80190646055c04f80e70bde07840ef917b02aa153c29e80250a9607742a2825f0de2232486890f904420d3423f88a5097202f42df875f0b76391446f80e70de2055c0f081df22f605544668893069a07b44548849116d17be0aa81df0d060c8c0ab809f0bde07840ef80e722f622fc2e181df046a3bda2f7c1e103be039c8bd85ef02aa077c4668683844247a22f7c0e7064607840ef917b04be23241a388d68b7751e447140bd817a4272191c1550bde039c0ab83230dde16ec341834d0d27523c43d468382ae039c19186ef0b7605540ee81df0d0607b411087f88d070d3445945bb8e2a039c19186ef02ae07840ef917b291e2284441441980062f8a20bc67111810c8e5dc815482af055c0128017064608dc05181e103be039c8bd889a864707840ef80e722f60554110886906be21945c988bc833307740ef820b1c85055e0f081df01ce45ec1918157117a229c44b81df03c2039c8bd82d31105055e0128017014607840ef80e722f6097c441815702aa07740ef8e3b03da0662191c87106a6225c44782d383be232a0ccc1df03ba38ec29e85450332068e10685a31d910666472887e82af2e4c43240e782aa08fc169826110ee0b4c0aa88d7119208840cc886101ce1a4c44681a310ee21ac0ab41a381ce50820ccc86b10c2077c76585c11211055e0aa86e706061df43ac8771239a447c46191c310d9039e16988d702aa1de411081df10d61ddc04f8ecb10c21a4c34185bb03c23a8c33488e910ea1e143be871f0eb21dc48e691b10646068c0cc80e702ae077c481885910ba23b406884190062)))) (q (q (ReplayFast.packedGroup 6 0xfba067c6e70ee62f4c0678c13055e1ca459f40cf8dce1dcc5e98295038a1b5c30880cf02e207ac17b9077051a182c1928ba3046e3042067c0cf0ad21b9c3b98b5d17a51dce14d829d04da1b9c02282770ee61dec59f8aed11b91dee0228277260a1b9c0a2829f18251dce3738bf7028a2d1238ec04504ee44a431f861117a91b9e373871d0ee51ca60788295008a49bc13b46e78e520bec0e286d702e215a406793b90dcd1ca617d8295008a09dc394860b0ee61a8c15282970b522ce42b486408ee70a941538b788e530bec36b81c503d60bdc373871d852e0a540228277054e4f0c5fa46e785f6011413b9077260a4cc2346c2a125591a263ae82748cbb0c1c86f460b8c162cfc1518b448c170a941548bf68b9f0a5c28ec215251105662b382a502b1132e1be826a88af4c3421844098a7e46aa1f7c52511ba4b8c46f8b60870b530c00684268583159414f946482b30f348df8c468097213485f4045808a05640258171041a01f2068cc470ace46fc1e640cd861e4ac2025c04b02b2033427586d30d961aa416080d105864582068c0d107090b060ac856905820e7e15f863e809713ac34680d10096114404491fe8583034434684eb0581011602289ca8727233c55141ad83d64cea068c04502b20fec1fc817103d603440a28b691395034606684eb0da61b2c354815907f606dc1fc81c50ada053c6588159036e07140a782bf02e207ac36b82f9268901161c983f902b20e4c0d684a90da6033436584eb0d52012c06885a90586011408f802302e207ac36b81c50ada2d7417c85250a4e0fec0a283ed16d218fc2a38431073e0fbc1688bff180611545fe43ef97c22f9422a8bdc873f14944c9848713290e4e0d684a509521b4c06686cb09d61aa40ac81c50dae2d2c161814517f6050c580838500fa05c410981eb05ee41dc5ed82d1052e25e21c2c1590d1a13ac2b4863f0583151c9928450835b0564974868d086606b462484b316c205146038143162a1dec03e81712576438a0d6c15900960344974868d192e112c63f845507da31a20acc0cd09d61b4c36586a4819b012c0ac80cd1581056629283cb02b213bc4b941598a4a0f2c4b640d181a213c42928527155103462938964819b012c4b385252645012e06680d111e2287402580d102b23244157839282b30344478804b07261a340b7843326164c94999854722aa05640d680e5177608dc65a41ad806e159c1e687950e5a043c15789d7046e335a0accc5d1892315c3428a2281a3012c1c992e901a212a42598c7f26663122068c0d107260334346809f0582149455b8ac106ee296c33581590d110346160804b019a0d0c33f863b264a322c11b8a1d17664c44474404b819a149430583ef0726182c066868d013e0b0402580d1145a078c4ee40d186fa28040f189b08097012c3738343039e0344059912101aa1bac38e8783073e0a9451540d18686149429380d080970d0c29285270dce073c02580d195522ac450b8377054a0a7452c8b67073d012e292804b158a289c1c28ace8097115c22a80b309520eec28e84c9099610240258a250cba28aa025c1cf071a00d415281e302060e7c3c2871f035a034402585ce8dcf247c0f1891c8d130d0c4948a1d15820a9414e837706fa296c5378321039e1dcc1cf460b819a12263448a1c879f02cc2e590c687270334305852507260f3c5b0848916ae131c4694489a6162ccc11b8b72879f0e4c066860b0a4a4bfca4b88dd14390e4e305852507262d84a4b88ee872716a425288ec819b182c16080cd05720afc14a816f019e01f42d481710912156c1068ada819f07140db83ff029d033630583cf15b216a447882c106e60de41bf868d013e0d0c292852707fe0fcc5748b5b16a224a45378a5b15462adc55a8ac1019a033c373839329350f3e01a83cf11e20a5430582c102de23d447983fb07f201f447c87290e561d1441491610562238441d80ed164523e614a810a91eb0a542b18a9291e70f3c47882c106fe2b043428c568727115422c815907261df21e7c8f50e521e4401a88f10d1a10cc47983cf18b923d6478829505b123ce478868d0a4e112c1f68c91195231dc22a8aa291e3182c346852511de12d425484b31972317424d8aa508960fec2ff8c7707f232446548cd716520ee4027807d0b4e11542aa8049114123be2d48b79096223b61fc8b4a91cb01d401544898a4a038424e848891c317fc302860722aa2f9a469ca1b03c62722344c1e31395182e0c782c087df13bc51381e313a90b061608c2311a60fbc47084eb036e06fc0cb86d306ce0d841aa860b098e13bc4768a1d14b64c2ca52460b8da61b2c0df8525144e29dc530884929564b64321833c87df0b0427581b7037e065c9738c968583234c27581b7037e065c973868d013e1b2c3058c2711ca0fbc560836706c21a2450e82c114dd2396365852515a20d9c1b08689144e29dc160ccb9058252aa1f7c52709de2ac4499847515aa239463f845518d21a3427586d90d9617f41f7845091cb4c2c5dd82391969182e29285270c162aa49908aa68c17234c346809f11c20264292860b156e131c47688e50d0a1a2461948ed837e13ac0db81970d96307c344835506ce0d846488a5b143a29bc16080208c17238429284ef094e24b423a8acd11ca1a3427586d90d96182c2fe48e589d6) (ReplayFast.packedGroup 6 0x18445e34241834a01141ff807d0ab2050c12041c5a4722a620d2c84d008a0fd461d8c43037e30fc1f781a518ba235462b855d038909de0ca91fe838b10e42d38455008a0ffc03e80490e4a22843818009082506de2bc873a834b069438e8045036e2fec03e817104220fd461d8c57037e30fc36c86cb0a4e310c2fe84550bd627120dbc14d008906b6849931e834b0ffc022c1b7019e213458081bf161201149448435161d01160db804500fa069417d81c50dae08245758b23047608dc57d8aef010e091489f848f045501160d681b7008a2ca40d280cf0092195c10b8598835b06dc3b94045836e011413b81ad260a2bec11d8b22836f069417d804504ee14941a885130a2a06dc8f99160836f06dc0d282150062033c3158c470e8e1c4423190df0d19118e06781a5042a2b742928351008a09dc289867f08c612dc0678c470e8e1c442b380310dce437c98b92e7154a2d42315c52506a2011413b85130cfe06dc0d282150062033c62e88d50aca07a43a387450e22200c31586570c610d460d28215019e10cc944884d188600c40db8c5d0aca07a43a3871106a218c603e83f321be30ea231c6050c6106de0d686d30866069410a81ad0e3a011413b9305019e4a2460c823b18ad06b60db81c5034a0bec0a741a5835a118c0d24733a5263a4a369c04504ee14949a64463808a09dc5be8c430ace0514120cb5b019e45b464b92e925fe32a43058be4835b06940d681bf1612011413b8b7d187e09042218c8a84830904022827716fa06fc61f80cf2512082c5c58c8b047608dc60f88dd17650906022827716fa06fc61f85670066033c21983d12512322c3c5821904161d7403e8b8b047608dc60f8bb315da021c122822b192244fc18f8325059e09045f041bf808a09dc2928527178906b6022827716fa06fc03e8049019e156c1a8843500720f44944878b043206b499d86f9212a4d2422a83e12532011c06b8aee86a301240678b0104323a4c3a086fd182a315a0dfc351008a09dc5be81a507e6118c5808c3b0da606fc5c346d38062033c105931f0f421d24a1d8c56837f315c11b81bf1759118e1f98351034a10d42318b050ace00e422a83d10f161be484a931f25322bac57781bf810e06fa231c435034a0d4406780332512082c3b485a7047608dc0678435226e1e5439683f3008a09dc3dd845508c6003403d87330da606fc5968b83021a2bb425b8b9c8da7033c0228277174e2ccc576810d096e2f420dfc6d3037e1dea3ddcb8918364cd45d7476987e631cc0d283510ed2033c21a91370f16425437c928900d2082c22a83e1253214b4231807b0da606fc5cc8bcb0ef7091489f826104560b741d4833c8ed310d406786c3226e1e2c3c690950f761da4469823707e6237c5d7808711c11da61f9876908aa31ca3b4d29908fa2f2c2f2909917310d46022827716fa032c3bd84330ed22c8c1a88c568ed31dec02282770866032c5be80cf10520fcc46d8b01187600c42b0804f288e2e1c3b494690f851da622a847d0bca1aec3c4876891b70694022827716fa032c3bd843310520fcc2d380970abe236c470c79f0f161d741f980cf008a09dc361823b046e23845c48c1b175e0914576913f045631dc16782dd063e09045ee48e18866233a46dcb05007211541e884630f161e3403f86f90f762bbc98f847d15d61794457c6bb0f1120a6067807d202217ac4578829226e4a243c681ad0f764d2422a847c915f033c58088db28a91dee065804504ee2df406786d90d96149c3bd88e100fa22bc2fe90110bd62c0451f9447199923863bd8439008a09dc5be852707e623844748c3a91c30fcc3bd84390196149c4708b0511d3115454048e191a6237e067804504ee1b0c11d82371712306c5d788dd832a4f3c06b48d38872233e02788828ef7032c3bd843516460d4698c8350915f10d4067852700fa4a24978933a9053156421a88db04324b6a3bdc04504ee2df462b47738072213458046dd8a72168a346c0cf190e31742b386e6834b07140db81a50202053a0d2caf50062033c02282770dba1b4c0e286cb0dae2cfc4268bfb0ace0694609868d07e615a45fe8b5d1806013c17a86e7170222bc3b9806d0196081400d87328ee700c43898795223a3042373c03104164952346c0cf00fa05c43bd8e92834b011413b92e7180e181406785250c6219fc0d2460b8ac61a32206c5410c7d0fbe1db83b91875033e06781450ee60fbc20680cf055e16a41fc88cf0956053446988dd0dce0a543c1934716591036022827716fa1dcc5bc8035081a237430580cf119e45ac2b3814d11a60f4c3ca871321be1dcc37380cf052a082c9a38b9c881b182c3b98527105246241f983f5081a16a446982af07da233c8b5878290531dcc4148b5091a71dcc59482af15d1233e3b98c5d055e2d2a426c04516fa09da3c1c0310f064912414c2af18ed1e0e88687288ef743943944773808a09dc29286e70d46065428b46e7819e0534373471d808a498413b46e78ee60a5402282770dce2bec57882a927862ba2373c77b0dce05c403e80cf23261b9c3058773052a0aa4613871d0ada1ca460c8713095a1e54415477b8dce15a40678773052a1c7465882a9028a2ce2373c6e7186e08ec66b46e785561b9a394c031009a082c03846e78ee62f5415787291689182e24292e925ce)) (q (ReplayFast.packedGroup 6 0x2f9e2bf865094d7075c5d9917c949f07dc0154957868e0d844ab474f8e9e293c1aa8a6a97cb0d7c1b5835314a92f8e37786a697c319ec29282ca97bb0d641b2836712bd1ad603f85ab0d692f6e0ca8baa97ab4b5403941ad835a4b425e9c2a5054e38825e8c68d0b212f2e59582f497930ffc4774bc7a516357c4c04bc58b2204cc3464bc3811e4be25e0c325177f0a342a38ab8809712dc0254bbb8b6e06625d5c38b17560e1a552c08f046116a60e98181013616a45524bb98b3243f2371c6e315a92ed604e809711190f2e92083cb156d2ece08e8866913f010444f4bb184f20e1a299c53303492ebe15882bd01fd2eb6153928896af0e5c0d281c916ad1d2e3a5883a974f1b3c5d34b0196021b625a4cf6b0cae400226cc32f09b22d225d5c2b106810cb62d9832c974f16dc5954ba381ea23f233ec67d26ad2e8634680aa96b3025c04f802b070e058c5ac4b9d85be0a3a5ccc17505cf0b9c0d24b9783021a343b08011014d0cb6196822c971b184c8a449df86820e1a20ec41d213926664cc830113bd2e2e33d863f0a6a1942350c8d503fd059632481648d371a6c3504b89a706126a5c3c6cf06520bd25c2c05b04092e0e1c384b907012e062a0914896ff08fc0aa818101362bea58acb151bd12df6509898096f30c5c8da4b77839a08125b9c1cb12392dc60d281cd165608125b3c2e503492d8625987f696bf1fdc25b917096b703fc0154b5984fe0d025abc67703312d460ec862a962714fc5894b4ba0b6195c82b4b458c262cfe07b91488d431a840d24b3d832a42aa59cc32b03020e1a599cb33096612d47ba4b339ede12dc7ce4b2d89623792595c64f0c9a0662594c23f02aa0e6c112832b047a05d2593c2371a392c8e23084e782d2139a58cc2310a8e0a4a2d8c5b103492c5614e8f149627151c3284b1186562d22587c65103492c360d283410a4a1942584c5250c852c16195838096030cac0ba4afb873608f405d410fa31a043a404d353101116162c28f6495eb04cc09f817495e339dc74884ab1d3d2bbe0438b1295d702140514ae981ce1bbc44986a695bf162c6124ad99a3a195c6904ac5811210b4055853f220a2a9a555c08525d516162c28fe0954f07ac5bd8175078a18c2552c20511360f140ba4a998abe110c549cb41100d2a460dd81b3032d2a3e0c5818302e9012623e87b90df24254024873a9507021c2da91390b3a10c249cc93906be0d844a041ab835611f2530c0e5151d297e25b82af15b9296e7b382af1bb121d63c6845510e9296638291cb0b3528fe2ba89c4944726cc20048ff91fe3f424ebc23d0e39272601c855b25a24ad440549c58ab24a5a4d6c147026a1a324cac147026a05d24c9c48f279d25a6026857725ad257609b814902e9245634680a69227226c0ba491181e200aa487c0df01b205d2486c1bb038203fa485c0ad0d49242623087f2920f0e2c9b382c8920b118427049038aca00d497041ed8c9207b2480c2af1c2523fe1578df291fb149414747f38b6210c226ec4dd10e11f2e15f93448a67118408443858aba169c1dd84c70c0a1fcc29987a70f960e1247cc8f911f70a9414b8dce91f3378414e8f0c91eb059c479c16300552386020812f02761a3447080a502fa0fda478c5a9279d07b60f68307216123be0d991bc91db0e6409481748eeb045408e85ba8177075c05d817488df05ac89c4425884a19e43ba846e91d30c5ca0347ff84f20db43ff48e1916e1a34020877f0149237e2b383cc91bb16ec12b48db848a2a122abc557053e01aa46ac05f00b605d2469c21915b916166fc8d551f7a161438587410f551616027821b0b09232e2ab90829157127c4d748538ac64672426c2a124c920a6315882782fa05d23fbc7f7104e38a42588e00904f12942538e088fef380c71747e7818e42423e8c08f02e91eee216842b0b6213923d0ca0106e227da3bdc98d12f228ac182897c80030004465405d800201720cfc001033d1dce00088aa8ed3000458c476180022caa392c00115051c760008b5e8e07000459346df8002323236cc0010fa11b5e00087f68da70004a1146cb80022e320aec00102b91a3600093de8c270004309467b800252da318c0011b9518ae0008e0e8c2b000486045a980022fe22ccc00119a11656000912a8a4f000486e452580021852247c001246d118e000876081ef000407b440b800247521fbc00121990d6e00088528483000441341cd8002454a0e4c0010cf506fe00090a481df000407741a580021b7a0bac001039105c60e6835b295e05d2084c0010c264bba067c46b23f502de22a804f16ee11f2049c00122722a142da809303be010c22590f5216a4b2c85180b724a205ac0e9908b245d01f631f92dd0c7101163f383cc8003000412081a5008a06fc06783f700fa2d5c5a8843508aa44dc3c586f9212a4c7c94c8b2d1666015c06b40cf800216a403ec1430089000602283ff00010126298852f082600241f04001837e09040d2803700fa118c98d878d0dfa156402480450002322c2f58595019e05c46488657029a2ffa067c07d041a123a000c07d091e00041068108800309040d2803700fa118c98d87950e5a1e2c37c8049019e4c7c205845500020f82231c1a50482110c231448f819e069462387470f2600dc120911d2512118e21a81bf19150fbe043827686a3) (q (ReplayFast.packedGroup 6 0x179412980dd05ce23c4215809f04ba2a1404485fb0bf2097c89e85a10b3e301c6b28b1f046a159c89b8d550f161f2c2ca885f916e24223e5c0dd163e35bc6838c070d9e088c012944b15661f2c18b8380844742141dc85792566308c11192008857032c2f2825301ba0b9c4788089227a440c215854b1326026c0b0823d121e4fc442f8ae69327094c4c980cb0bca037417388f1227a440c2a58547011210ac2d0859f0fbe097454280df0bf617e412f80d901560104573859515662f9c84f88ed070247846158c0b04de082c59749938196179412980dd05ce23c489e91030a96151c2d0859f0fbe097454285fb0bf2097c6038d071ade359458f8235226e16546aa878b18422acc6189085171e0e0461186a5057e512a478c8f1006250fc4c9806f0e261e5489b8fe91fea21a473b499383ce082c73b8e811d0a115454948f19a0e35bc4348d7885cf3ffc810942b1d16360c2b3805125b5094e173825304ba4d423dcc1dd08962b12129d13d05ce07ac5bd81dd046e08ec12984330d1209748d3801100be016c47880df158a20dc76284391d851a2621980d904ba037c64f926b00be264a129c3f905ce094c12e91a700b6017c00e801b008e004489f82cf0b3e097c8d6823b046e44f40f58b7b03ba16842f280cb0d1217e42fd80df121e1ee456289090b2a0b941758b2b0c9a107c2508a99154e3abc7528215052e510a553c237226e518c3c581e3042a1d7475082751d692a6611b8d9d2866342c68c8883a26e0a5c8b982748f7307740658ba710e22ffc6878ebf1d822a64761468984ba469c02d805f0036011c008859f04be44fc8d6823b0ac208dc0f58b7b03ba16840658ed112be3b1496d82150bf217ec4878eb305ca21c44848bfe84a70fe4129825d1509094e55382e7010e094c11d81eb16f607742d0859f0bca032c06e80d904ba17ec06f8789193e44fc93587030a8e011c00e88d5059e2ff45ab832b02d6128434488831f4e220c0038fa48d13032c6128d331a4a353c3dc82970d11103e23e8687081d2a9e17385a10b3e037412e8c9f227e2ff4008825d227e037c06c81eb16f649ac3818087047607745858aa7065641cc7ae851d1f5130ee04a8386986f10e44344c1f9dde0abc6dd447b9a2a343c23d8d1a85cf0fe41734b0b8bf617e44af8d4d1616077c043933924d6151c1958b57183e243a619c4d70a2930c6044819501560104a1084d50b2a037c2fd85f904be167c89e91031566151c1c0909f17cd30ae044844d09ae10aa5c7cc21070d2ace0448b8f1565309e04e802a9843022404d809f0302440c4878547183f0f145f342e785ce307c065823704763084222844308723b5471e8ebf1d9e065406e825f2216344402094451b720a54157838b0d463b6a610c23705ce307c2f280cb184238f406e93751a22082c026806f0e1a120e3de84829843307c2f280cb297644da60ecc190a2d2e3e0dc816302d64fc4015809d220d2ace487834105da2c32467c09d183921d606e8cf490d34c7c22a81aa85cf307c043825d24d62a1406e80cb04760b9c2198445088610e47f88d5b1cde3e9c0ca9445064a02ac7928041053a37f2173cc1f05ce0fcc018823b0ac2097499c85b30a8e169493592730bca032c2ca886918025114105804d052a01bc384870d210a204c61185c71f4a19fc192863b171d21a654280cb10d2013c46780071cdd21a606f80d92672151c9358c211cc50b9e11d8c1f24e609749358a8501ba2acc99c85b30bca0b9c2ca886910ea0cac89b8d4690eb032ca5d486981be21a2173c23b04ba4ce42d98547150a4ebc93985e5019621d406c85fb01be165461282e70f731e2c3dc913708fa11546ad42e7950a1be4842931f1846352c1048be705ce34e2612c0df01b24ce42a3926b1a92308619588ed17cd21d667d8cfd19fe00e443a911c983f032c60f80dd12be08dc11d8ed11c823b14a22820b009a0a549f38433088e3bcc5a991291b7a0abc77c4c1f84ba2a1499c80dd0b66151c93980cb183e43fc01885951842082c1f98e7b00de1c2438990850f2a308c7f3879f202d308e61682cf17cd3086738843d1d05307e1f98c1e90d301744344c1f8476158412e93390b4a2a1493592730196307c0188e7b1842511410593e700de3fb47d48fe70e120eec1928579210a1cec793827184e230b2610c5610196213c7384c1f9aba35346808d6b076e44dc19280d901be15e43c58d290e76181c3048d8508be35f260ec0970479304e2d58c129837520c23e4c1987160e1c158867c982f157c25886852909304e03f8455259e4c7a35ac6b5046a3b9c7768435182311545a091368d6b3b2c7de86b51f8d303675d82351ec9302e72382351cd51f2e9a287cb05620af46cc8d2f0c1633c2603c0dd1a3d300e10a82a728852ffe0f58b7b0b522ffc41b4c01809a082ca314bff865e114434d838697cb08dc7ff495f846e345a4abc2371a251f0e5f2895712a20d544af400788aa11f43dc87c3212a1c4c003806c9533115454c4bfd8b42167c0ef85fb0bf2327c172801b16ae08aa5fdc5b303492fe619f82929733023c01549e39fca3ec46fc860b1e3d0b9e1738399065a0cac5cc42e7873208b436c85b305cd20663bd8a2b061e20624cec99d136a0c144f14bf7a8b62fd611d942697d7501c5d04285850a4cb21a2cbe50689) (ReplayFast.packedGroup 6 0x100402182351aaa0ef41da847b1af211f42198437106e2f6c6c843bd8ab6085c9688805101a1be43a487ab19e2063c85a838b1af20a5422a908d03d1047e06f80d90196077c0438a85267249ac2d28547023e1004021823d121e123c055844f063e10cc82b904520ce115420784c726fa418218fc55b0d69047e935831f2672151c2d28a85010e077c06f80d9019610ac6ca80430aea156c11e890f1602123c1988d5517ba34bc1de937d1b15001e08180dd0dde1b3436286c7227a097c12e85e5000e047a0d5c0331211047e0d589570802010c06582370ac208ec0188ee51d82242410c8e3f03ba047c173c0cb030220dc1c58b59052a011c035411f81be243c09486a0800f1794081825d04be44f436386c50d9a1bbc06e81ab01be0364065811f0d86277c23d82e7009e08dc2b086b51dd63bd421c800685cf277c1a1895f05ce2c9a23dc043089620dc881890f0a962252173c5750aaa010c11b80490806112c3dc847b19ea111443340498772345417385a7087201224efc993138f08dc2b0823b0d6a3b224c9c2370476343a4b4c2370ac23bac7848f010b4e11543428c1a91e308dc77a4895837222a45d5488583720b8c478411f8356037c06c80cb023d21fe0dc86a116d204cc5da899d0b8a263a012c885004a22549d8830510fd21a60c08327070d047e11b8561023e013c35a8eb9042a300c0358f090f970a5431e411f8476158411b895f1a1e0ed468e821725a2100440680430e921eac66d818f01de047c85a82c305ce2b644e341ab81be03643e581ab2672151c29b926b010e077c06f80d9019608ec434896904321004021823d121e2c042478ba1089e3ee431c937d13963efc2538fb692d34ce429f926b1f762c04192931526023ccc7068e7f053a5112434d3390a7e2a1404381df1ad635a46b68d4908722c04980823d19fa0274433c20d137506ae99c853f0b4a49ac542808703be037c06c80cb0ac208ec0d58401008608f44878b01091e058c055802b0866113c9f881eb0d6a219c7e28fdb08aa103c60d84f712c91ad601886b490cf3f347449301160106ae11d93390a7e49ac542808703be037c06c80cb0802010c434823d121e2c040b18d4d1a9600ac21c8455008e06ac3f847cba67214fc935808703be032c3818b690802010c4c988670f96395c7bd8d370ac2220e01889088e07080438193b68f974ce429f926b010e077c065856104761004021899304022da43e592d1100a1be443389690062220a4b4ca8513be25a2433c77b10ce08f49f849df9a724c7c67b496983be34ec6a6877b1602049c43347cb950a21a402787cb12d1264e0ef93b70e06225a3e5c031009e08045b49443131a1f2c7c1496983be3e2c7e682151602510c1e2898c90d32a140ef8d531aee3604580843910d20f149b28d049213084c4b448f183ae1a82441c55522891f7e15b89de8f9710e405b474f91ea0e1a361c1030d851bde29a85410c711b0e03c84008d6b08648a24689846a355228ecd651b3212ac6c5442b8a3a10aa203c44316824472173cd1508aa344a081c3f30205094e13a8d8a8207037c12e80d9227a094c1738433020607740f58689234e2dec00888d5158a20dc55583f9080d1a1e8f18ef6880f1e7411a8b9b1dee110476c410385ce10cc2d092770205088e4818e1e82070b9c21985fb0bf2097c12e80dd227a094c2d0859f0196040c54287df080e00c4a1f8687041601bc384822315e63fa476c87cb0b29088e129840701961a1c06e825d04be0b9c0818a850b42167c219913d0fbe088c22086c3052a1ad45738b53197d1ad61298407287e00c40658687041601bc1738433227a037412f81032206151c12e8a850b42167c3ef82230d860a548f084410e161d0438490850b2a308c7739029205e08d46188b53120637e2343c0cb04a6037412e825f05ce040c54285a10b3e10cc89e87df080e088c5bd8e77181611046188e96844750fc0188fff204250ac7458ca11dee159c037859504461c22203c25d0196094c06e825f05ce040c54284331b06359458f8c07088208d46c88c311aa9040e28e8031287e040c203820b00de1c2437c90850d0e4c7c6168ff5059e1b0c4c68295063a3e12343cfe9086a406a203d4571ced040e28e943f006210cc7ff9021285640dc74583b70ace15e4037843b288e4afc3849053052a1be45a983e11c3e101c08186f68a3b15146b242e787f20b9a23ec45508fa1a1c94c42e781be17ec2fc825d01b2037489e82530b42167c06582e703ba07ac89f91a716f60b3c00880470036147456289090b2a0b941758b2b083e042435a803111e23dcc7969007042a0a5c9d982748d6b35946a18d2f1106362a28ec0df05ce07ac5bd825d234e235402f801d0036011c008913f03ba17ec2fc825f01b2037412985a10b3e1794065842b0a3a2e9c2ca8b5717fe224c230816d013e1d3c7e786b51f61147601882cf03d62dec2fd85f90bca49ac5fe8703065605ac084851d11e23fa47fa8f73042a02da478c567226e4b6c3c581e3042a1d7478a82751f2914767ff8f8d20e61472215cd831ade35946088d7885cf03742fd85f904ba44f412985a10b3e179406582e711e20224542842b006250fc03687090e261e5489b8af31cee3fa476c820b0f96165444789088f972bcc8428223184619ec889442b8196)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14b619f816311fa0cea28ec399078a00ac0ba80f905f113d669f82191f31120e13c8b7888fb2a5454484f112c110ae4cb89cb13aa274c06d89a4880f26c44ed89a5127e0d26375834887c710040cf93d6877b275427a893e80930e2c1c38b8700910cbe33d8638850b39541068f7084bf085c1048e9c84bb0e5c0ba4025931a2062003c00707da00920d5c23b046e3b22081c6ef0bfa1b44a0a4025804a039c08180df01b2037412e800726a2179406590110356025404d823d091e49ac197840f1326220c1de88f08357040c808802501ba0974003935104be179406581ab050a101ca1389391aaa3f841f18e6a880f06ac14281032022009406e825d000e4d4412f85e50196152c2078993080e1994a2d440792720f8c4788c011f5d0f8e2bb8bd4850b040c80880250d5a037405b825d000e4d4412f85e5019619fc377824110ae17f499c86d109721aa418e92d3059e0a14197d42707c6302c2bb8bd507c10a162078993041601cc384870d210a204c9138b470a5a23c458185c68357040c808802501be036406e80b704ba001c9a8825f0bca032c4288b69050a11f449c832f081e264c0d5898d288d0cbe1f18c0b11063552142c6ad01be036406e86ef10ae17f42e984b9090645f4030c0410c550096030810301b21ab4203802503021b7a012c0cb0206097c00380dd01b2009412e9351284e037c356832f050a101c808838b18320a5415f89cb0da62bc4a23851c880f040c12e800701b2037c356832f26a203740129427016e097c2f280cb10a24e1c20342858206097400380d901be1ab4197935101ba0094a1380b704be179406586ef10ae17f42e984b90906243c0c0828510a21dec203432f810e4ce458091fb05cf14fc2414025804a01861f68006804b040c3568061121e060406f854b01b2037412e800726a2097c06586b510d20e2c1c3867d052a009498a82bf0da64dfc4e582e7046e3912173c42b041a2c9a012c1030d5a0184487818104be1ad41c3832f0716152c434867d016e0974003935105f2404406e85e501962da48be81ab00820b0c012851705ce16a235ac1030d5a018448781810a96037405b825d000e4d4412f85e501961bbc14285fd10a22da40d584b90ef501862a581030d5a037405b825d000e4d4412f85e500c22b0c2fe86ef07da1ad2361c18f0fbe0e2a35ac1290272037c06581ab004a21fa0d5d011076a30bca1881ab28cd1ab636686db0bf91a266e08f09096a3c02142c10301be036412e800726a2097c282887717060a1418e45a996d250cc4ce823710da346a2a5c10301be036406e80b704ba001c9a8825f24e6021c99c926b23f614fc29b8547048211f42418b01121e0cc417c831d0c7214a60a282ca890701841f5447da672151c29b853f010e47ec935927303be11f41f586390022018402e888d27fa20a223ecb0100c20fb49eb447b842615dc3568b46881f08dc11d8e3a880f0ed46178f9f0062156c48443e39e0e08d47f043e18d12347a0d6cead046e3d9205bc6c7250101be5b489ba809309e41a04007820609742f280070bfa174c06e80d901be012405b902d1ade4ebc77390210db6032c018855b043208d44848fbd1d020774a0f8011008e006c02f806f0b522e843868433090502de08180dd0092001c2fe825d275e174489e85e501961b0c20780b7035a0c7c0d6804f20ae4114018823508fa10dc7f0843320ce06549e7941f284e3a6c037932f263d06b66c18d951af2156c11a847d086e35542198d91032a4f3ca0f9427035a341a05bc0cb180e0c7c78340498206001c2fe825d275e037c06c80dd0ba61b6c368825f0bca01244ab947b016e161ca0f812d0022011c00d88d503ba15540658237047600c410c8edf1d8201bca3182e70b5220dc3868ecd0cfe42d4219881307c63b7205bc103000e17f412e93af009251ec06e89570bca032c2aa82370062242471f40498206037400385fd04ba4ebc06f80d90ba6174436d913d04be179406583e10b0e507c096801b11aa02dc2aa8575063e077436d80cb1326257c2d48b8302d6318402440b78bca040c12e825f227a001c2fe85d101ba0f8436d80df283e235400d80110b0e04b40ee93af01b2174c36a80cb164e23c411b85610062271c20385a9106e103c5c18433089e3bac193816b12d23c042d38455016e4edc60d81e3057e22fa203c1dd0db6032c11b8031138e3b5c20385a908aa2e0c775816b18c10f869d780cb07c215542ba8401081e0c7c065895f009308dc024442b846e21d21f0d3af019623c4a1b83e1081e08dc61b8eea881f112c88143e1a75e50dc59388f101960ef611b8c011dad047e01c8577041a2712003d13d0206097c12e85e50d8e1b1436686ef01ba001c08f83bd1ade40b406f80d9019600c42ad821912123a040ee8885121e100402183e11dce0b9c11a8fbc87c349ac580848f12723ef21dec11f1efa00946b7902d1efa086c06f80d9019600c42ad89091d02100402183bd1dce08d47de82e7121e1a8417483c5068230ea1ded33924d614fc381411f8196047c1de840107c20c7c02180cb20ae3c1c11a8fe108f6411423e8433086e20dc5ed906687c30c7c02790571f3e3c1c0188215046a01bc7f087090df2103c294855307c211548369044881f0854908806b1c620a5499443bd823e032c6c18d1f1b2a) (ReplayFast.packedGroup 6 0x250a682d0cb034521d688a887495cb2b944dd4ca39946512a67fc23b289533f61b589348f831f047ca4cd7a89621b4a2884430072335a67dc00725ea11340ca8cf5800e22dc5798461194132fea259339046e32fa606d4311ee506b6606823b035933769448f5a99af512c43694510abe4d5488e4a95952a0b3266ad1470b2d33466a18e5f04263e7a667cf6f087e3da2052c68d014933366a282af19bd332e309849a999319ec3d44aff95fe299a661c59f0b4222dc44984610a2d2b96572891c96432c847b994811ed5330645b839716ae1b3c5798525067532fe71c820b1a190c4e1488a56804f0c4c01381e8997703d4147484b90963c3265cc99713b60c044c34cb78cf6067a65ac69917172e2c0d24c018de6215a196c1d90de60eca116c25b137a1bcc010832d045a4f2c6004cb38baa001c4dc9206995f063c33b4cad83ee09821adc1df0082021c939823d06b532ae0cc8be70b590f864c983e09953030c1ad42298452095a651c2151945329e585822c818b11b406291a6922f16640cc47ff831e02a23ecc4c5122d17862f080c704ad146612287d904c21ffc1168519045532962af916c8fe702243f94ca3841208dc67a4ca18a2e11440544c57844e315a3ecc2450fb1067e0d2819f0ca1327600d816d11a9326e59582f29933327c122924c992f00cc0364c958ab2157c7cf4c919bce3dc47d0860b1e25323e130826b01b2095a646c1d504d50bbe1d683ab065a4a349e5907d034a0bbc5804c8b81ea0a4a319c33102d918b6319852b0c5922ce2e086e5116532267c582191a75321e604863c990b0aac7ae4c838de60082640cc0904d531fe7d182af053e37a497b8f1498fb089c1304c7b810e31e612493da98ef3acc11b8f8c90970a7c7c740bd909602f2131c39504c531ce2e085f098e334fc3428d42937b1bcc55048f381ea0a421d3d34b13790cf623b891e844b0cec19e822511e50da6a0e83a727ea2b4a1aec35d06d227fa1cdd22f04d1098e1cd826184c60982635cc85053a0abc7554c69a27211aa633c29d1e81318e073822500560f1450a4c6189e2252262fcf19053a37ca62ec2ab28152ab623b8aac95ff2bfc4914c5b9db63fdc73c8c131fd5315e2dd88728ceb2f5c31086750525315656a893308ea2ac2627d051041a3a1a626cabf157a164c4e543238646259a625c471154531262388a16988715948354c41a01e0a7c7954c3f958617f261ec261235209aa131c00704c530ee16f832702e930de3728ac0986328d412b4a53a15211aa51aca3514a52e665cc817488370f9c20d8198985f11ac8c4418d831a06140ba4ba7831206040ba49ed86e627b41654b278daa2e9a573c535232929ce01b919a81eb03d459347f788a211b459b44dd95ce1fdc25a8a7287bf0a5c1ef410989ba042212eca030c2203e607c80f504ba0a32612c5ad085d300e601913692af1bc44ab45b18bc619ea2d6c5ad0b61308e269849c984328a4912891e940b0dac1af8a0497632ec45424c1b86ea1bd2608c331258e0a4a603c64f23552ec691790a2952f0b345d882c8950324945408475152d300e86a8b6c98032c4c0d246dd8a821b72452c9d9114a270a5ffc84b08d92ff6368846c97b72cac44b4ba397460aa414d8dd297473c7414e8df681274a8404941a189de0682268c4ad09a105760e8815c96ff1624328454b86b2152a0e1c1c317451b8e04a8b7e84671bac119467781ce22a2140c6770501176637486e2884b176421249638c22258a474c12911d11536226854c8b5318642d441cd83d6073250ac16314292f5610993428fdb4ec43f64bd389f225ca5e5cb1f12cd2e3e15482ab1bd52d0604180c896432d042218b2096833e1421a8f8c92b325645a04af3916e2bca066c0cd146e0c1c5384b87862e21425c1cbd324b12d667e88fa9096e37ca562cf6b1bc212dc7c74a698c222b1217ac2f527620f124fecbcb03ba0bc24dfc9fd14d20c2c18489be94d326a41868a6893fb25fc18489fc94e712a45b0900892b32d6422084451ee5146629f801b04050ef628c89cb165e0ef4573436994e60da44ac4897a762225a5accf8d1ed6111c7c44991939e26444d54b53887a3e025a0cf9b1ede110c7c44b2781f205d2140c281067520960738824963f13ec27f8ac085af265c4ee898713b60b5c4d24b0b8a8e16cc5f381a495e7105c5dd4af18c8e1982573d17116be460c3fb40bb953e075c46a80bb04052b66732820b1a992b1630780fe956701049644aa78082046c0554a998bae161a54ac2c906ea0a4a549cb570525277e2d08198938f025404d802a933b10e46ad498d8cf647824b4d35108010c26184830f1455257e3398be292af19c40d2494d8c8e1bac9a083a0928b12a425a8fd8928708541048cf8917f22fc484c217042a354a45fcf63043234ca3bdc77b042e0824734489f896e12bc7d5489599c2082c6d048858dd60e82441c043089e2aaa41cc839071521fea0f85fc90ef0adc90d4875841233ea436d1151a69219e29a87968e9f226c3a748379152053a40cd251093e19f23efc1eb040207365bd81cc839314fc2a3865103911ee60c0890e8ef7394c1068f628e9b05a4271470d9aa208647ed470397ba25141b0894c8db7039c3a681968d9b0d4c4a246b584f20ce2332c89f15e916a619a80f90525152e1a3835f1285)) (q (ReplayFast.packedGroup 6 0x13e449d447d938a282a191c32308f92b0e96f92e306760ce430b937c940f281c6fa4a67a4a6299a2f8c5930be129c623e84ed09f625b2461c8c3145929164b984ef12d928de5e58a8893f3359c1058e78938b13b451349b5a5be4882296c52d051a178c3b9452d867e14b40dd85e3197526ae84d8c2c929743ac52b48ff85564fe2466ca4d11a22b2a43bc96f123211d44b240f981f20a3a3e0d22f1366178219ec33d14151ede62e88fe86af252c517835713f10cf619e8a288d5b09e424186cf067513a63bf9150899f062c0c18760861752548c08e2509563812182cdf9060323347eb406f88c213a2000c00110ee01bc60489aa85fb0c04182830b05fa2912037c06f000221dc0e881130232133c00386ad02662452267c8b70d5a10040be80991a3d01be3db806f10ee07448b181b524361f0443b81d10002271426789a98de609823e0c87722be0de40e8921b0f8101be45b887722a21edc586800112b201ba180c305146e0c045384991888610e47d347b7932221dc0e8819124361edc3e0c00116d24e1a3dbc9910f6e21dc0c881b503a223bc0ca80010bca098411f8d1115862da480889b5059a26a4667845f08861f044e547b790ee065400088b70bca1edc4da4991872a21dc0e8832d030a1bcc00089c4819b03344c84bc5809a15dc66a4b998dde46a25c0c23f17a92d5627e893e966742a49289138953b2a7453e836b12b52a761b0835f12e5273e5aa8a9a90ef001c43b8041240e2bac041897d84c62bd243bc00112fa21dc4d5c6ef1ad121de4be88ef000e4c0c054815d10ee00042f280b708a230f413088510d92095c5b48433135644cc9c394891a2526ae5418b8127ad25f600081b50de6001c981948d10ae0f8a43bc87700021ab4020800715d6481c455c08315e921de00081b511de458c003815d01524c0c226948d08220f8c9eb86ef0a822a7428b4305945627fc18289f090eb02b435347e5847a01923e8c04f27dd1ede58694068eeb0e1c15b867c899f096c012448992fa262c49a87e513090d2611e91508453022c3e8420f846e36f20e1d3530e85057600a92f2823b37cc7d481111f91000600085f9116e16841f9826104c605744d788510252193459581c3243603c408e8c6f0082315a0e1c007116e16840ae885116561b3c45589af0002098413185fb0bf206bc0d981d104ae16d427481c3131a4bf45f18ca0838705744558851000e22dc2d08b2b0bf2000413081b304ae089c11483f3025201940e8813f0b4a26bc2f284cf005600b40e18387057219fc8b784eb25ea10cc1a4840710ea083c599944a86931efc66b89ca838705740d98007116e16844288b2b0bf200041308295115606bc36782570b6a13a411381d1027e169413185fb0bca02a46508d6f086619fc27581c31a0e101a116c9cf13420d244d541c399ae272c66e823b0f8104763ba8115023a01945cc825682bb098c0008261000e22dc11681c3026622e43468ca902b9070e116800104c2098c2d0859f0bf617e445b814f11de049412b8b8d1616066455c867b038508b6000826104c616842cf85fb0bf222dc0d9813f04ae2c2c0cc8ab90cf6184c0e1c17b004a1efc244400183b20cb41ca80070002486c0948bd080030cb40ec8395000e2f142fd85f9072a21dc4c683f303b216842cf87b704b60cb400388b7029e04940e18b8d00020df44498371015243646538433089a328c5e389cb1ce61ca402692570e261e5489b8c5b200100061ca81d9029e04945c6832d000e000405492f5045a137465189ca800322dc0008b0d8142026411e4877865a07645868877135d2c362fd948f000e02a40ec825b0bf617e4196836d072a329c5c98cc9291e001c5868525059226de09988b98d1a481a3dbc8b9065a001c3db837d01511ede45c85a1065a0e542fd85f9000e0cbc65592f501522cec4ac818f171a1edc3df8d4525f626da655c5fb1172001ca4780a891730cb40ec83950bf617e46558b9306e222e44d7921b197f03c436548b999562e4c196837d0bf60e540ec85f9131a22e46658007116e224c86c859507e6096c5f39303089a119c5a08cbf00c21efa65fc547197e272a655c1d9065a32ac4d7921b01e20adc8704cab8bf616842fc81d90b3e0cb445b8cc30002063c0508099047a053a586c5a10b3e17ec45b8cab19f61142000c25b065a0e5400388b7071207245ab81990d9e00042928cf50a2e114499c8089161a481c8b14cf58cfa2a143104cc3872a17ec2d085f9065e07642cf825b065a001c45b948f06da329c67a8199000214946618451260602245d982c8998717eca4780071986145c22682c909d202149034cf58bf622dc2a38cab19e9366e2588685166535e66f984431bf135be3548cc90599083e3df8d5f041e39ca6b4c0071879345687a8b529a0b45243df49b596d209844da823f1585299653e834714c92cce682881c965b2ccc6ed8b2d1bd52fee9398bfb157133f667e898a9a233e2c7b58e591a7615645ea4ac39ec63d6c2ac8d10936b2b0c4da8359131526a64d483611381344e7b78f991a7e344c72d4ccf9ee234d45ea8e5496a73454667844716a5347e02e802a9a2b3dcc7cd843b1f09344e0198ae09a233d8c6998bd51ca52b0e1b3836112f927162fe840100ba2b0a2a4c3d10a922712686c8b716ae1b3c91a4d0799fe) (q (ReplayFast.packedGroup 6 0x1154017800f0f5a104a727c0071899391600380cb139639144ec85eb1c9308dc3444e459b1e391483584b51c6139162ad8dcf096a01ac6784dcf9b320c0c8174d8f9b2240a418190668aaf011c15882bf052a032c6c783a51c8a001c0658e1311e2391c25a85571b9d391e55e8593157d39168108d830606415a6c7c9cb074a363c70984b51b9e38742abc55719d1384e11b8ef89b1f387c25a905a984f12e49f8874e82e33d3c4d385eb02e22af25bdd0b51b7523ae7e68d4d06063ed224bc3e111d601cc9a785770e26125c7d848c19182309c19140db93a624fc4cb89d5134a13c406d4b479ede150c6f248cba51201ac6b2463183d62dec90d91630c6113d66c784f48973001c5c984b9191d20e659f85e317191ff61e0830a881b14d42064709a436458c07c8838861739cc3df8d5f061601cc3848713210a20345a388cb05a21ff20b3c23f02aa059a58cc30b0663357c1e08e131ce5023e04780f506622c62721c5af0a2d2d9e1268b669c7f023c198928311e538f69f6895a82e325bc53c81711599293e07a8a4e9c77013c64b451da78a147271cd3f312dd27064e08fcc9c0708dc7d84bdd846a08ec76c470397ba1c0a6d9c5eb035532ee5058db31459325e64b803325852de639e934f2515293e65d85e3072d250654b838a8f07082473a44db928233f20b3c1670639115e2a3819e809737dc7d78fe31e3a3f54074804a81f73ec46aa87831cd5024607d809082cf0e04195816302ce0c9c52791c4837b06f40dd80f512c5024604884db08ad27f65938b78881326bc20489fc9c03380ca3e4c0f981e0a9c7004e3787520982717c71d1c5e065c0de815b11e60c5c1494e2f85620604476828c8a5b075c003831904b20ec42964c49941631245144e2984c62e82711d047053e3ce2319c08f0c6519e69289139046219e42704e179e620a7c8154b178f6e261a296cb170b5214b2709d36d00e5310e0f4943b1885383e47890569c1b41ac11b8f08962f05d407a8b169c07082474a4e019e223e646f2947d216537f67e582a91c3537ae88b8a9d1fb9269e716829d1ea10d361a68367134d378e449948c9ba70d1c1b089a69ba308dc75f4239a84e21ec11c945a933b26746b2442781ca109a560c0a90316245255bc5590799281602681f08e072814381494b9296137247ec623281903fe45b802b01fe028a1cbc39711f913ce56084f3156d1eee3dd84e29b97056c0cb494186ca0d9c4a0493786ca0d3449b4dc989523db26e3c4fd275534b66c9829f1a592d565aa89dc88e711cc50b4dc1857e465a6ddc3ed08d107f60fe87ec96b7226c5ad406f8dee49fc03744278f8a109a551c92908e62a8a6d9c4ff129136be26e89ca948b338410c8df685373cfc14d8fca87970f2c5224af995f20b32644cc89042a085c6c04d8f842a085c6c7490d84ae243446e4bff87ce2ffa046c08d17fd369607284a90e452f365e68df4982343a42ad9290979b0a7478d4b618e222f325afca1d145a13bc5134ad189da13e456840ff913603fa1c2c43f07090f3e37283ce919708444654b17811e3042585cb5f09d62d82128c05b04a1255e1ca89568b5f0dc458b42558b5e0952488c1e1122122861dc88a08db716bc58541d383a61b6a2abc2190aad0e162538384939308644e44829808220a21e7c475079d22c604488b09adf4eb49c34c17888e305a5a8c39516a12d7e1e38b5e96c30f1c5b04a6794ce29ba522ca4512cd359e54f814e87270e4c494441d915a107268fca5b25ee41d2609cf811ef23adc6098e5a915b0fa44564d13a5123fea688c3031aa125465b488a4928f251c1b58a208a970d942a5834d12a1341e63c81a494ab0d641a6836714a918661b2835912b50a2e07892f70c320a2a655cb9304d5294e6558400943f2cec05491d3052525ee52985e0926b24d41a9897a93ff0c2c10c8d5e9307260c6af46cd8a961b344fa4177928e287c50489ff14361bb40bb425584aa4e6a67dc24f04cd33d623e8a1c990b12bc7e448cb8cae232a5c7c5410c9a4eda52dccdd171e296a472c07711c92d3e64282a7169d25a64b48b68990b32145a74cdd854a0a8c1538dfa96932d247fe4cd781ea0a2a66acdf5055e3f7a667cfb91f863b1c6098e6699471edc65145dd87ce17742334cc3a46a4efa651cd4d1fa2328c7324c0f981e38ba653cca7096a129c70c4cab93664792654cca7209212bc70d4ca79c42413c254905484a309440ff4ca38aca1b9a238c4710639315e62b8c20994303ec0154c5f85c20ca40d248ad915a11b21cbc3970515107601588ad08391f963f2802a98bb317c154829b1b9d24b6494893309de24b2617cabf12e213f456b4a81985e1002538c5b10c7d0c8e538832288e32cac25e435d88e22a021a2c35d068a2b0c26e4c5b85be0b8419a887102e92ab66cb820b1d3924be10c8d46924f314452b4471955a249c238892e98af3154312923097a30f744dd48ad818222b25e5cd8504163a3247fc7b718de23fa4f2c0f50dad12f625e831c938b260450c89e5143e27144f848ff91fe4fda30ec6d30c392d1e6af830b168e39ca5e3ce71041635724e2c6e903d9261640182c093071b9c73946198c3248d219ac175066a23ca393c7270aca156c809497992f225fc4bd8983130a13b406d49c18432353249dc93b09fa13ec4e0493b9282) (ReplayFast.packedGroup 6 0x96413180d916f6120402190b5001e075c00381fb17260db41408133022a199457a82b70d1a20e4227816d09c21b3c17a833509ea30bc19d830706610cee5268a4309fa253a19ac00713960a6e4bb8997134a276c4ee89d9127e173432485d90c46371a140d21b029e0b2409289e50bc60a4a0fdc043216a075c0038b51029e458c084812516d220e40aa888f176905561b1875f0a2a0c8c1d240bb84c6010c1f690b5001e03640eb8261047e055405d845f24c215b43cb8097176a233c57d8829022a0b0c15d8a6b27e207ec14040bb84c208fc0aa826301b2010c1f6800f03ae001c05d829b059a0b1c09981150cca2bd4346802b089e4fc40fd86ab049a07dc37a85250b522c3a14dc1d70c56486c01281ac8177098411f815504c603645bd90b5001e075c05d81331052199415b83d713fa0a540658d6f05360cc61da821910f902ee02190b503ae001c90d814f22c62ed409287970a6a14e405d8b3f0e122a545b483630a3652243af83a4850324140b6917b050218e2193cfb91a223f6a14dc3b500e61c2c3a080311d26310a0dec3cb02e33adc11b8f9a8213077402181d70c622ed443340fb800e032c1988c4c801f04e40eb82630d1a036436f8171028a003c22f829b0802042418d831910de26cc0de917b01f608e449b893481f745ec065945b064e10cc5a6816d0ce2448c26b80fb130d0c9ea2d901106ea16ac4c341098802098c06c81d704c20c9c084833b06ae0cd484f869d0d2e2d9c1a2433b880218f418b82b51366095c368833b0f850cd6130826303ae0d5c84f8335081b45ec3664357863a26cc25c410984c2100406c800702120d5ca2d8a81089a30ca1abc1d7023a1224130800713661f0412b875f146a10cc0238398821304244e0870d06ae50d41f082190355042608e840d06ae0424a1a4489a13e261a084c109035510366fa8fd31f5a12b44e5432784c2098c06c81d7000e0a5431e840d063a0c9c34e869716ce17849eb8047279e10cc30c8399a022032ca2d837507c2125c96d8fae86eb3ea49a78d4c864f0a5418e863d066a45ec2a58326866b0b743088257066a4562193cc5d17462f341938a451c8e12cc4974357888a20f2193c9cb13b217ac6fc84b31f610a6e13180d903ae003c22f81710272051417d90b507da010c930856d1c5232c4219829b052a0c5c18d8261064e2a748bd9418864f001c06588eb064e516c522870d03d60d5c254819a86af3edc6a783031fa90c9e07383270dea0cbc37b824d120a52246674327a45645ec06d429b81ce18f4206922b22f602b4891829b0d9a261c50e8a2718c21c3214dc007053641ec62e8ba30212291414e82191a4904264e589d90bd6155c6fc400f81b2098c36f81710272051400790110802042414a8317059626cc24f89830472272a084c40104c603640eb800702120c644d9832706ae335c52b8375047224d21baca571946516c4f18db313110d5e96f8e42864f100418c89b30d560c9c1ab823919f90d5ea2d8986864f100418c89b3076209640eb82630d1a036452b894b06ea14b44da80f506ca0b4c4608d031279042606c81d7000e032c1308109064e28741ab86cd158627fc4c3435794522d641a28c511b66278a1a2c239130d0c9e18e856f2022039c52b87b705ba127c2f0825718561b2436885df10ea2fa438184331686516c1cc4109863a09842b7826301ce1aac1a286f5021247144f1824d05ca07e429981ab09ba3132084c2dd093e516c6d7400f8272075c131868d01b21b7c0b880e7028a42d41f6804316f6220c714843307ae003c18b831b0596098424f80f50b5200ac27093f103f6327412682811775003e355826303ae001c084831904b20ec42968a5714560c040ff801d10720c9c67e8b9b16be20641ab85931c1e06ac0074327930e287452289450e190c0652b86ab01ce032c9f8816900562d7c50a8d03126a0c9a084c6ab04c6039c0eb800704c21bd418e8703164e0c04628824d03ee295c084874d16be1c342444301a7e2147207dcc5d0b5626446fc830101f516ae5d19011092d155e2548fd685372f3414d8f4f134e17ac4aa4399892e06aa1bac1d70d1a001c52b8cd5149e26d407a82d311810c9e66a8e671b1e51146a841718272051417d80d903ae001c1d483750732427c476868d1c6e059c1c58381064e004400a809d008619cc0b591c5118214545b386d3074a1a7c26e817102ed0dd61d480d903ae098c71b831d047e1f0415f82b102aa0dd4200856f2312095c25c86d50da21d5460c861c86eb38dc11f815501b2098c36f83a9063a0ac415f8295068604e40a282fb03ae001c85a83ed0086220c7148433184e07ac2ab874f02d20dd436985ab0e1e036c0cd86ed0d1208dc0074a41a24a33ba007c00f1b291bb60658cdb1b9e12d42538e2683372af453786ed25da1e044178abf0b26066c33086471481003e816804f001d1c3e0658d8f1c62101a2d5c3a51c1e036c6538e4681b7036c4e54557863a0ac415f8295008e155c72285ab1c62336c724800701962af42e08e0d03ca08dc68e8ea900db01b438782c099b7001c2f58abd043208dc69084b519b538c60038e311c92086468dc2371a3538c655e85eb0f5b08dc78045ab808e0a540658d8f001e373c72784b5043233c2007cf07205a3d548228d951c620ee407185ab00fe)))) (q (q (ReplayFast.packedGroup 6 0x4bf44e589d90096324456285eb1b55012e34f8b8a808b003c0438c7924e6011418c825907624ce43488456808b003c0438c7901b249cc36f861b02720fb40ef81d701960fcc0da804b213e098404781e5008a088429a853f0a822ffc1658ab90c72428c0b580fb0646340c9f0802c83cb117c165404583ae427c00392730596079437a86f717c21944022819e83cb0b2c93981df282218dc07d845108362a0a07dc6970d3a067a025c1d701b2021c63c81b50c3649cc71f831d05f24924130864d047e2cfc110843303ca1c0c31e80fb14ae012a110c087279e4f5c067846f12f5079621991cf03ca2fd49f041e5a022001c065945b13960dd44c389d9174617ac18241b5a4e6021c1958b0517862ce489c909f0a7e151c84e93d7167e194400e810882cf021c63c825907620556348887082130cac34d9139245605b2066c087267247ec29f83ea812f1a7434b887080d70cac34d91de808f38fc25e4045866e2fea007c045028a04cc020800f07f203640eb8007012e0e5412c8b510cca1a3436e85bf00e60a5421983f3229e2ecc0c9804727e244fc1678109056e032c035884f07c101ae065806b019a0f82084c1930866032c084884f226e1e2c3ae8155046e342c13a8d1882ab094c6974109819601ac6d380cd842a0332035c0cb119601ac6ce40bb9a2e08dc6c14097801e01cc02281330082075c71481d701b2003c022814501760fcc0998097021222645d98cad27e10426007804503ae03641fc81450176025c00385bf1766011c2198193019635bc066c3b5109e303205dc26300c1011600783f901b2011405d81d72436053c09394bd04b204942c780070dba01cc1f98193019a4e2416640cd83ae06d459f921b01f2075c90d80cd0f7e260c1ef873c819b001c06580cd138a28aa066c73d251638ec5db40bb808a003c1fc83f300e6458c00380bb01ce0b3452d8bb5019a146c28a8a1d227609bc36686c916b203cc62440cd8d561c0c65d8a07143902ee0eb814f024a06d490d80d9000e1b742df8b3f0e122a545da851b09ba03344ac8a8880db42b426e847f08520bf45a98a88808b003c2c780d903ae001c09c83f907e6098c36e86df167e0114039806d06360c6412c80f9227e295c51589c50326260a039c0070dba15a48f0863922ee12e2036c261245e01140eb80d904c6001c36e8b3f0d1a16fc35d80cb00da0c5c16580f5118e2cdc03985150a2e10cc04e84b9005645dc02385530176154c1f0884f17b902ee1f0884f1c063afa039c6ab09ba114451b8dea80db075c06c8263167e0c7403680bb18a2295c03989e3143a3ecc11b8ebf096e36da05dc26103ae098c34680d9000e323c9f891c50da22204479809d198501b635584dd13961c0c0368c5114ae2872036c89510f20abc50e404583ae036413180070dba2cfc2df83a901760a5418b82b1057e2f9c084917722ea52f402393cf008a1a6c60e40458866154c00386bb019613743fb84c5183219fc4e5815500da011411b81e51b723b6c7698f290f9e42da036c1e500da0f3464b878b19e236642138d8a80db4054796806d1ac905560aa8167192e346a0b3c2371da905568068c971b21042615f8e37245e0ea400384b9184e306460e809d06460e9426e8a8918962af205dce370752001c36e80d901964d148f0816707024dbc04e816b238a1454191917709ba28746208d2d1c2e154c71d40738e06295c206402d9fba3eb46a8879d0abe4d3a007c00f01b2075c06580bb20221004131810904b225a49a8802d008204cc5a8866501de2bd43468295086601cc0738a6b008e232c11d839880e72e4c12c82b706da272c4d7816d00e6223c0b44073800e0b4c240829a805b042400780bb04c6075c90d814f22c604940aa802d07660b3416286c50c222fe2016cb93052a458c0eb814f243609644b4840120220364065836d0442117c3e48bb50a36036c2718089047a00b44e5893b03d21d1c388807319da35842568d8684430a549a890110592127c4c189ca82ab003c05d810904b225a40aa88b50c7a296c4c34155801e075c05d8401021209649a8896904c6036400380cb02aa18f41c4822103c2127c5da851b165e13744ac8981127a27344e88c3716fa0a9434a42218cfa1b4c28b94890616303c4c0415582120eb400781d7029e049c0929163243602ec200825926a225a413180d9000e032c1b88cd705022ed40aa83e70442117c894869909ca0c8c19388f905ea05c2193c97913010bd64d38f4f0bd62662110d011019615bc05686a50a2a0bd4269830b130225d44d0822118d50bd606589870e7a2de447c84350886388a0aac3e3107219c4a4881548503153c444888b167e1ff2084c00f0176098c20080d903ae001c084804102661a345d0882901de10cc0fd8c8f09722da413086d50da2176c2ef8a35008e007c140893907310a0616182b70eea15bc36988d883f70774031802a821310040eb921b029e049c13089b3186102ee00780d903ae42d41f68263017609640fd83b3116a1b140848281026604543328af50d1a113c17a84e1093e117c16342f5852a032c0b686ad05ea13d4617833b060e06b217ad48917360c9a140c2cd058a15b455d4109916a010c5a8863d0212296c5b4898683f702ec12c826301b22dec00383ad03f615b42d8863f172618e20fdc0bb075a) (ReplayFast.packedGroup 6 0x3d5c00783231bae295c193816f066a34c492f826104ca0c641964335806a156c10c8e9315b60cce5b08746864f0c041918a57001e0bd47ab8bf3015210cc1938d311d261d1c3c990e31e5e010c85583319eb208dc7554327801e46ac914925f0b1626b48da4323801e0c04790832322ca08d47554323861601040ee8bf303a205f446a88ab00550c2e007811302b90c0671b8f1705ea3d5c1808d310ab62fcc9a882611e6a0eac02792111bae063c182c00f136d0c068d5925f1c6e14d4094840885eb0bd417ec00f04c90bd67ac91a700b6017c5f9800726062e9c11d8f2085e31644041861485cf1b1c37984bc85cb2354a5e42d38ad20a043d442c7a81a274a15bc6c718510a6e34e86970b32168a140c69d0d2e19ec48b42759d6208dc7be426f96760a4212cc67326ed094e29f853723ea242a112cbdd173608d411d843b1dd90886000826a840351f410b8e0083f70db40b640f998b603e20fac8f30522008c09341e7801e09aa087c60701c6043a0f2ccb50c79075e6c284b719d106fe07d81a4836b23dc683419f84c238dc604419ba10a22f20bfcfff1fda10fc7fd417b888e2f620bbcb55139505a6259844701a1059e0d282e10ee5058e0ef823d046208bc2dd871c824f014c064411d85ca0802084c5110d5503ee2d9822e81b73874157905881732bbc0af926a813f113c355409d8f5a419a04dcca71951025e35f8a8a80f30b7407c407385be38fc0ba40178aee07d2007c263002e001c2df807300f2003c04a809f0136075c45484e9111a2fac05c882880e7003c00b81d7000e0fe40a281390dba1aec04e80d9121e1c7459f8a8f1c5e2a9403982cb012d027604e800e819b05fc0df40ab8dba478200bc079002d027609c87b880970c9466b4017801e075c00b811b0232044c65780aa802f012c00781d7019623bc0a7809d013e19dc00b81dd0a7a0784371879705020de4130404b801e075c025811b0262046408980ab90524384412404b801e075c003809b013e036402587970a6e14e429e856d11522e9c547890f0e3a0fb43558e2f02c22a9423f82cb14ae230c62483a4809703640078095013e026c003840102721b7c5d38a8f0e3a056c0b081d3093a07ec1f4804b052a23a418d80ab17ee1d7a055ca53023a10ac53383471349012e200800f01b204e45d38a8f03a60fa404a809b0dbe056c0fd871d013e001c025831904b214b49358401001e074c1f48007015608e43af40ab94a631744c3404b809631243af93eb06b2516a025d1e5130e012c9838c5c813b003c0eb8836812f295c26e8a1c80db1adc32d406b85e2301c8da4061a7362c1c36c404b8ebe2c5a023d39d0c46262a007c079001d00b663487c0801f00b4099800f24e603640eb846300c214649f88af50cca03bc0a282d307e60fb428c8b69010e31e4939804704b2012c035816b22721144275840680d718cc98482f1058e114428b863501f5012e043832b17862ce43b1816c808f49ac1308a8502d62e4ca0240458aaa17ac40491c0805b0114007808703be001c023888d008600b412c93390d761002016c00f010e077c023888d008601145da8bb103ae053c0938125243649cc06c804b00d60a5416682c508be18441498621001e001c2f98bb1010e31e407980cb118214540168cff0ebe2f7c689406b8096003c04381df008e22340218045176a2ec40eb814f024a458c90d927301b2001c01284010dba2cfc8f08d1f1a0a0d8c0bb404b801e021c47b81df008e223402181d72436011463c9273000e100402586dd0d762f9c55c8c1b0349012e0eb8047001e021c0ef888d0086011420088f7176a458c90d8c7924e60364003838b00961b7435d8b3f17ce1a6c0364047801e49cc06c86df008e0c6412c816716264ce2023c00f010e31e402280f303ae036493986df015601ac023909f011e07945418139000e17cc9f88261052a077c06584010dba1aec2948be715721ea419b816b02c6089404b88c1013a00b49f080cd27d60d7c71c8960819b50ac7fd9049194a386a016d1fd0059011e0eb800f24e6036436f8e3f010e31e4055806b02720114079800708021b7435d82610be6011c18e8b3f23c22ae49f886c70d9e2a0c3108a5718c61a9c28b809d0e061e74505406ba4e62c145e1909f0a7e151c59f865100d502ae007808701b249cc36f8139008a077c0eb8007216a010c1fc888301560f5c06685f327e204240b4802b213e058c06d941928b504260ef81d71c7e011c2388301239e18ea066c2fb010e49cc0ef80d903ae001c065834316020cac5828bc311ee0afc59c8245052a427c29f85470d4a4fc45918b3f0dc2036ca138d03019a079c0848a41288e36b474784af1d3904261068219224a3362066ca6f157e066c1d08781105e082c1068d6d1aee197c6c48579070901ae9398087167201ac5a68108808b0fb4007808718f249cc0ef80d903ae001c06580452436053c8b18bb5024e03341f9823f04b209145b4819f036a0884a00817b058a2dfc59f8333034a1bd434e867921520c8c4bd802d0ebe08ec829422183ae032c4e58221229a204431e86d30779088612e849f163106d689c8231213a0b9a0cfcb6903ae053c092921b18f2001c47b81b5033e05ec48382310a8e2a520cfc19f0dea32da0cfc69f0c6a067a0dac1d72436001c065838b004a)) (q (ReplayFast.packedGroup 6 0x2da414a843302ee058c226846b27ad058e5b48163251208ec7d64163a51240320a7c1210c7a301455c80870142058c1b9827f0589048631e8263001e2cec9668087014e010c03b8aa7015231e40908cc90bf615a437a83ad15f104860e8814f0242458c474800f202205bc14a851900022da41358265074e2f44a55837916c608fc36282c509d62fa413684032146114c347928908921ebc3d987b10fa61d9c390882113a6276c48e89dd13b2265c32384c301a631cc54682da8d1f381c61c90068c8712cc3474465854e0c021a2c24d04c10af60fc826083fb162c0fe42b38c462b72066c26307520af41ca813d268a033458288ec84ab0acc0788345027a0954159846507620c7212ac26305be01cc114918f048e09542fd86ba88cb190c23285f90db91ab61318bb90d323702352c23d0d2918d631a863703311a5613181d112251a4625b8cee8b87098c36386cf0daa0cfc65f417b82f640dc21d9052891748bc1304363a45e2a141b140c58baa48bc06241a9889606a2049c0931bee117c1fc8dec812737cc34885c319c237e422f8ded046e36dc0498df10916201437c8b9507da37ba245c5c30b1e29146fc82371b6e17ac2b091c1091637bc30d8da08d231a446fc845f1bda003c11b8db700864b2a348c45f089e37b22e1c45f07f637b222fcdf908be33842e18057046e035c6db45c39b4237e42e18df71be6166e221859a8b87117c1ff8ce08b3717ac08f445f8d2237dc2e190e30f1a1bf40338a4525120a546fc82371b6e00cc007845f1b4209143c482650bca14b42cd867f0c4a18ec18045c39bf208dc6db86911bee157c21e85c31be2236c5428b811b411a460338df90d2a17e42fd86a5042a22546ec8691037f098c64f8245003604740df46a58bf617e46bc9289052a1a841808ae914251a86131898c8d2b37e46f98033223a08dc6db87950e26003c84c87291b411a4611b8db68d1f12c4180463184c618c2344c00f213119f612691a680bf098c02f442984c610a2332c665082901b6036868e84ab098c12a81be8cf31eac3a28803054a195c25a86850c590cce15783328cef15843734671847608d46e146158c2a5102335cda3029a082c67145039846008c2814665898a1282109c21315c1192644f8fb28c67188c8054631935a4342315caab121e2b02310c00f215506de1dc81b68c3b11542d388a08c330b8c350461584763742107c20f1c3d17ce04a817d078a243a121c5cd0485178e374889c80db1abc036427d8a8209f410240ad815a1aa22efc44f25e914be16e896287cb1cfc3a286f910060f94297883a8bb30ae498345978bb2165c21c8433008608ec4788fcd010e436a199c03512060ccc93345db8b2e10e42ec8433001e08ec97a8fcc8bb3165c21c843f20a1165e2cb90348b63062c59f45ab801e02a22d4c00f25e9165e0078b03008610e4222903f086608dc11d92f525963b0a2c8c263105111962328b08828f098c0a3433184c60cc2274c55925a105ee221817a803f007c274435b801e0d6a1a2c6d50689067602d819c8aaf0dc43f1454f801e4b2a2a5c041014615260c38263104d14ce0dd87f68a5b15542a44529852a31fa28ec29511fd13be0af89ec89d3004445644e384c622e2270c4471b35135e0738874897b26ac5b6442f8332107c5794429845208ba046c42f011a10a225cc4a719d5125e4a1946c891b0a8c94441fb86f207ea244ce1320b51206018803519d10bc625782f088ff156c2b38ffc88df273c51b4463846e3af221ac39318aa13bc4968aa908ea2b32206ca2b060e27ca180c301081a382471a84351c41117e026855f04264ada215c707100d10361fc840d060233ca206ce33081a10ac71a4435888610ac21a4457801e4c4a21ac55f19e6201c3ca87130e5236c2215cb75046e08ec6e2805f1bf50c0618083fb1c110c0671a83c7047637ec11b8dc5010e47fc0ca803b001e029c1808450884f0cec1304301846e08ec6e283011bf5106e01d81a8881b38846d882130aee38d460a880b0e221ca2204c29702810fc62bb8c1087d3006400042f3a3120bca1f3c1910d550f7e8bb86bb19350f3613582610bae095a1dec4c525c50e6652a89eb06aa0d844fa4395848e38da1c4d2350703091c13043758a222cea1b1c46704aa11a21afd007202a12bc7034359842e0a120edc6f103b60eca07cc52501f10d5e14a848d14b502d61c780b4823b1b3c36381cd02390d1636382e1072d0cee1968264866f1bac1879492866b0e3c27880b58cd6147c05a405f848a035c130805b00be0eac58043318322051a193c1c515fe0c3c572432380162b6a052c00f027e04cc0524305896e214a088c215054a0442139c21904e61eaa17ac56500620a9c10a81e885e300bc15782190c1905067a282f51eae0504728820d0aee0bc469887290e26203460a8f5885e33d6417882f51eae3d1401a8dd700723cbc0078bf311c2112c79d908f07e23cd2178c00f0282394417a8f570aee08342ad8f451eb217ac2cb880d0e9243a40a682f085eb0bd41ff8d3085eb0bd40a08e51009a082c7a294c508863d62180c03b01121fbc2da9339231e2ca411842f587f23cba178c03b17e63c5c83a87ab26c20bc46eb4147827e0c120a0c2f5048a0cc207fc05703ba00ec06e8141026a051c4d680ff194205d217ac30105ea) (q (ReplayFast.packedGroup 6 0x6d437180c905fe059c1758253295a093a088d04d1f1a387c7ff81111b05094e5e480b6849f094c21841b584b218441bf837705220a3400e80230d3e1a641be827b197a0b840b381b5079a032612780c919f509ee308825906fe0ddc146829102560df413d82ff068a0bda13dc25906ee18441bf829100460a3409586e304562cec35181e1164e15b4228422b848e08aa12cc61100a618dc12c829102b62fb40e88375032d03262ea80c884b3057c8e980530c6e14dc0e8918f11da097208dc2eb0b160814056c01d0d19014e30884910dde014c12c80ad24e20ad408d40ad80a61244377825917da457430881e1239e02b4249863f056a0af417b40538c22078424884170dde1a5c0c583d9196218fc0d2849905da09ec175870b0b320004029803b005512660c581830a221bbc3f1800100764b2c50f449383aa1bc465883b2892332c4640443d801e32aa21dc8b7082d046e08d81d106fe473c8ae8a9118da457c2cc877500761fb402b82f6883709645fd400380061fea20cc003212d0f9e001925c87cb000c40042ff8d3e1a640d242bb8da208120ccc1290d2903e60c783e681db3e247cd85eb1f3103ae6fe8d1281d31b8c1c340a581f2295a002c5690a4a0662001c00307e60aea001c0050bde0f9407587790eae0fb442c8003014a1a4c17f84a510b6234c15187b4814b0fb442c80a523ae4b3442d80e1096648ca001c77907ca0fb442c855b01d61d5c033800319120294074869323ae4b3424f885b01c223e4139928915b6032c219816f15f903a617f885b01da0a5c62387cd01d103ae07583ed10b103ae1f287790432051442d82ff0d26127c20c829d25122b7421984b30eee140c35880eb0e290f963fc800507ea17ba17fc4ad186a20aa15dc0050bdd03ae3cf87a305fd0016002869301d6216415d83ff0ef24a1c3cd86f90f4e1e2c1f28433226d0f9689b841b0eee1c5417f83e50d61106e007843b08361ac21f2c0a50c1e4aba15dc0a5000a1a4c30780eb10b21fe4019843d0df21e2c38a855f0f3e0f443588447255e1dda075c043014a15b415d83fd0ef203ac94342bb808602942b687f9087a03ae844906d0f361c5421980eb0d61001600283fb05761fe43d287990879001600288588577029493087770ada148c836871509761ac2002c005094a12b415d83e501d10aee42d80ed814a10643bb82bb27850016002878b0df203b2002c51f0a420f942498491000a14ac1e943e58f8e1e64076d2870ec20ffc3bc40e98c1203a424c40eb8f4e2f3a02ac05500a61522052c6830e2a03ac2bd80ed10b212dc42d80410322050c00780a5028a1fe42a684330eae1ac45e790c305e903b634180eb07b215ac3bc80ed07ca216a076c52307f60fb43fc85ef0ae603b21f2c57b01d61a0c1f28693217a453a1f2c4ab095e216442d8043089e064405240eb8d061c543bb883701d621642238b310fd21e4446f40eb8eee20dc38a86830a461484021882910b603ac3cb856b055e1de41fd83ed0ff217bc076804f07c903ae219844b01d61ac2414c8290e2920de38a8683096a216c414c23b0f6b1ed43d6c18f028d1d863fc843d8a46148466342ff887a2f3a100c3ff05f60bf410089bd04c108061fd82fb05fe1eb41428447032a080217fc2fd04c21bcc007885706f207443b0812914160bfc1868a3c904f283c50685c5145d209624786f48d5b370434f86ac903335a40f3480b8bb6415a404c00f167520160af836f032d0cde0e7833680e350fc03840c587e60fe406287fd87fe00023fbc64715691f8e36886d28f9f02ac3dcc6ef0d411ece19281668f6343a462147af8f5e0c0414e81408f5f0a7c45d432182a60c8225cd125060212e467647839d2600c49514229845223da1acc7af290d0a1614283590f051ebe10482171d111eb610482171d351e4e86880858106021436b45f3a39e468423389570dd9098e13185f28c33098c30c462b84c618aa2d8c2630b611e3613189948eeb098c645477384c626b2052c263014908a613182288ec3098c5cb41e584c60792140c26305010b4e13182d28537098c14d42ef84c60bba0fac26303e903fe13180fe85cb098c17241b584c606d20b3c26302cd01ce131807281f3098c07c475f84c630ea030c26300c11d561318a70811f098c047474f84c638fa025c26300951c961318b668e43098c62f470f84c6332a386c2631991133e13184ce8e17098c547470984c62452383c26317191bd613188f28ddb098c61240f584c603d20c6c26303191b8e1318ba68b5b098c2d646db84c61b6a197c263065d1b7e1318be087c7098c1f146d984c61ee234dc2630d351b5e131895c8da7098c5bb46d184c62352366c263121d0176131805c8d97098c3b046bf84c61c9235bc2630dbd1a3e13186d88d1b098c36b467b84c61b4a309c2630d951666131868c8b2b098c309452584c619ea261c2630b311126131859487ef098c29240f784c603da16dc26307ed0906131824081df098c07741a584c606920bac26302e909fe126947484f3098c5a2422184c62dc20b1c263167d053e1f684508243003c043863d26e218f46028ab9001e053c0908af906da021c91493dd0f120882090c00f010e053c91493dd024218f4602822f15721bdc2b4816306da14641104163801e021c91493dd001e4c0c1628279040a) (ReplayFast.packedGroup 6 0x3c2a20bc943042a0bec45f8417115e0f8220bc21512860bec45f800707c20914202cc9f04c226f498143d980ea01dc47a42df8792256a13dc00f035106ce230870e821f150c6e440f9a536240a06fc75f0de90256021908907f20fb42d5827b0516003c0a680950206037c0e0915d234603e429a853721ea11a4980810e81bf037c021800f259616ac0d98708821f0b7c8f28499021d06ce0d981d507990b7e5728d030d16509c2228a9a81bf003c145827b0b56010c844927701be14d40ce82df030e0b2c46b8ba485bf05d4247817d18b20b2a145c27b0b56010c09c841684f716ac021827b07f64224a0180de84f716ac021818f0312105c0e0927707f6422429b85390a7a037c1b982c9157203d4149812d138e07041bc82c905d20f32131c36114c9074e0d283290c25043e248905281bf040c04a804324ee14dc29e85ab01be063c08781d304c6051483a4263831e05f414581450b86098c02d885083a7063c67a8b9e821f463c1ad40df8b56025493b85390206010c08780df0942008c00e81d3014d037e04a92770a6e43d408185ab021e2a446dd80df0f6e026c5048a1b142233d4202903281bf025493b853721ea040c2d5810f152236ec355915d0a7a14e41fc804307da09ec06f8197113601943c482de81bf1aac06f92cb05bf2d7c5cf427b9522457452b882501be4b2c1ae948d246a09ba087c5ab012a49dc29b90f50a72154c08183f900860fb40c484170382058c6dd83d9021e09ec16f9069055e38b216fc54f072208dc1578f0484f7062420b81c102c605bc87a8427088a10dc25c827b088211f416f8901207911f60e0818915722ca499c444184f6418c25a8e2485bf169c10c823705be01143148efe886f111487a854f150e29fc21b84c708aa0b7a21bc237183d109e2208427086e38541579046886f131c21b8a86888309ec249410fa4ee14dc87a85530a6a010c22084b908fa043a249d065096a389a087c03109261ec439f87410df21bf4087897f0872165c8e09018888305bc87a854f1412286c5088cf507221014249939720750f6620b854f001e2cec2208cf50749043e8209029172a419a081c09502061452052c295014a296a081c09507b214dc87a804321120fe41f68195021e144c08193c708ce10b6007835c873735ec22a8d7085bf08dc770410f808610b40218095211242f41ec800f259606540c887b70902060c0c5816f0aa61c2c2d885130cfe44ec16f86f50d0e083c244810f0476321204ac00f012a010c1cd842d838218aa1cdc39b012a16ac0ca81910086422485e818b25964b7c38582df0b62143c1fc8dbb17ae52341ae842c85bf0b3416580f505be0a4a216c51d291a12aa1cdc4bb012a0f6429b83ed011210b4848839a897706a404a90bd0b5616c40ca804325964b7c287818b032242241fc8dbb17ae1b14a46835d0a3a12ec16588490ee912ee96584ab904e1a1a24cc9bb01b3277427c89ca812b12641fc804307da49dc29c853d012a06a405388d70e9a462c041948d191a058a04ac16101b2037c04a816318ca2ff43dd44998086508405493cf216a036406f84e70e9a185c0b144939a064c0427a449184763f2a23cc2371dfd043e58e810f1e7911065de8b9d1705109e8328e2720c2362c2b882af04323e5439180e101c63d2c1588b9c882f1b640c4870885570aa4155830088130a9c20443919b7e08dc71641a9808606a21c7c55d0c5a18bc342860520910e366e9899e863f057485588dc82570e441c6838f146100fe6f0812b1bb60fe46f3812b1bb60c7c095803f1bb50c7e225844f063d04ae2498db5010e077c1e38de9082e379c11d8dd90256337c01d80dd23fe1fbc9b082db17921a9220bcde91bb6166c6cf82371b6a08ec02f8dd8863f37a42198ddf08a20c7c2f585a708aa105c3cd87f100121b0420944178f7a11e2169c00f00be0914213403f9bc237a401f8cdf1bce17ac02182d3063f0fb46ee42d3863e08dc06592cb1b6900fe6f4803f001e4b2c11b8db482571264169805f1b3e082c6f48ddb082e04aa169c06705a600046f4823700be36d2169c5690dba15f435d85bf05a637946ed8567006637841f9844107a237743c59085092212666da8493846e37a2248c06700be367c000820b0d76119695492b28257376c9448237025636d222ec1d51009105e2218de08257296c3d78295002b0c9455c80871782151c115829126de1bd400a812b0d9a2322147c28f0a35103e0bf8ccc85e70fac2c482f286970fe4000406d8dca0d2c417806d0cb6211435e941a86971b9440d88430695097e12f8e611f410fa6a13823710f50dd634682ca868b22dc20b8a9283871584481868503850bde9fd866085db19fc0d142bd806250f2147c99b0a2d097601a825c84f7129c254830084bb240c3a3872b0e7e1f14157860d08ba13dc85c417f854a11920bdc17b02fd04fe44d86ca80b704cc09f8599116e051c2a5805b0efd09663dc863c84a7158c9b1424f810e48a211ad2e3114d01ce15a807304b9080e3388235095a3bf20f0c40f1815073630882b90c7d06d606481b502ba4c0c1b8869f0d3230f430882b9051e0c940f085690bf2112439082eb164e42d41f441b58c220ae4064815d0521059e0e68202819318440f0825906fa1a641bf869f0d460ddc5b28bed05220a34011801d0256))))) (q (q (q (ReplayFast.packedGroup 6 0x13e2140d2cd1e8d04be01b872d020e038408584ad09ae1d24080812f06a20a0423c852f259a0fba23cc28106a204bc39684d70e9211e42b48d03188d11e6396812f02021d2408584d7095a0d441408cb1093e0fbe1e38d87168e08546234281893e0d440978611006e1cb408380e1021612b43a4810108f2258c50182930572138c62383ef0d8e1b3c3ef8281117e1464101c23b04050a0636a829b0f52096c14044e3878e138c5b48c4688f30f1c23c84e3188e2da45768bf689c70a6c2b48cb1000111e630882eb05ba0fbe62384791a7a334c1f78d8888f33a4c10a8f9307df0a6c3d4869708910d4624f812f006e1cb408380e1021612b426b874906a20ffc0a68f9519a641821a8c23704760ffc0a6847906a20fbc77d44799ebe334c7ea43ef857244a2097c72d021612b425b84d702020f1c271812f093e417c11d847907de3eca271c7490e5a042c25684b702020f1c62384e3093e363410a8f9688c7118c7d144e3893e0f044ff82dd227e091423c906489af12cc085446f81c22b6a22cc44b08cd106e089916487bb2afc18789ca80df2fbc0378512853715a414d82f682771dcc914406b80d6497a097c12f029a3e8a097c03d001e0c040bf83ff20d6085c3d587410dfa0fec1fa901520b640bc94484e90bca0f7201ec113027604bc01e800f0b32028a1f3c561271d0d063e186b50e050bde37b90fc853317ec8bb428d89fe43ea112c7af054e0a6210ec50308dd065e2ad856a81b313ac10e80d9032e0df412f86f1086622c404a91cf23421e7420d8224832f065c4e54275822647c20cbc21d01b213ac27689d5001e10cc39b8a3b02c2044c0e881970112067c380826b10121bbc383425f83aa05840898196843b24fc27d89ca83730fe457485a10b3e003c45b85f90bf60fdc27c8be70db6072422483450eea0a34230819d052a06e408b815c8373144c219858b07c106be021854315d60d0209ec00f035e06e427191628263003c09e813109c507f64d88a7b03a222dc10e82fb061a35bc500812911d2166401d83ff04be015c0fe819d0d29097e0078b870d8e30f210ec11303a2003c10e825f04ea0ffc8b1921b05ca0d2c1354275916e09d46a0803b00ea04dc34a8f9f0702519a12fc21d0b1e097c13ac11303a222dc0338e5d22a2486c4d98b0d0b2d097e53d859314f209842eb858f043a29bc08982750a0a29f417b8623048a097a17bc3b5035a0fec0ca8b2c84eb29ec2c98a7904c2175c2c7821d14ea191c537800f1246141453e93fb0c7a04849d48835105a1c7c06983b5291a0fd4a5287e704ea2944536845907cd08765378a7b001e053410e858f0b2629e461e86ef14fa188c17b84d70c7a301459282b50b860f8226bcd99047608dc1068d571a42017c68442f78432087600788b7043a17bc13585f90bf616842cf82f71bc6135c3e784f7062e153436d85b689af135c0ca890a85ef29ec53a86470b7e0bda2f7c21d001e29ec53a8647187a1b8433085bf905a1d942df45c3a0f22ae22dfc1e30416280492385be843b003c0a68a6f14f608746ca826b187a1bbc53e823b0c46354c5928d96843b003c0a68a7b14ea29bc08983f907e6078c50083171472170c10e81eb0c8e248c13582610bf21f9c53685ef106a20b43ea871f0eca0e8c8db88d1242a29dc2428b9104da034c57f80a108aa14346ba8a83121917be32f82f70c3e0dfc57445c38c8e1d4c3a887d510660e8c46882f714ee121451d413f916e04fa093c00f116e08f403a81270d2916fe18b8a388b2f02542004499847212645cf458b83c2185410592888b1315d42bb8e7c830f425421f94c282fb18443ba4113831e044a08cd21d10a1044e09981d1022604640be81750b7605140c382608a9b151c5f385ac8a4f175c46e42818456001c054852716de19cc8f38be30dde22dc226850509860a0413082271981129e60b85310dfd040e227810284bb129c12e405b801e016a08dc6c70235084e01982128a7b06e430c42ef848a0bba29ac5350b15004e009853c84570ddc2a6408b811608aa15ec039057910be2b68662811f06ec04741638376162200fc1c102c5007600e801e85b7001c16d43df916e10ba191c5bf07bd01a6034832280c301840ba406f8f9201ba1b4c39d06d10a062b4828080d704a4035458b8a822ffa047c1af011d16260d7874e82c706c40b1432987160ca41c3457b84be15cc25b828486530ca416441d3872e0bac0e94573807e085c1048dac85330c040a082990f5d12962b98e2b1c0a12947124573a00a12cc5d4456b842e4a443d5427d8c7a09f431c455d8eea0b2a2a7c6f10b5e47ac35341db8de22a840ed80a88a9b48b400380c912bd15261fc8c888a87021c9ee453d8046021c46e452b87fe0d2a291c687047647b2290c5650ac2416a22fc56d196101c673b8fe91aca4acc99e807081df0a94151845e80ab00ec12785bd00aa03ba28fce71185a3f9a28ec851135e19346374503963e2f4c51b44f98b3e277a27bc5f900091026204884a8977183c5c444ab801e3082249cd351a86110c69d4491800e00041da9303193d123e8d3887e86772a8c54442db8bae17549c84011803600443f780dd26c20b6a073c0e71bc6448a0c3c00f067503be0739165010e05f40c3891100562bbc12380ee88fb42643bd4437829a1dea213c093054a) (ReplayFast.packedGroup 6 0x2a0a037c59f116e01bc2a3814e80df167c1fc802907fe003c45b80050ad213e48b3845123c218e412085110a32459403e834a80530fcc00780050ad200a414d90fd05ee15fc228808900dd00a61ff800f116e001430f858f0b3e17e42fd814f04b21c3429282410cde1d8c2db8423010200040ce8b930ca21c3c47488610156039c079810f168e00a44d88a75022a29da014c029080e2b3c5648115842a121c6c3410f9c7a0454087803e822b04544b8830f127d04568b484f103e503ce55f8a6f12520f7480540e78bf217ec3868005116e167c0a7866f089a16da014c30f127e1bac4d1802881830f7453740ab92fa04540b640818bf217ec38688b70b3e053c120852504b20ffc0a2807d8296427c328406f916e00cc4498448806715f435d826504d648bc4ab8430800b0fcc45b803300de01f4040851b0a2a1a5c34e84d3084a130c00286350baa02aa040c0330102301437b88b7029e0a6a040c3f3006601bc91782611812017414d407d87e601bc917808080df00cc03e829b006615a4037800f01521a5c34e84c3116e060c11580c9032217e40a787cf0b6e50e404586b680fb16ac88380330536167c45b850f01e500ce01982f70b3e076c019c00f006622dc44991e70b3e02a41bf91f5029d00ce007803307f215a403e86f121fa15f4060857f02f6255c046c0890dd901f6007803307e60fe435d8269245e0d74881817a806700cc1f9808d00fa003c0738327245e031413440e783ba0234007827100660ffc1fc856901820004073825b039a0dec89f8b8f0c7d01f600781dd011a01f460480a881831bc445b83f30ad243f42be835d0afe14d417f80c10be501f645b808d03ba00cc1f985690c3e06dc87e857d0d761b741ae857f00f906de2c780c5036e0712138c1dd011a00cc30f858f05361a8c0628007065a071419381b683bb0bdc2cf81db916e03ce602814e811b03cc17b80f321fa15fc36e86bb0ad215f4443803307e6003c04640f380660fcc30f800705f6163c07981c500ba06de492900b15fd03ce91781ec811b0d7403ed22f04d2119c4ab808c806700cc22983f307f215a403e8b5d110e0514062917721fa15f435d86dd05ee0c8c079857f0bba02344ab898e81e73dac7bb8c031cb101f61f98033245e15a4443807d073e06dc87e857d0d761b742bf85dd01e60234134895705ed06de24880c483371ba42fa407d910e00cc17d80c521fa2f2429a403387fe00cc03e819b036e076c29140ef81de4a220edc1db052a146426541db85f626fc0ed863c836f066c03e83f90931066e03e803307fe0fe46c18fff1f9e0854246407d80660ffc1fc8569039a01f46c18fff0b9e3d0a03ec03305f60ffc1f983f90ad201f40cd858322ee001c54f832f0151066e0e6944f03364a2414a88fb052e08dc89491d71e6e2ccc753419ba89e066a03ec03305f60ffc1fc840300fa00040db419b9aba39c4793803105a20a5c0cd851e836f15a487e857d0afe0bfc17b407d8ad207742c1917700be053c2fc85470b6e378c31c403387fe0fcc1fc8569073e133c03e8f6b1eee00cc2af83d108f21e2c3ca8f7f0e92169c11d8f5d039a3c340db805f18ed06de8428e5928a206dc1388c46899f221c248856907fe45dc35683f9093202ac14a84cba51208ec56c449187f217942fc85fb0b3e00142d2849123ea0afc24cc23b1f5112462af814507fe12041e8878f1026068c33f870c873f0ffc1fc85691f1a3ffc0a28e1f226e1e543a484910bf217ec292839f1f9e0aa49448523037e50aa248c56922ee1ab4a158fcf0552311a23cd0a3046e3aca03ec07d07f2124400089ef065d01f636e87a907f201f42b490fd0afe15f417f81db03cd01f603e8451053617e424885fb0a221c3203ecd430ad20ed411d88db0b6a44e4699834b1786073436e807c885343fc2a2899c86eb0dd418e43ef862a15721cbc00f09950cbe089915085db1abc35c85f485774164825825d20a10a667fe8e71263a3572098c113026107fe292863e83db017413041b98bce43ca0a7c5fb09ed008e3098cbd004623dc1e6413f849623b415d406598f217f202ec25b07521bcc18d8319001e053402e80a911ae2cec08981ff012a01942fc86a1072e1c1c0c98a5713062872032c00f0752053402e80a904b60c6446b81ff0de607646008139099e0194073849880cb1a3c0e4842880bb053412d83a90de60c6c18c81d9001e0174098930300ca3004a4683e327ba04e42cc4065801e4c0c0ff815d0b1e17e4350839715d2295c4c383f9001e05741cb8a5714561c1c1e089e9128e288450c89f113c621e434081ec80bb044c0a6825b07521bcc18d831903b2003c45b8b0d0b32028402e80650bfa0fe412c913f0372295c4c3813f0a1a1c3c1e08a1c827f044c45b82751522056c3f240658bf2175454c8401027e040c548806480bb1bcc1f98c010bfa30fc2e8805d0306058459b814e8503003c09d412f80324f22085c2810e5a042c25b8037250a04bc0a08107095a1d2407092cd07fe3d24669814d1e1d0a06396810b096e00dc942812f0282041c07084ad09ae1d24389828107de34ac23c82991d263d2214cc1dd053615a42c185e51e963cf488e84430f1e0a642fc84f710260cbc2d282ec88f334ac3948e4c87df00dc39692850216041c070812f096e4b340a04351916e)) (q (ReplayFast.packedGroup 6 0x32e1e380bd005e001c2f287ad0bbe0712031c0cb00ca00bc2c780070bca006c01c81110a4608dc244810125ea018c2198bad1d6504460658065005e163c13086f30bfa09fc11b817a81970194017858f0bca032c12c848103b6006c088823701f5076e12c802f000e17941e381a9017a08dc0e2cdbd1df23bcc77485a7087e070a088c23702033be477984470d0a14b2065c33100ca00bc2c780070a4608dc10784890bbe03ec52f801a80cb163c043806480d326a442b4063800e1dcc09d82770306148c01383810f1900be01782331c3d00be0348d8300c6006c2ad81db005e3a2a034c0cb00c7018c08082fb078e01a41fa800080d3018c08082170072163c2f2806920b62d2c52c406382223e342c7855b04e6018c2c682bb029a4d445d2905b038a2e647a189db13ba0a7c15942739d16179408f84330c6204c46c1802f1c3d044681081011f1a17940a689c91b05040681085750072156c00385e5042e15ac51f8e1f0866010496587ff0a4501a62c782bb07ea01a402d8e1e80d3360c17d83c70ab6001c08082a5242209cc0888069259a05bc0ae42bb8b1a018c7c6861b029a2e940e281451e86387c14e8523057e261a0edc55b0576416c033858f038a040400385e507da408402792d1242220347c6874908be3a4c0ed8e3718b90aee033858f038a17944818a5f0e82006c37e92d107da4082017c0670b1e071401785e51789077e15d905903be3f32187ca5f1c3d0c2e1258198860712dc48180d10e8a17144c241558a7a05540ba42ff8252017412d86f30ed606920e9c0c70bc2058c47640f1852a2e0c2048b4f01e2074a17bcb6902ee304a17ac42705460aa401f42f18aca0f9a15dcc671c390a6e3248092836717ec22485a103650a6634d818d0a2d075e3638706838f075c14c8193041a082c0f5814d0cd60f046b189f91aca0fcc25a8d591ac2006c2bc8051038e1b7424f92af1a4e0aec6ad41c7841608346b183f31ab215e41dc801b1aca17e42fd8595093e126c9578d27098a356c21486070b4e11540e3429983ae07ac14d41d783ae083410581eb05320bc4321820b03d60bdc0a683c10dba0bd217bc5f90bf6190c10581eb029a0f042ca82f587e60bd425b8cf119da33942218c0308aa4abc67342f59ae236646c9844318064abc1cd429983d60a620ebc20b03ae2b12178c14d0d222ab20ebc14d03ad0aee303861c84130824684429b8af60ffc4364299807e12dc2bd92fb07fe3512138c3c72222157c2ac800520ad09ae381815f073109663d6800f0481015606e80548483106c29142338226051a0f9c30b21c1033604380cc817b006c1fd80bc83bf15b40e641dd9c1e085c63b41db84960914291804326c21ada05ec0bd036e479412280fb046e07168bf905680470fdc158832500461eca0dbc3f9003502b616e80ad174905ee77a820d1c8103ee77a82191a2d03de674820b1b5102f600d80cb017a1522066cc7b04c203ec1d881a481970fec00d40bd83da0bf2032c261004f1bcc032401b80363ff40138219042e35740a68f6a804f2f947688027052a032c7d480151e4e0a7414b80bc81970a8c15480bd9ed604c46ff402780363ff407b8d5d1d261cfc84280cd036e05ec01386a31809009e5f28ed101ee006c7fe8d5d1d261cfc84280cd0b6a06dc0bd81950a8e14dc29f80bd004e0cc46ff4027a002357408080cb17ca3b4401383a918fa0e1a013cd5d0062006c23f8be51da23dac5a48907073a009a065c01b1ffa151c33f876305e2126c7fc40bd832a2f94768801b1ffa077c97a93cf019602f418183eb1fcd05ee5f28ed101ee006c7fe8d5d1d261cfc84280cd0b6a06dc3a28803010e3ffc7fd8451156637fc0bd90010cf220ec7b586071e4e0ac400a417b97ca3b4404380f700363ff46ae8e930e7e421406685b5036e11445598dff02f63fec2d98a89095212ec7fc40cd80362f9476893390f12033207bc0f7036f3ea411d8ffe81ef2f9476880dd00aa37fc127816f010e278401d801b08fe077c00887ef167a00ac7fd845101c22a143918247095203dc7fc419b910a1e044178232819b08fc14c401b87fe3ffc002900117ca3b4400d853f0b02160c7f38e71178e07140db823f1ed64acc11d90851f521cfc06689031bfd006e6ae8fff000a40045f28ed1033617e42fd81db003639c4000823b1f5203346ff82af0ced006e2fd85f9000a2f947688245193e017c28c81bf04c2006c7d489bd0a9e136a0edcd5d17ca3b4410a8bc7037e3daa0cdcbe51da2168c29b8c99178e35742d185371ffe066c5f28ed1193239c4026800504763ea455c80cd26260c94065873d2885066e2d1853717ca3b4464c819a838b2f9499c8ed0833735740cd8f6a836f39c46ae82f50e7e42145f28ed108ca3f9a0cdc00520020bd43a387110e7e421401883f313b63f9c32e851e8323194c32a865708310216042922882db0a9414b8dd4829f0aec70e411587e60d8a087cc2107e648ba079c19503220b12038c0310cee1b9c2b38261047e01c2073c089164102ae0438c768103010c053406f9aa2399c33b8fdc806719c404940298b96066a002c00f000a15a41fc806f24fe00a422885110a16057458d402987f200a400788b70ad201bc93f83f3010e183c2da916709f215fc019406f87e60fe4014800500de0a6c228807d86c6) (q (ReplayFast.packedGroup 6 0x3f340438fdb088a01647d793dd0ada032432040599fb6021c1e384b311be1e2c842806308a244e4026896303a20572026d2b31f760b3c14181f100b201346a94063967627845018d53059e2812017c8bf28b63f840d5802b848a04740664025849e3d8c00c847d02b1008e006807b219e028a00cc019005610cc1fd802280330064017815f00c60194641802480cb074408981290a76214447686c7179217f2031c02f03a2057c00c806304b600940fc813e80c701ac92f91ad05d60984a4682fe805f074400c8007005e018c03591ab235a150403481f480c700bc02b8019116e096c0128077061500be00c800700c600bc604819f004a26bc42880c9056d018e00c825b004a214436383ff235100be015843303a20064003820105ae04a44d7885102321b1c07a939107fe215a015c019116e00ac03a8077113600bc012825b07fe1b5c6008083024d00be03b8075022622dc0cc8bc9291a02dc17f885104960982015c075116e01dc44d8113007e00640b783fb07fe1b5c05b80830056038416d85050bfa18f4379872704c2092c1238851005e296c1128383093e0a243df852908b650c2017c075116e01dc44d86d707fe020c01582db0bfa1bcc130811302de00ba029c00715760ae40294019803231d414a816f116e044c03a807711360ffc02d8433016e21441308d6f005f00fc1fd86d7048e00bc606405b80ee001c0e881370e1100be64a810b0f2a2b8a011c00701ce278200cc8b700ae31d4130824b026e01dc34a40118032008c008905704763f340988e0f18f617f403180db20b2016c00d8e1d00be021c0138381002a0ac47a0830323ca09dc017401580be0052031c05f057e005600a82e680b7008c00c801120ae08ec7e681311c3a383c63d85050ac2001c2f283c70bbe06a42a180bd20a2202c81a816f0b4e070c82c81df0ada49fc6d2904a80470fe400880070046090402d80050a4617ec2fc81bf00c6006c002823b1fa22b6452f809280c7006c82d942b061d016e01185230022001c1fe8631027607b401d8087116e091c3c689d70306477a011c3ff002204c471b8005000e12040118489041e016c1fc90a70b06092c00d81930dc612dc98180a9040a2e9421982cf07aa1e2c3ae884d1d4e08dc7a1405b836e09c400880230bf204c4107800509120ea42fd88b700b60ac49a282e10e421124449838280b7016c1824023802204c424083a90bf617e40028007072a017c42e802308920fe400d819300b60f441e9843325ea2cec0eb8b0a80b700440988bbd0902001c2f2878b0f2a1d2402d81e901ee2f2c253806300ca23146bf40658eba0edc0318d291a0235cc303884d0b4e07bc39d40638416182c725405ba0b650ac111401180c60064008852b00c90046031805b0032001c45b80cb20ae383c7c580870b7a158470e82a50022000402183490a85004604388b700760044127802b02de11ba065c52b00c7016c0038063019600142fc85fb0b0606740788a9f0dc602a421983f92512006a065c0630032017c70740638032148c0318065a0ae08ec7e64063848a001c202405b80ca032c00280630b06067407d848918ee02f40038a9f0dc64c0c8d3825b00b6083c25b80c081f7019406580bd078e017c3fe40cb8032383c02f835880cb148c1968261048a018e2958358805f021c00388b7017a47941e3803b0c6204ec22889d722710066031858f0032175c282802f0ab6001c11b823b00ca006c05e81a9023e07ac12280fb041e032c2ef856d02221f2c93f83a502de3694778411f8032019400d802f047608fc2ad85e5023e39941fd8bd51a99047e032801b000e00642eb80130102010c18f88b707ae047c11e86e2823f163c00c80650036010c0039361035200bc11b80630bae14140e082470b76032c534863880cb00bc11d858f0032175c28285e502f609140328e6528ee047c2e289dc80cb163c00c817b010e091c1228065005e175c28281950dc6063c22385c5189e27720c7c58f116e08f4050803b23ca26ea0bdc06502de00bc11b80630032096c2f28523041e06541d28447226e047c3ca8e410e92092c3d586e318ee0b8c18e829502150196017823b046e163c00c85d70a0a096c00385e5015210cc89b811f0f2a1d2407d838b052a311c7498cd300ca06ec59c8869079a31dc07f8d1681f7148c1228e6480cb163c00c85d70a0a096ca468007042e0194122824f23c901962918bab18ed018e2c780190bae141412d948d000e0104089916515d61b0c291401982f6018c032802f0b1e001c2918237031e02a40ae843300323bcc07d81c5041e0b0c93740fb81f605340ee41c58a46006c5768c77054a4a2200cc007005e01940bd818f015210cc0ae9303046e006c45b85e509d6114400c8d170426272472093511dbd063e291801b031e065410783a5088e12cc46f87950e921eac71b8c7682f7018c032802f0ab6001c1e381a924c215b405e8523046e0e943d68ee91b7a04440b7817b0f96369493f8ef082f700bc21f85a70ada163c2ad88b70bca19fc282886b0b8e10ec217817a8223163c2919261074a00bc00381a9046e3ba421f85a70f5a36f4a468043020215b42ad85e502ba044433f85050b8e10ec58d817b901e17fc1df8ef0822349841e583a4820322dc273918b2605018e032802f000e018c0d482370a46) (ReplayFast.packedGroup 6 0xa6a0fac2470e1507c6224824b053201820f7ca7d15ae253456541ed9366165a035c1cf00d507a602d843c83bf1c94369405588ae004471b85d700b6202431883a90b56060408986b704960e040638095027e2c940bd83c10e0e17ec1f4400f801e0152039c00f00e5077645b88e4810b003c04241af801e06ba011c00f004506ce45b81b28203003c08041db801e2542087c00f021d075e45b8b5a825f22dc09741c5801e315a0e1c00f0a8506fe00782de836f22dc1ec41b5801e0c7a0d5c00f0b7906a645b89d68193003c06441a3916e1a520cfc8b70441066e45b83488333003c21a418f801e0f320c5c00f27b9060e007826e82f7003c19d416d916e10720b4c00f1259059e007833c82bb003c0ae4163916e2c320aac00f11ad04fe0078ae48277003c981412d801e3152093c00f10ed047e0078392823b22dc5ed4119801e2dca088c8b716ad043645b8b2a81f7003c45240f7801e24a2078c00f15d503a600788c881cf003c1e440e5916e1182071c8b711350376007936081b7003c91840cf916e0f12053c00f014d028e00780a2819b003c48f40cb801e246a05cc00f126102a6007892a8107003c48e4075801e2482035c00f1231018e007893280a3181c3a5884c809b000c10c801e80730abc7ba402b96d2001497d82091a89009e0b68b14802f2b44279400d80b603a2003c2d100a2005a001cd4d15ee001c2c780271a8e00e46aa8443009a34cc0028d57001a354425882530d0a1e4411b88031a1e0b04692825501260abc41d862d0a62180430184e10bda179c001400d800e009c6a38d4d1aaa110c0268d33000a355c2b38039076e01ac2268d4b1326021c031802b103a33e43c58795212a1cb43a4813101260abc48180711a4a043400680e529860ef46a740718eba038c426860703de1252035c007004e351c6a68d55088600146ab8a8900c712dc031404d800e01ac20b8027175a351a013c3f9000f35341f08075009a02dc0138007003e35542f5855b00864b2c2a1805b0352106c219844f02de352c0498d510b4e01c4a2d8245019901c60e18d570ada49fc6a78da5052a0a743208d24809b009c003801f1a9a0f8403a8d550bd6010c04392cb0a8606a420d802b0866113c6a580931522516c67c8d510b4e00d40e180cf1aae013455c854707e20a548e8404d809a17dc21a405584ce11749354027803e35346aa85eb117e27641f080751a6635540438103004e35441c0835b00e1001e6a68007003e35542f5808300560152041c007117e276203acd551a8e00e41f0801f1a9a17ac2cd8443223a33e43ca878f048a1d2440993390b4a068c33f802b117e34cca1d8705052a18ec6ab402b8056264a039c245023a09a418a83af076209442c3815480e3024c1528035082e50ec3a086fd02d2351c6a6801f23820fb46a4406b800a355a02dc05b000e01ac054844f260601cc03a8071234e07b4000407180ea01cc2d0859f00b6001c03588b71bc61bbc054850b089a4c0c2eb800517c60fcc038852b00be16dc1104071800e0cc42eb81a50c8a057435f80a9089a096c2c7844f260622dc56f831f01062bcc2db83f708e20a5404283c11abe01c4739408593962afc53783371251020e1c08b110d6d01d61ff807380b6001c03588b71bc602a422793030dde215c8d483e3168200ec57586d680b701ac288805b00e60174377806b032a09848d4800515d101ce03585111812098404a85d70002092c38589ef0a0901ae03591a100ea1aaa035c073000e02a4003807301061bbc115819f031206041bf8b3b0bae020430988ed0252092c17c806b22dd020e039800701060064054408380e61bbc00380a9033e0a2c000824b0dc627bc8d4408180ba0c7203ac0050a0901ce37788b71bc643640398005235101ce45b8de321b200143778007116e378c354819f21b201ac0da80b70a0a174c43581f3260605749db8167025e2da44c389cb127e041465c803e80d71bbc00291a91c6d01a6375819b110a1e04417923d149101960948019065d01863f9845080b3188c3238b3480ab516c4ec40538226457a026d22d06ee032435540318796145c681402f81f214c40e1402581ba021200fcfe1006200bc01d83fb1f5e3f34007844303564b2c8558055012601940128fe3095a12cc7ea8fdb0c1e14340c581830b62007c971824700c100c60a6802f9fc20134a2d802f00623f340078265035211ac452404d8062003c84c81aa805f00bc7e640319f9a3f84018802f9f5e110c017805880633f840348d530062013402982450cee39a2034c1ab1fc1014e00780b90a8500c67f085610bca354c018800f00d200bc0d58543009a021c0d481e901023f143a1844f0b4e204c7ed85c7130e1a141eb80531fc501a60d485da80cb024c03290bf0f2a1d242b18037055e00bc0f44065812642fc3ca872d096e003c7f082af03560b64127405980b24a22031c331012501660d5804d810e0a54026804102623d8c14b82a71e3a3f8c488816320ee04b436691650a96032431d918e809b0a540498ba3054a0abc0b18f631fc6184402692c50d9901361528f63055e3f8c0f18295009a47d48c7404d98f6021c03983af009a08bc13385050c7501360398fcd0262024c0438561047e0914734805924c2062c7d7815d2452110c50193071aa610ac026405980e6)))) (q (q (ReplayFast.packedGroup 6 0x1b8c050801480070004047805d063a0b3ca468139028a019402d85e5013a0e640498003003e01342ad847b13b6261c4938046813b0e2438e408f8002017402d870300b6000402e838b063a0b3c0a280650bca024c001801f0ab611ec02689db011e011e73680470665023e1c5814518a2295c4c3406580b618f2000c08f00ca023c08981d1065e458c0b18095000226cc1728596811f023c09d81c301ae0002047c05b028e04ec047809d035a02dc060832901a2049400094bd080104962d5818b024a10840de40d187da26cc00040c180b602741c3838b003a001415c948d035e4bc400040b7870e0e2c4a08005016e120a04ec08f0b5610cc09d805b0de6096c008848f0002070c13d812507f20fb417b408f8276051c02d85e5011e1bcc12d848f0002070c09283f907da2da40bb8391013a16240cb408f8276051c02d808f003a00049788005297a2a5c4a08cdd0256261a047c2610bae057409d85ab028e016c02181c304f604940da83f9291a04041f683d70796030413e849d09720bc41c8808f01a104be04280a282570c245004125889e16aa068d029046e3b8a055c2f3136501c605591fe80bf34ec022c0711a6a017c021804480bf034409a4045826a0ed40388d35025e011433f8c711a8a15b407481c3180a073431e84ef157101160388d351a8601142d38124808b04d41da815b00e234d46a18d4100be04ac02283ed1a6d017e02f8b6882b701c41fc8d34826b048c6a1412f80e234d42278094825701c469a8d430872049613d8d3880e301c46a141238476000a038c0710476000c068c1ab076901c61e3823b076a000c02f83b50476000c0438493007e34d42af83b7000233dc09180051a8a103c09290bf01a21e2c03886bb24ea348a092cd351a8a12dc258803f066234fa091ccf71a8234d42cd8d3a823728744f98a270746289208bc15d027604ba088c43728b501461508050800f08440034017802e238a06fc4af01bd043600882fc820700440f340f98daa046a073c37d0de243e2072c3570449037e2b28a6081870abc07c40bf8562037a047c04f2421022e10c8782810b044c0cd407583ce016c0fe800d010a022c03a80bf02260b2c24f831705f6023c08189ff13b6274c47e89dc811f044c1658b6b011e2e7a05fc08b02260214165849f001a0bec27584410972086404089da80eb044c165826d062e0bec05480b900c601d49f490af2429022e08980850596079c006948d13962afc537849f04da04e418b800d05f60744130808b03d626cc122824b080248d407a870b0d6e09ec33a8b9f02a205a40e78c530f021df43b3877105aa291c51983612495022ea2d823906c20d1c1c0871d14b902160f3801d0272044c18b800d05f60d0c158837f06e638dc2eb8085017e00440bd8a6f157e221403487810fa6065437180a10116092c48694271a06121434288cc817f0bec18b81e706fe0dcc042800d003a0d0c40c80110dc202fc53e83a10f021d9c56b81ef149a2b2c091820d247d02fe05f812b03fa2abc5648a4b14c60e8432586690f021e1c1f287d311cd02fe311806903f902164ed89cb010602064ee8623058e07f2006c1e70bf617e42d0859f0226021418b800503a2003416586df06a22f9c0e4834501fa049408b8081101100361fc808506e617ec2fc801d022600140e880bf04f2003426e81850d6d0036008817b26be44e40c789ef001902fe002808506e60ac413080110bf617e42d0801d0b3e044c0e080c3011602fc073817b01424d7c07281d681cf065402a845109ba039642f870f0b2a0f7a042c1d103ce167c2d085f90bf6098404281b304f21c3c38385950d9e091c1ef8808810b044c0e8831d0252079c0428011003a0fe400284dd010204fc0f18a0b08e60332040c3f307f2044c0e8807d0a220202042c2610022168400e859f07f205ec03e935f0ed2021200ac31d291a35a413080150eda16ea035c0e700d606fa062c3f5245d01be91780fa80931edc0088456803b016c07285d5003a043406280b7291a300403788ef2122104415683ed0002236c6b381b103a20a3c8b18205009246d419f8341093e007c04984e507963d847ee8fad1fa624242aa84ad045a1342037c0c51802043409c82610fce031c35b8111052a0c5c4d9802d0f821c740b5832b051e0f2c681893900dd04460628c0104c2031c35b87e7029652342ea85fd021a039431e831d04d6044430d82dd2232007c0018a570432261a088c1d305cd0316062805d07e6122a086c11100ee175400e805d021a04d41e181a28223175400c810d937247fa072c113196502062d0805d0b3e38dc3f385f91c6e0394367810d037606741238bab014206ec2dd890d175e0b84040410d831a05d49d2851681cb38dc2fc85fb089204440728229070e0e0c0f880a1030a2ebc29340858b1e217c0d4407d8bf217ec0028ae90272052c119805d07f20fcc2d0859f029a163c03e80e50892191408685472332107c1ef834f070202143e18279053504362d08351021a1b7c18e407d8bf217ec574805d0e1e07d4228859902b60f2c03e41a9810a1914224407d80fa2e7a0adc45104ea028454881a902b6038c299826100fa21cc0fb837483eb064c2fc85fb15d210cc2d0859f0a2e05bc050826103ea34341f080330c2a1c2c40385bb0f2a0384085845b14aa) (ReplayFast.packedGroup 6 0x145c3338cc50371004e019861509662e7a004c009007604dc3c98433029a0fec1ff8013050a40440a1857315c61e54396803706b20fd4008922f001a05242cc807503ba028c2bd80e102de302431e8295020d004e008824b00ae01dc09b86d7034603c2004c02f029a008c27580131f1a08ec0044023805e040c0a6879308660fec9e48117007a008c22e9138802700bc08683fb003605343c984330286008c1698249002609dc077402f80d603140084023803631dc94482a5041d003e006837d0de2039c0078109056e0232007c00d01ce0df40ea806f0df64684007827b0142044c0308dcb02d9003e1be80e70de222c2005c049170500260388f5d032a3e22003c04d07f6001c1198480800f0fec0268009000e048c6c140078012008c00383ed07f6013400283c7017a002c22f8c5d001e50ec3a3871121be08ec7da400f813e415a005c00b1c3e415c81085850552022a005c00f01263ed43e88f5c8013008c1f683fb009a0254225805d001240dc7088d731efe1f4480b400980460134003856d039a025402180dd00ba23e41f683fb000a0f1c05e844b077600246c18d811ad634a42b085a7287615d43a487390bfe18248e886391afa21941bf815d09410026003856d039a013401183ed000a0f1c05e8095089e23e4004800b0e6600ba004c3c7017a00d4810901d203e382c7bb8561287615c49088adb0e7e13c40048186806b013c045802fa0ae38749f78f8a8047013412c400f8476415c6c190211f1a0a8c0454007809a0964017804d000e0254227804309121884122800e800f00bc026905b04763f4402e804d005e025422590390602113c82d823b1fa200d41e380bd00862e0ca1d873f0e8e421484a872b000e01ec03f802303163be404d8189001e091c42e804a800f00bc0268f8f1d1a416c04a844b2072169c227905508661054263904f07da127c1fc90230282001c82c402f846601341e380bd012a112c2278043005e0e948298e1b0c42003c123823b02de3f2c06f885d01d24124025c1010cf500be02683c7017a0254225844f008600bc1078e111c3e18840078245048e08ec6d4809310ba03a4080867b1c320e142bb83f9029d00be02683c7017a02542258433089e010c25a8521055e00bc02580bf02de2fc424f8f42817f01341fc9057004a360c1f6809f81164082025c4b5023e00d415789030e8e1cac01187eb0e7e425411b8685018616e42ff804b02de18840ae86651dd1012e39187d90a0d00be25a8035055e240c3a3872b00461d14401873f212a097404f904d1926169c11d8415046e1a14061802f071e104c7e484c91de20b042ff85cb03221884074800f048e3cf47c380bf0562012a04fce1104ba40c2026c0c107da0fec026800d116a049a026c00d012a0fe41eb83ed018204941fd83b100d6013418d8095089e023c1b3809d013e46840ff41258896113c22c8dcd245e11a4364818b04c22a440988aa081830fb4095809507ae0fe41fd8075025a00341d4837b0de20df409281f3011e020402d8627020a218c18081e5049a0302096c3ed07f60174093c12b07f2025403a844f025a026409384f500d504b6021812e825748bc0084127810213f404e406f889a1a74351806f21f216aa037c1e923ea43d2000c00100dd003e000800e80e7000403941258002076a087c001021d047e0008abc81f700044ec40f780020e5a06dc001038903460008198819700041d340978002025a060c0010ea902de0008166815300041b4409d800204b2048c0010859023e00084aa81030004093407d80021b7203ac001023d01ae00080fa80d30004344406580021aea02ec00108ad016e00080da80b300042d1405580022b1a023c00112dd00760008a2880330004569401780022b52008c00105f900360f380018002003400c8024801b053400040038dbe0fba000c0110006007400080050b1e0bec02d8047002e0034035823300fa0fcc0a5834300aa0194275844d00d2071c02e81ef05f601ac02c895b14f629b49fd86470c462bc48a08301106a12b439a87d523ee130202cc2fb00b2207c4b887810f0a1d9c39a924702f2292c0828317145501a64e989b113b601644ee40658b1e0154035800508a21374242809100d2274c4d8806513b901a600282fb0b1e015426e8485038e0bec2c7805500ba07bc035800500ca256c53d93e509fa188c18b82e51d31019617d8059103e25c43c092030fa628ac46883171495017653a80a9159218cc5654055957e272c53780f70fee0cda006c001001a000a00bc001002e000a023c3f90005005e00685aa802b077c12b401180ba0002001c011008e000400a805500060c5c02e805b002e01945f7851b0d6e01d437b8b8517e9019600880150002000c18b81ed1a05005e275821d002e058413a4011803a00540084047802a011c00e8011827e0042023c001002a015402640158002000c02e805b003a523400a804700ca01341588387035e04ec0ae93d7080214fc2a0858d229216740184065808e000402e805b1539011e00a948d0002000c02e805b02c601d415f809d009a098c0fe4015a91a0004001831700ba0bec02d89db139600540b180750c3e0afc04e838d010201a4065401580b62774000805d0006276c4e58317132e24fc0b289b08007000409c805d00b6023c001805524f6)) (q (ReplayFast.packedGroup 6 0x18540d68033003610cc1f088070f2a1dbc01c8295021605bc0ae8293059e0854188403980424c1c643815c806f0b1417a801c8037003400a87930b560754119802111de014c431803102fa03ca00ac001001a0044034823300420934125800300ba0eb41d5801501f2069407a868d05d2102c0c08599003616ac0c584508037136406e40158592089400e4003807a0ec41d7800280030054044800100ae47fc01d801103a2058c071824b02e9000600080110496093400a800d011208cc46d83e1017601741d583ad008a01040ae813b00360014a5e840f003a0b2420582eb03f6137c0d2401b802a0034225823310c6288a000c011049609340068021002a112c11988db0002006c0d683b1075e00dc18c8a2280070294001801c806f00142c180a5015a0b2c00e401b91b600540098011001a1134225823300ba00fc6068171096600e2009c52300ba31da000c233002a112c226843311b6004c10d8001041e0e9400d84b302b10006009821b00220034119800110c626ca009c0370022093400a844d001a112c044823311b6383c020815d0072004c25283ad0e0d010617d80a1010900e603a88630f8100de17d800d0466001401e80350276218ca5e403585f60de401a401591b60034008824d049600e401b83b1011216ac0aa8adf002a0104376403780720044125800d006e14042d58233004200d40ea82c511d205f201cc0110496003401b85ab0dc60de407b8ae7153d00de04485ab02aa09ec01b856f007200341d483b115be00442d686ed049a067c020c4d504bd00e60068089014e010401e85ab06f2002a01bc1550b0619f4032819d22060fcc2364035990e002e119801d02fe001c01881950466008400e822510aa13740c0800b1012060c54490bb0a8e3452005c03101320284010801d0466089401f8035019e1b8c005824b0021002e00e8233044a00840188195000e215426e803f006a028404c80cf0dc6010c14880e1086600e401b811f030205bc44b86cf09ca002c2a98c4507a9002e04c80a1112e193c00e82331812004402c80c70016034407640438a82151c29c82870aa2047201ac01d177e0132018cc090466010a010c233004200c40af8009009600d4003831b0d6e21bc00e80490022127c12580c7001601d41e0806a804300c40af804b006a00f401086c502420cfa027c29b04760aac1af801d25120f040398202806300442d5804b00624b7c4089133044e127c2ce4031801216ac027804b006a10cc09d80070062148c06b91e52912145c0754031800e002402784010022012c01a85ab00a2031c235844d03b2218c33d89b30f8200c44e584dd10de0482028c081013a01ac1b591890221013e008804b006a00141f9922f009e020404e836b0126014400e810500e9014618d803c809f012c01e87b706360072025c04b06da0dc431e404b86da007402e836f06e20394025817f009b0abc231404b82fe00fa024c6b3048e0ce2021c63d007b296c166801c806b0dc433986f10d4e00f401a88b4807b0324916403586e219cc89180110de21a9c002806f24c204ec140846b07c500b623b86e509fe0dac1468821108e44ba011c64727510076006801d0086279a00ec03d006a28b401682fb003a008c06685cd01622104880920f102e27dc4a487591542057c41f86c5043d010e515803d003a00d451685c1005a0bec01180cd130e10342f8881703b204a43b883b30d8e21448da824b048a09b40ba8151008627dc38e92df129222cc513404386aa492a01ec02d007a261c20681130012218a01ec3ab003a00d451685c10dca00b401180cd1292072c45991c7079e289c4f38a17266e031c4c381750252103201ac035073a1e841d58343130e033401682fb181225240e5801d004628ac2068307007a035406980af00ce04f4476403d8b261ba40a9871b0e2e1c6438f882f0ee21cbc410910f02e6178c2f882ed0d7a0c840288658806b00b417d88b4805b00740118987005a00d400683a90a4601a4043942b23ca1704002854f145900b601a800d130e019c00e8023019a0c640088a2b0b2600b450b802910421c7c069402d818e1e340db802c806b00f40048035007e00744c3886313e628ac5128a1d0dd2164c5788835105a1f543b288d1248e12bc0f5802a807b007401180cd1402228c4c38157145500d6066801d006a28044518a2b0046055c4c34035803a28ac374802303b2289432389870b2604cc3308833102a00a487b8a1713ce031c2c8402f8012017a011ca2b019a008c05b808f22660042011ca27011e11d45128023073a073c50e8487005e0984917846b07b6100c25f84cd0fae25243c3800f112228b2017c4870c8e1f6c3ee87e10fa61d6c3c384c1074612fc05481a707b60c2491784bd0486279a011ca01144a289c05b86e9143a121c011861f273228b4378802f0b5e25244fb84f1016a17242e685e70bd21c3c4f3810f20c1008e50e8a01144a191c51380b70dd2008c0178a2d03421704333402f86fa27ec28881090cda003c8e88450804728745008a250c8e289c374894909e2008c516802f006a20c405a87db0bd24de201aca25144e28742438a0113ee155c2d78235000a41842c98986805f289c5128a1d1292008c51686470dd217ac2f38659066a20d44fb87d5040e046a011c4f10c8e1ba433f81a10c7a) (q (ReplayFast.packedGroup 5 0x2005c1cb017100060028003002200041a18ad706f60dc400e80270172298c02d8aaf02a602cc55f87f501a900060028003001200840f1801d0636000424b835314c5001e4ed80058006001c00580fb02320012005c00700060004004800b003a003c08f831b0c4600aa007c36b0b820004a2583a923f1002e1b5830d0c4a002c2e0859300d9002e1b5811f00aa13f408280230e6205e2003c007002e03ec5c981e30039001e0058593000600440f1801d1726018c0e58013013a2ac4003800e80270c6c00080090bc2045400d400f813a00a4558400b8006000400489d313ba04643238b931396007408283650c4e002c84388350e6a05e40b984eb02a6155c4d2400b97260bec65c8863040e1472002c5c10022020c01688b3079e26ec4ea91331385000e0088003001224fc4b5897112ce0014183894f0466218a002c003008e164c3748af1106a20b441987d50eca2054005800512e622d41b88027010200a44b240058b82188c00a80051f45002e1d4831b063200744a793d9242a0e8c4a9826d102225b2003c0b31045000e007816f0002001c11980210022002415e80030026017401a8195001600fc02f80051cba03ec00f8c0d02e221f406c84b3156e00943c885c10fd2142200fc0870c7608c2009c003005e00740088021046607540078013048e092404382310c760292009c003003a002401082330002004c404801f0472001403e8312803f007400780cb069a18f45a14013802200241f0800103c2001c30a80030062007411982bd0042009c11f800f0866004c808823907a20d343c5929d003d004e17d801d00120004002801301b601ac04e836710f1000e00480210466001c0b7829506f2000c002806500fa0b2c01e819315720c5430a8033052603f4070880914e610cc027400386f20a5400380090002000c11c8615006e10cc944400386f200440108233001e091c124808704623014001403786f200440048021004e000411c813f0a4500be1d683b10061003e017800f002100be006801106fa30242918131048e09240108ab9000607a48fa400f801e11ac048800f0a22001c228402780025272012c02f047e00047b98e5f1f3e156494783d2803700045b44015800251346684001802a001c00d87ad001a00841d482ef000220242d585a90bb230241bc8035003a00fc6068171004e12cc04b4001802a006c00683a90042001c002800126be057409d80250bb2004423580ab0801006e00d80110496005400683af07620934292803701fe001c0028a2300360c640064037856a01e200dc00d0042128c00a800d046600dc3088009000a001c8088021073a) (ReplayFast.packedGroup 0 0x1a001400c8003000a002c0048007001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34841 : (runProg 6 (evenMask 217) (s34841,get4 s34841 0) p34841).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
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
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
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
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h48 h70 h76 h82 h84 h86 h88 h100 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2286 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s34841 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3791,(R Z7753 u104 104),(R u1 Z3 1)⟩,⟨(R Z965 u84 84),(R (R Z5538 u48 48) u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z6467 u104 104),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u49 Z2914 49),Z7131,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z218 u6 6),(R Z4204 u84 84),(R Z218 u6 6),(R Z218 u6 6)⟩,⟨Z1268,(R (R Z5792 u48 48) u112 112),Z1268,Z1268⟩,⟨(R (R Z2055 u36 36) u48 48),Z6615,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨Z3188,(R Z7368 u118 118),Z3188,Z3188⟩⟩,⟨⟨Z459,(R Z4692 u107 107),Z459,Z459⟩,⟨Z1398,Z5992,Z1398,Z1398⟩,⟨(R Z2369 u48 48),(R Z6772 u104 104),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3325,Z7483,Z3325,Z3325⟩⟩,⟨⟨(R u70 Z705 70),(R (R Z5228 u84 84) u106 106),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R Z1547 u86 86),Z6248,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2623 113),(R Z6866 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3616,Z7663,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3831,(R (R Z7780 u104 104) u118 118),(R u65 Z27 65)⟩,⟨(R u22 Z1025 22),(R Z5571 u106 106),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1906,(R Z6507 u104 104),Z1906,Z1906⟩,⟨Z2968,(R Z7157 u104 104),Z2968,Z2968⟩⟩,⟨⟨(R u70 Z291 70),Z4374,(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1298,(R Z5818 u106 106),Z1298,Z1298⟩,⟨(R Z2134 u106 106),(R (R Z6646 u104 104) u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3219,Z7411,Z3219,Z3219⟩⟩,⟨⟨Z512,(R (R Z4834 u48 48) u112 112),Z512,Z512⟩,⟨Z1470,(R Z6023 u118 118),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6792,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3399,Z7587,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5251 u84 84) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1628 u24 24),Z6302,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u100 Z2685 100),Z7057,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3651,Z7686,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3875,(R Z7813 u118 118),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1153 u24 24),(R (R Z5632 u106 106) u107 107),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1935,(R Z6543 u104 104),Z1935,Z1935⟩,⟨(R Z3016 u106 106),(R Z7300 u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z341 79),Z4480,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1330,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1330,Z1330⟩,⟨(R Z2212 u44 44),(R Z6695 u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3244 63),Z7435,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u76 Z605 76),(R Z5072 u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1499,Z6126,Z1499,Z1499⟩,⟨(R u113 Z2531 113),Z6826,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3489,(R Z7615 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z751 79),(R Z5284 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6336,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u22 Z2768 22),Z7079,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3694,(R Z7705 u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4046,(R Z7840 u118 118),(R u65 Z129 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5698 u48 48) u112 112),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2015,Z6572,Z2015,Z2015⟩,⟨(R Z3096 u44 44),Z7342,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z406,Z4604,Z406,Z406⟩,⟨Z1371,Z5939,Z1371,Z1371⟩,⟨Z2342,Z6737,Z2342,Z2342⟩,⟨Z3264,Z7455,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5161 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u22 Z1515 22),Z6148,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6844,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3560,Z7639,Z3560,Z3560⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5311 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1788 u36 36),Z6420,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2852 127),(R Z7111 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3741,(R Z7730 u118 118),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3795,Z7758,(R u1 Z8 1)⟩,⟨(R u18 Z972 18),(R Z5552 u106 106),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1886,Z6479,Z1886,Z1886⟩,⟨(R u49 Z2932 49),Z7136,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4226 u84 84) u106 106),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1280,(R (R (R Z5798 u48 48) u106 106) u112 112),Z1280,Z1280⟩,⟨Z2086,(R Z6623 u118 118),Z2086,Z2086⟩,⟨Z3196,(R Z7380 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4710 u48 48) u112 112),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1405,Z6000,Z1405,Z1405⟩,⟨(R Z2374 u48 48),Z6778,(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨Z3351,Z7487,Z3351,Z3351⟩⟩,⟨⟨(R u70 Z711 70),(R Z5232 u84 84),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R Z1551 u86 86),Z6260,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2634 113),Z6871,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3620,(R Z7669 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3848,(R Z7792 u118 118),(R u65 Z32 65)⟩,⟨Z1065,(R (R Z5581 u48 48) u112 112),Z1065,Z1065⟩,⟨Z1918,Z6519,Z1918,Z1918⟩,⟨Z2984,Z7162,Z2984,Z2984⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),Z4410,(R (R u70 Z297 70) u86 86),(R (R u70 Z297 70) u86 86)⟩,⟨(R u18 Z1305 18),(R (R Z5828 u48 48) u112 112),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2143,(R Z6652 u104 104),Z2143,Z2143⟩,⟨(R Z3227 u118 118),Z7420,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1480,Z6028,Z1480,Z1480⟩,⟨(R u49 Z2509 49),(R Z6811 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3417,Z7591,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z737 15),(R Z5259 u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u88 Z1643 88),Z6310,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2707 49),(R Z7061 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3666,(R Z7690 u104 104),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3879,(R Z7819 u104 104),(R u1 Z89 1)⟩,⟨(R u88 Z1159 88),(R (R (R Z5639 u48 48) u107 107) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z1948 u6 6),Z6548,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u63 Z3025 63),Z7306,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z349,(R (R Z4498 u48 48) u112 112),Z349,Z349⟩,⟨(R Z1338 u82 82),(R (R (R (R Z5858 u48 48) u107 107) u112 112) u124 124),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2303,Z6700,Z2303,Z2303⟩,⟨(R u127 Z3250 127),Z7441,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R (R Z5111 u48 48) u112 112),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1503,Z6131,Z1503,Z1503⟩,⟨(R u113 Z2535 113),Z6830,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3496,Z7620,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5293 u84 84) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1729,(R Z6343 u118 118),Z1729,Z1729⟩,⟨Z2806,Z7096,Z2806,Z2806⟩,⟨Z3701,(R Z7712 u104 104),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z147,Z4142,(R Z7851 u118 118),Z147⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5723 u124 124),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2025 u104 104),Z6580,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3128 63),Z7350,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4628 u107 107),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1381,Z5960,Z1381,Z1381⟩,⟨Z2347,(R Z6741 u104 104),Z2347,Z2347⟩,⟨(R u63 Z3269 63),(R Z7461 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z5177 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1519,Z6158,Z1519,Z1519⟩,⟨(R u113 Z2569 113),Z6848,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3578,Z7644,Z3578,Z3578⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R (R (R Z5490 u48 48) u106 106) u112 112),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R u100 Z1798 100),Z6434,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2865,(R Z7116 u118 118),Z2865,Z2865⟩,⟨Z3746,(R Z7739 u118 118),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3811,(R Z7766 u118 118),(R u65 Z19 65)⟩,⟨Z979,(R Z5559 u106 106),Z979,Z979⟩,⟨Z1893,(R Z6488 u118 118),Z1893,Z1893⟩,⟨(R u113 Z2947 113),(R Z7145 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4240 u48 48) u84 84) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1286,(R Z5802 u107 107),Z1286,Z1286⟩,⟨Z2104,Z6628,Z2104,Z2104⟩,⟨Z3200,(R Z7386 u118 118),Z3200,Z3200⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4718 u48 48) u112 112),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R Z1415 u12 12),Z6006,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2394,Z6783,Z2394,Z2394⟩,⟨Z3357,Z7574,Z3357,Z3357⟩⟩,⟨⟨(R u70 Z715 70),(R (R Z5240 u84 84) u106 106),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6280,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2656,(R Z6879 u118 118),Z2656,Z2656⟩,⟨Z3637,Z7674,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3861,(R Z7797 u104 104),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z1074 u86 86),Z5587,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1923,(R Z6527 u118 118),Z1923,Z1923⟩,⟨Z2990,(R Z7170 u118 118),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z308 15),Z4450,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1315,(R (R Z5834 u48 48) u112 112),Z1315,Z1315⟩,⟨Z2153,Z6664,Z2153,Z2153⟩,⟨(R u63 Z3233 63),Z7425,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u76 Z594 76),(R (R (R Z4899 u48 48) u112 112) u124 124),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1490,Z6111,Z1490,Z1490⟩,⟨(R u49 Z2518 49),Z6817,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3454,Z7601,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5264 u48 48) u84 84) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u88 Z1650 88),Z6319,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2743 113),Z7067,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3677,(R Z7695 u118 118),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,(R Z7827 u104 104),(R u1 Z104 1)⟩,⟨Z1167,(R (R Z5659 u48 48) u112 112),Z1167,Z1167⟩,⟨(R (R Z1971 u104 104) u118 118),Z6560,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R (R Z3068 u107 107) u124 124),Z7331,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z4510,(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1343,(R (R Z5865 u48 48) u112 112),Z1343,Z1343⟩,⟨Z2319,Z6708,Z2319,Z2319⟩,⟨(R u127 Z3254 127),(R Z7446 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z618,Z5127,Z618,Z618⟩,⟨Z1507,Z6136,Z1507,Z1507⟩,⟨(R u113 Z2540 113),Z6835,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3512,(R Z7628 u118 118),Z3512,Z3512⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5297 u84 84) u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1735 u36 36),Z6348,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u127 Z2834 127),Z7101,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3718,(R Z7717 u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z4174 u48 48) u112 112),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1239,(R (R Z5736 u106 106) u124 124),Z1239,Z1239⟩,⟨Z2033,(R Z6595 u118 118),Z2033,Z2033⟩,⟨(R u127 Z3153 127),(R Z7355 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4648,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,Z5980,Z1388,Z1388⟩,⟨Z2355,(R Z6746 u118 118),Z2355,Z2355⟩,⟨(R u127 Z3294 127),(R Z7468 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z690,(R (R (R Z5188 u48 48) u112 112) u124 124),Z690,Z690⟩,⟨Z1530,(R Z6163 u118 118),Z1530,Z1530⟩,⟨Z2594,Z6855,Z2594,Z2594⟩,⟨Z3589,Z7649,Z3589,Z3589⟩⟩,⟨⟨(R Z938 u17 17),(R Z5514 u106 106),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R u100 Z1848 100),(R Z6444 u118 118),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2882 u24 24),Z7120,(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3763,Z7744,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,Z7772,(R u65 Z23 65)⟩,⟨(R u18 Z986 18),(R (R Z5566 u106 106) u107 107),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1899,Z6496,Z1899,Z1899⟩,⟨(R u113 Z2956 113),(R Z7152 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u70 Z282 70),Z4316,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1291,(R (R (R Z5812 u48 48) u112 112) u124 124),Z1291,Z1291⟩,⟨Z2109,(R Z6639 u104 104),Z2109,Z2109⟩,⟨Z3210,Z7394,Z3210,Z3210⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4764 u48 48) u112 112),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u76 Z1426 76),Z6016,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2398 u112 112),Z6787,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3393,(R Z7581 u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z726 15),(R Z5244 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6288 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2671 u36 36),(R Z6883 u118 118),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3644,Z7682,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3866,(R Z7802 u104 104),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u22 Z1085 22),(R (R Z5604 u48 48) u112 112),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1927,Z6535,Z1927,Z1927⟩,⟨(R (R Z3012 u106 106) u124 124),Z7295,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4462 u124 124),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1321,(R Z5844 u106 106),Z1321,Z1321⟩,⟨Z2203,Z6672,Z2203,Z2203⟩,⟨(R u63 Z3238 63),Z7431,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z5062 u84 84),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1494,Z6120,Z1494,Z1494⟩,⟨(R u113 Z2527 113),Z6821,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3460,(R Z7610 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5279 u84 84) u107 107),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6327,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u22 Z2757 22),Z7072,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3689,Z7701,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3959 u48 48) u112 112),(R Z7831 u104 104),(R u65 Z118 65)⟩,⟨(R u88 Z1216 88),(R (R Z5683 u48 48) u112 112),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z1983,Z6566,Z1983,Z1983⟩,⟨(R Z3092 u44 44),(R Z7336 u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R (R Z4540 u48 48) u112 112),(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1366,Z5882,Z1366,Z1366⟩,⟨Z2331,Z6732,Z2331,Z2331⟩,⟨(R u127 Z3260 127),(R Z7451 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z5141 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u22 Z1511 22),(R Z6143 u104 104),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2544 49),Z6839,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3536,(R Z7632 u118 118),Z3536,Z3536⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R (R Z5307 u48 48) u84 84) u112 112),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1763 u106 106),Z6411,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u127 Z2846 127),Z7107,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3735,Z7722,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4188,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1262,(R (R Z5747 u48 48) u112 112),Z1262,Z1262⟩,⟨(R (R Z2051 u36 36) u48 48),(R Z6603 u104 104),(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨(R u127 Z3164 127),Z7361,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4672 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1393,Z5987,Z1393,Z1393⟩,⟨Z2365,Z6768,Z2365,Z2365⟩,⟨Z3318,(R Z7473 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R Z696 u6 6),(R Z5222 u84 84),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1538,Z6168,Z1538,Z1538⟩,⟨(R u49 Z2610 49),(R Z6861 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3595,Z7656,Z3595,Z3595⟩⟩,⟨⟨Z961,Z5529,Z961,Z961⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6454,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u88 Z2892 88),(R Z7126 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3771,(R Z7748 u104 104),Z3771,Z3771⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3792,Z7755,(R u1 Z4 1)⟩,⟨(R Z966 u84 84),Z5539,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1871,(R Z6468 u104 104),Z1871,Z1871⟩,⟨(R u49 Z2917 49),Z7133,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4206 u84 84),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1273,Z5793,Z1273,Z1273⟩,⟨(R (R Z2056 u36 36) u48 48),Z6616,(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨Z3191,(R Z7370 u104 104),Z3191,Z3191⟩⟩,⟨⟨Z469,(R (R Z4694 u48 48) u112 112),Z469,Z469⟩,⟨Z1399,Z5995,Z1399,Z1399⟩,⟨(R Z2370 u48 48),Z6775,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3326,(R Z7484 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u70 Z706 70),(R (R Z5229 u84 84) u107 107),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R Z1548 u86 86),Z6252,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2624 113),(R (R Z6867 u104 104) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3617,Z7664,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3832,(R Z7781 u104 104),(R u65 Z28 65)⟩,⟨(R u22 Z1027 22),(R Z5572 u107 107),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1907,(R Z6508 u104 104),Z1907,Z1907⟩,⟨Z2977,Z7159,Z2977,Z2977⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R Z4396 u106 106),(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,⟨(R u18 Z1299 18),(R (R (R Z5819 u48 48) u106 106) u112 112),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R Z2135 u107 107),(R (R Z6647 u104 104) u118 118),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3222,Z7412,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4855 u48 48) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1471,(R Z6024 u118 118),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6806,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3405,Z7588,Z3405,Z3405⟩⟩,⟨⟨(R u15 Z732 15),(R Z5253 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1629,Z6304,Z1629,Z1629⟩,⟨(R (R Z2695 u84 84) u124 124),Z7058,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3661,(R Z7687 u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3876,Z7814,(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1154 u24 24),(R (R (R Z5634 u48 48) u106 106) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1936,(R Z6544 u104 104),Z1936,Z1936⟩,⟨(R (R Z3017 u106 106) u124 124),Z7303,(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z343 79),Z4482,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1333,(R Z5851 u106 106),Z1333,Z1333⟩,⟨(R Z2214 u44 44),(R Z6696 u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3247 63),Z7436,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z5103,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1500,Z6127,Z1500,Z1500⟩,⟨(R u113 Z2532 113),(R Z6827 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3491,(R (R Z7616 u104 104) u118 118),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5288 u48 48) u84 84) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6339,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u22 Z2769 22),(R Z7080 u118 118),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3696,Z7708,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4122 u84 84),Z7841,(R u65 Z130 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R (R Z5703 u48 48) u112 112) u124 124),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2016,(R Z6575 u104 104),Z2016,Z2016⟩,⟨(R Z3097 u44 44),Z7344,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4606 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1375,Z5942,Z1375,Z1375⟩,⟨Z2343,Z6738,Z2343,Z2343⟩,⟨(R u63 Z3265 63),Z7457,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z656 79),Z5167,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1516,Z6154,Z1516,Z1516⟩,⟨(R u49 Z2549 49),Z6845,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3561,Z7640,Z3561,Z3561⟩⟩,⟨⟨(R u22 (R u18 Z875 18) 22),(R (R Z5312 u84 84) u124 124),(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨(R Z1789 u36 36),(R Z6423 u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2855,Z7112,Z2855,Z2855⟩,⟨Z3742,Z7731,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3799,Z7763,(R u1 Z9 1)⟩,⟨(R u18 Z973 18),(R (R Z5555 u48 48) u112 112),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1887,Z6480,Z1887,Z1887⟩,⟨(R u113 Z2940 113),(R Z7138 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4232 u84 84) u107 107),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1282,(R Z5799 u106 106),Z1282,Z1282⟩,⟨Z2089,(R Z6624 u118 118),Z2089,Z2089⟩,⟨Z3197,(R (R Z7381 u104 104) u118 118),Z3197,Z3197⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4712 u48 48) u112 112),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1407,(R Z6002 u104 104),Z1407,Z1407⟩,⟨Z2382,Z6780,Z2382,Z2382⟩,⟨Z3352,Z7567,Z3352,Z3352⟩⟩,⟨⟨(R u70 Z712 70),(R Z5234 u84 84),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R Z1552 u86 86),Z6264,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u113 Z2635 113),(R Z6872 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3632,(R Z7670 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,Z7793,(R u65 Z34 65)⟩,⟨(R Z1070 u86 86),(R (R (R Z5582 u48 48) u112 112) u124 124),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1919,Z6520,Z1919,Z1919⟩,⟨Z2987,Z7167,Z2987,Z2987⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),Z4420,(R (R u70 Z298 70) u86 86),(R (R u70 Z298 70) u86 86)⟩,⟨(R u18 Z1306 18),Z5829,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2144,Z6659,Z2144,Z2144⟩,⟨(R Z3228 u118 118),Z7422,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4890 u48 48) u107 107) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1481,Z6107,Z1481,Z1481⟩,⟨(R u49 Z2511 49),Z6812,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3418,Z7593,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5261 u84 84) u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u88 Z1646 88),Z6311,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2719 49),Z7062,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3668,Z7691,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3880,(R Z7820 u104 104),(R u1 Z90 1)⟩,⟨(R u88 Z1161 88),(R (R (R Z5648 u48 48) u112 112) u124 124),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u70 Z1957 70),Z6555,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u63 Z3037 63),(R Z7325 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z353,(R (R Z4500 u48 48) u112 112),Z353,Z353⟩,⟨(R Z1339 u82 82),(R (R (R Z5859 u48 48) u107 107) u112 112),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2304,(R Z6703 u118 118),Z2304,Z2304⟩,⟨(R u127 Z3251 127),(R Z7442 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z5112,(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1504,Z6132,Z1504,Z1504⟩,⟨(R u113 Z2536 113),Z6831,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3498,(R Z7621 u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R (R Z5294 u48 48) u84 84) u106 106) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1730,(R Z6344 u118 118),Z1730,Z1730⟩,⟨(R u63 Z2814 63),Z7097,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3703,(R Z7714 u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4146,(R Z7852 u118 118),(R Z162 u12 12)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5724,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R Z2027 u104 104),Z6588,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3140 63),(R Z7351 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z429,Z4632,Z429,Z429⟩,⟨Z1382,Z5968,Z1382,Z1382⟩,⟨Z2348,Z6742,Z2348,Z2348⟩,⟨(R u63 Z3271 63),Z7465,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5179 u48 48) u107 107) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u22 Z1520 22),Z6159,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2570 113),(R Z6849 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3579,(R Z7645 u104 104),Z3579,Z3579⟩⟩,⟨⟨Z917,(R (R (R Z5495 u48 48) u107 107) u112 112),Z917,Z917⟩,⟨(R Z1817 u107 107),Z6436,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2871,Z7117,Z2871,Z2871⟩,⟨Z3747,Z7740,Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,Z7767,(R u65 Z20 65)⟩,⟨Z980,(R Z5560 u107 107),Z980,Z980⟩,⟨Z1894,Z6492,Z1894,Z1894⟩,⟨(R u113 Z2952 113),Z7146,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4242 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1287,(R (R (R Z5803 u48 48) u107 107) u112 112),Z1287,Z1287⟩,⟨Z2105,(R Z6629 u104 104),Z2105,Z2105⟩,⟨Z3201,Z7387,Z3201,Z3201⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4720 u48 48) u112 112),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1420 u12 12),Z6007,(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6784,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3359,Z7575,Z3359,Z3359⟩⟩,⟨⟨Z716,(R (R Z5241 u84 84) u107 107),Z716,Z716⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6284,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2665,Z6880,Z2665,Z2665⟩,⟨Z3639,Z7675,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,(R Z7799 u104 104),(R u1 Z39 1)⟩,⟨Z1075,(R Z5591 u106 106),Z1075,Z1075⟩,⟨Z1924,(R Z6528 u118 118),Z1924,Z1924⟩,⟨Z2991,Z7171,Z2991,Z2991⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4454 u48 48) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1317,(R (R Z5838 u106 106) u107 107),Z1317,Z1317⟩,⟨Z2154,(R Z6667 u118 118),Z2154,Z2154⟩,⟨(R u63 Z3234 63),(R Z7427 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z4900 u48 48) u112 112),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1491,Z6112,Z1491,Z1491⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6818,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3455,Z7602,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5266 u84 84) u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1655,Z6320,Z1655,Z1655⟩,⟨(R u113 Z2744 113),Z7069,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3679,Z7696,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3884,(R (R Z7828 u104 104) u118 118),(R u65 Z115 65)⟩,⟨Z1168,Z5660,Z1168,Z1168⟩,⟨Z1977,(R Z6562 u118 118),Z1977,Z1977⟩,⟨Z3075,Z7332,Z3075,Z3075⟩⟩,⟨⟨(R (R Z376 u6 6) u24 24),Z4512,(R (R Z376 u6 6) u24 24),(R (R Z376 u6 6) u24 24)⟩,⟨Z1356,(R (R (R Z5869 u48 48) u112 112) u124 124),Z1356,Z1356⟩,⟨Z2326,(R Z6710 u118 118),Z2326,Z2326⟩,⟨(R u127 Z3255 127),Z7447,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5134 u48 48) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u22 Z1508 22),Z6138,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2541,Z6836,Z2541,Z2541⟩,⟨Z3514,Z7629,Z3514,Z3514⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R (R Z5299 u48 48) u84 84) u107 107) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1736 u36 36),Z6404,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u127 Z2837 127),Z7104,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3719,Z7719,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R (R Z4176 u48 48) u112 112),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R Z1257 u17 17),(R Z5737 u106 106),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2034,(R Z6596 u118 118),Z2034,Z2034⟩,⟨(R u127 Z3154 127),Z7356,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4658 u48 48) u106 106) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1389,Z5982,Z1389,Z1389⟩,⟨Z2356,Z6747,Z2356,Z2356⟩,⟨(R u127 Z3299 127),(R Z7470 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z5189 u48 48) u112 112),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1532,(R Z6164 u118 118),Z1532,Z1532⟩,⟨(R u49 Z2596 49),(R Z6856 u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3591,(R Z7650 u118 118),Z3591,Z3591⟩⟩,⟨⟨(R Z940 u17 17),(R (R Z5517 u48 48) u112 112),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6446,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R Z2883 u24 24),(R Z7121 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3765,Z7745,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3828,(R Z7774 u118 118),(R u65 Z24 65)⟩,⟨Z990,(R Z5567 u106 106),Z990,Z990⟩,⟨Z1900,Z6500,Z1900,Z1900⟩,⟨(R u113 Z2958 113),(R Z7154 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u70 Z284 70),(R (R Z4354 u48 48) u112 112),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R u18 Z1293 18),(R (R Z5813 u48 48) u112 112),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R (R Z2130 u106 106) u107 107),(R Z6640 u104 104),(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨Z3213,(R Z7395 u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u76 Z497 76),(R Z4773 u84 84),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u76 Z1432 76),Z6019,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6789,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3394,Z7584,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5245 u84 84) u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6291,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2672 u36 36),Z7053,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3645,(R Z7683 u118 118),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3868,Z7804,(R u70 (R u65 Z62 65) 70)⟩,⟨(R u22 (R u18 Z1094 18) 22),(R Z5606 u124 124),(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨Z1929,Z6536,Z1929,Z1929⟩,⟨(R Z3013 u124 124),Z7296,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u79 Z334 79),Z4466,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1324,(R Z5846 u106 106),Z1324,Z1324⟩,⟨Z2204,Z6691,Z2204,Z2204⟩,⟨(R u63 Z3239 63),(R Z7432 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u76 Z602 76),(R Z5064 u84 84),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1495,Z6122,Z1495,Z1495⟩,⟨(R u113 Z2528 113),(R Z6822 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3463,Z7611,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5281 u48 48) u84 84) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6328,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u22 Z2762 22),Z7074,(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3690,Z7702,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4006,(R (R Z7832 u104 104) u118 118),(R u65 Z126 65)⟩,⟨(R u88 Z1217 88),(R (R (R Z5689 u48 48) u106 106) u112 112),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z1989,Z6567,Z1989,Z1989⟩,⟨Z3093,Z7339,Z3093,Z3093⟩⟩,⟨⟨(R u70 Z390 70),Z4542,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1367,Z5890,Z1367,Z1367⟩,⟨Z2339,Z6733,Z2339,Z2339⟩,⟨(R u127 Z3261 127),Z7452,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5144 u48 48) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1512,(R Z6144 u104 104),Z1512,Z1512⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6840,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3540,Z7633,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z792 79),(R (R (R (R Z5308 u48 48) u84 84) u112 112) u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1765,Z6412,Z1765,Z1765⟩,⟨(R u127 Z2847 127),Z7108,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3737,Z7727,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z194,(R Z4198 u84 84),Z194,Z194⟩,⟨Z1264,(R (R (R Z5748 u48 48) u112 112) u124 124),Z1264,Z1264⟩,⟨(R (R Z2052 u36 36) u48 48),(R Z6604 u104 104),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R u127 Z3165 127),(R Z7363 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4676 u107 107),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,Z5988,Z1394,Z1394⟩,⟨Z2366,Z6769,Z2366,Z2366⟩,⟨Z3319,Z7475,Z3319,Z3319⟩⟩,⟨⟨(R Z697 u6 6),(R Z5223 u84 84),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1539,Z6234,Z1539,Z1539⟩,⟨Z2619,Z6862,Z2619,Z2619⟩,⟨Z3613,Z7657,Z3613,Z3613⟩⟩,⟨⟨Z962,Z5531,Z962,Z962⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6456,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u88 Z2903 88),Z7127,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3773,(R Z7750 u104 104),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3793,Z7756,(R u1 Z5 1)⟩,⟨(R Z967 u84 84),Z5541,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1873,Z6470,Z1873,Z1873⟩,⟨(R u49 Z2920 49),Z7134,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4210 u84 84),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1274,(R (R Z5796 u106 106) u107 107),Z1274,Z1274⟩,⟨Z2083,Z6619,Z2083,Z2083⟩,⟨Z3194,(R Z7375 u118 118),Z3194,Z3194⟩⟩,⟨⟨Z478,(R (R Z4696 u48 48) u112 112),Z478,Z478⟩,⟨Z1401,Z5996,Z1401,Z1401⟩,⟨(R Z2372 u48 48),Z6776,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3327,Z7485,Z3327,Z3327⟩⟩,⟨⟨Z707,(R Z5230 u84 84),Z707,Z707⟩,⟨Z1549,Z6255,Z1549,Z1549⟩,⟨(R u113 Z2632 113),(R Z6868 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3618,(R Z7665 u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3842,Z7783,(R u65 Z29 65)⟩,⟨Z1063,(R (R (R Z5573 u48 48) u107 107) u112 112),Z1063,Z1063⟩,⟨Z1911,Z6511,Z1911,Z1911⟩,⟨Z2978,Z7160,Z2978,Z2978⟩⟩,⟨⟨(R u70 Z295 70),(R (R Z4406 u48 48) u112 112),(R u70 Z295 70),(R u70 Z295 70)⟩,⟨(R u18 Z1302 18),(R Z5822 u106 106),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2141,(R (R Z6648 u104 104) u118 118),Z2141,Z2141⟩,⟨(R Z3224 u118 118),Z7413,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4872 u48 48) u112 112),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1478,Z6026,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6807,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3408,Z7589,Z3408,Z3408⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5254 u48 48) u84 84) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1630 u24 24),Z6306,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2700,Z7059,Z2700,Z2700⟩,⟨Z3663,Z7688,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,(R Z7815 u118 118),(R u65 Z70 65)⟩,⟨(R u88 Z1156 88),(R (R Z5636 u106 106) u124 124),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1938,Z6546,Z1938,Z1938⟩,⟨Z3018,Z7304,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z344 79),Z4484,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1335 u82 82),(R (R (R Z5853 u48 48) u107 107) u112 112),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2295,Z6697,Z2295,Z2295⟩,⟨(R u127 Z3248 127),(R Z7437 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z5104,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1501,Z6128,Z1501,Z1501⟩,⟨(R u113 Z2533 113),Z6828,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3493,(R Z7617 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z753 79),(R Z5289 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6340,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u22 Z2773 22),Z7081,(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3697,Z7709,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z139,Z4134,(R Z7842 u118 118),Z139⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5704 u48 48) u112 112),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2019,(R Z6576 u104 104),Z2019,Z2019⟩,⟨Z3124,(R Z7346 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4608 u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1376,(R Z5947 u118 118),Z1376,Z1376⟩,⟨Z2344,Z6739,Z2344,Z2344⟩,⟨(R u63 Z3266 63),Z7458,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5168 u48 48) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u22 Z1517 22),Z6155,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6846 u118 118),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3572,(R Z7641 u118 118),Z3572,Z3572⟩⟩,⟨⟨(R u22 (R u18 Z876 18) 22),(R Z5424 u106 106),(R u22 (R u18 Z876 18) 22),(R u22 (R u18 Z876 18) 22)⟩,⟨Z1791,(R Z6424 u104 104),Z1791,Z1791⟩,⟨Z2859,Z7114,Z2859,Z2859⟩,⟨Z3743,(R Z7732 u118 118),Z3743,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3800,(R Z7764 u118 118),(R u1 Z12 1)⟩,⟨(R u18 Z974 18),Z5556,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1891,Z6484,Z1891,Z1891⟩,⟨(R u113 Z2943 113),Z7142,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4234 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1283,(R (R Z5800 u106 106) u124 124),Z1283,Z1283⟩,⟨Z2095,Z6626,Z2095,Z2095⟩,⟨Z3198,(R Z7382 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4714 u48 48) u112 112) u124 124),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1409,(R Z6003 u104 104),Z1409,Z1409⟩,⟨Z2383,Z6781,Z2383,Z2383⟩,⟨Z3353,(R Z7571 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z713,(R Z5236 u84 84),Z713,Z713⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6268 u104 104),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2636 113),Z6873,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3633,(R (R Z7671 u104 104) u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,Z3858,(R Z7794 u118 118),Z35⟩,⟨(R Z1071 u86 86),(R (R Z5583 u48 48) u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1920,Z6523,Z1920,Z1920⟩,⟨Z2988,(R Z7168 u118 118),Z2988,Z2988⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),Z4422,(R (R u70 Z299 70) u86 86),(R (R u70 Z299 70) u86 86)⟩,⟨Z1307,(R (R Z5832 u48 48) u112 112),Z1307,Z1307⟩,⟨Z2145,Z6660,Z2145,Z2145⟩,⟨(R Z3229 u118 118),Z7423,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4894 u48 48) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1482,Z6108,Z1482,Z1482⟩,⟨(R u49 Z2514 49),Z6814,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3420,(R Z7595 u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5262 u84 84) u107 107),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u88 Z1647 88),Z6312,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2738 113),Z7065,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3670,Z7693,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R (R Z7821 u104 104) u118 118),(R u1 Z91 1)⟩,⟨(R u88 Z1162 88),(R (R Z5649 u48 48) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u70 Z1959 70),Z6556,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u127 Z3057 127),Z7326,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z360,Z4502,Z360,Z360⟩,⟨(R Z1340 u82 82),(R (R Z5863 u48 48) u112 112),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2317,(R Z6704 u118 118),Z2317,Z2317⟩,⟨(R u127 Z3252 127),Z7444,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z5114,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u22 Z1505 22),Z6134,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2537 113),(R Z6832 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3505,Z7622,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5295 u84 84) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1733 u36 36),Z6346,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u63 Z2815 63),Z7098,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3704,(R Z7715 u104 104),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4158,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1235,(R (R Z5728 u48 48) u112 112),Z1235,Z1235⟩,⟨(R Z2028 u104 104),Z6591,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3151 127),Z7352,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4634 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1383,Z5970,Z1383,Z1383⟩,⟨Z2353,Z6744,Z2353,Z2353⟩,⟨(R u63 Z3273 63),(R Z7466 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z669,(R (R Z5183 u48 48) u112 112),Z669,Z669⟩,⟨Z1527,Z6160,Z1527,Z1527⟩,⟨(R u113 Z2575 113),Z6853,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3582,Z7646,Z3582,Z3582⟩⟩,⟨⟨Z922,Z5507,Z922,Z922⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6440,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2873,Z7118,Z2873,Z2873⟩,⟨Z3749,(R Z7741 u104 104),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R Z7768 u118 118),(R u65 Z21 65)⟩,⟨(R u18 Z984 18),Z5561,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1896,Z6494,Z1896,Z1896⟩,⟨(R u113 Z2953 113),(R Z7150 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u70 Z275 70),(R (R Z4246 u84 84) u124 124),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1288,(R (R Z5807 u48 48) u112 112),Z1288,Z1288⟩,⟨Z2107,(R Z6631 u104 104),Z2107,Z2107⟩,⟨Z3203,Z7392,Z3203,Z3203⟩⟩,⟨⟨(R u76 Z488 76),Z4726,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1421,Z6008,Z1421,Z1421⟩,⟨(R (R Z2396 u106 106) u112 112),Z6785,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3365,(R Z7576 u118 118),Z3365,Z3365⟩⟩,⟨⟨(R u70 Z717 70),(R Z5242 u84 84),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6286 u118 118),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2668 u36 36),(R Z6881 u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3641,(R Z7676 u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3863,(R Z7800 u104 104),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u22 (R u18 Z1081 18) 22),Z5599,(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨Z1925,Z6531,Z1925,Z1925⟩,⟨Z2998,(R Z7172 u118 118),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4456 u48 48) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1318,(R (R (R (R Z5839 u48 48) u106 106) u107 107) u112 112),Z1318,Z1318⟩,⟨Z2155,(R Z6668 u118 118),Z2155,Z2155⟩,⟨(R u63 Z3235 63),Z7428,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u76 Z599 76),(R Z5059 u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1492,Z6118,Z1492,Z1492⟩,⟨(R u113 Z2525 113),Z6819,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3456,Z7604,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z745 79),(R Z5267 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1659,(R Z6322 u104 104),Z1659,Z1659⟩,⟨(R u113 Z2745 113),Z7070,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3680,(R Z7698 u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R Z7829 u104 104),(R u65 Z116 65)⟩,⟨Z1171,Z5662,Z1171,Z1171⟩,⟨Z1978,(R Z6563 u118 118),Z1978,Z1978⟩,⟨Z3084,Z7333,Z3084,Z3084⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),Z4522,(R (R Z377 u6 6) u24 24),(R (R Z377 u6 6) u24 24)⟩,⟨Z1363,(R (R Z5870 u48 48) u112 112),Z1363,Z1363⟩,⟨Z2329,(R Z6711 u118 118),Z2329,Z2329⟩,⟨(R u127 Z3257 127),Z7449,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z622 15),Z5135,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u22 Z1509 22),Z6139,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2542 49),(R Z6837 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3528,(R Z7630 u118 118),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5303 u48 48) u84 84) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1737,Z6408,Z1737,Z1737⟩,⟨(R u127 Z2840 127),(R Z7105 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3722,Z7720,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4178,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R Z1259 u17 17),(R (R (R Z5739 u48 48) u107 107) u112 112),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2040,Z6599,Z2040,Z2040⟩,⟨(R u127 Z3162 127),Z7359,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4660 u48 48) u106 106) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,Z5984,Z1390,Z1390⟩,⟨Z2357,Z6764,Z2357,Z2357⟩,⟨(R (R Z3316 u112 112) u124 124),(R Z7471 u104 104),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨Z694,(R (R Z5215 u84 84) u106 106),Z694,Z694⟩,⟨Z1533,Z6166,Z1533,Z1533⟩,⟨(R u49 Z2597 49),Z6859,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3593,Z7651,Z3593,Z3593⟩⟩,⟨⟨(R Z941 u17 17),Z5521,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6448,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R Z2884 u24 24),Z7124,(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3767,(R Z7746 u118 118),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R Z7778 u104 104),(R u65 Z25 65)⟩,⟨(R Z995 u24 24),(R (R (R Z5568 u48 48) u106 106) u112 112),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1901,Z6503,Z1901,Z1901⟩,⟨Z2961,(R Z7155 u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u70 Z286 70),(R (R Z4356 u48 48) u112 112),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R u18 Z1296 18),(R Z5816 u124 124),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6643 u104 104),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3215,Z7396,Z3215,Z3215⟩⟩,⟨⟨(R u76 Z499 76),(R (R (R Z4780 u48 48) u84 84) u112 112),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R Z1442 u84 84) u124 124),Z6020,(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨Z2401,Z6790,Z2401,Z2401⟩,⟨Z3395,Z7585,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z728 15),(R Z5246 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1606,Z6292,Z1606,Z1606⟩,⟨(R Z2673 u36 36),Z7055,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3647,Z7684,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,Z7807,(R u65 Z63 65)⟩,⟨(R (R u22 (R Z1100 u6 6) 22) u24 24),(R Z5623 u124 124),(R (R u22 (R Z1100 u6 6) 22) u24 24),(R (R u22 (R Z1100 u6 6) 22) u24 24)⟩,⟨Z1930,Z6539,Z1930,Z1930⟩,⟨(R (R Z3014 u106 106) u124 124),Z7297,(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z335 79),Z4470,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1326,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1326,Z1326⟩,⟨Z2209,Z6692,Z2209,Z2209⟩,⟨(R u63 Z3241 63),Z7433,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z5066 u84 84) u106 106),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1496,Z6123,Z1496,Z1496⟩,⟨(R u113 Z2529 113),Z6823,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3465,(R Z7612 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z749 79),(R Z5282 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6334,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u22 Z2766 22),(R Z7075 u104 104),(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3691,(R Z7703 u118 118),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4034 u48 48) u112 112),Z7837,(R u65 Z127 65)⟩,⟨(R u88 Z1218 88),(R Z5692 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2001,Z6568,Z2001,Z2001⟩,⟨(R Z3094 u44 44),Z7340,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z4550,(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1369,Z5915,Z1369,Z1369⟩,⟨Z2340,Z6735,Z2340,Z2340⟩,⟨(R u127 Z3262 127),Z7453,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z646 79),Z5145,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1513,Z6146,Z1513,Z1513⟩,⟨(R u49 Z2546 49),(R Z6841 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3553,(R Z7636 u104 104),Z3553,Z3553⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5309 u48 48) u84 84) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1786 u36 36),Z6416,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2849 127),Z7109,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3738,(R Z7728 u118 118),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4200 u84 84),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1265,(R (R Z5749 u48 48) u112 112),Z1265,Z1265⟩,⟨(R Z2053 u36 36),Z6607,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u127 Z3166 127),Z7366,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4678 u48 48) u107 107) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1395,Z5990,Z1395,Z1395⟩,⟨Z2367,Z6770,Z2367,Z2367⟩,⟨Z3320,(R Z7477 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u70 Z702 70),(R Z5224 u84 84),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1542,Z6236,Z1542,Z1542⟩,⟨(R u113 Z2621 113),(R Z6863 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3614,(R Z7658 u118 118),Z3614,Z3614⟩⟩,⟨⟨Z963,Z5533,Z963,Z963⟩,⟨(R u100 Z1860 100),Z6460,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z2906 u104 104) u118 118),Z7129,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3774,(R Z7751 u104 104),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3794,(R Z7757 u118 118),(R u1 Z7 1)⟩,⟨Z969,Z5551,Z969,Z969⟩,⟨Z1875,Z6472,Z1875,Z1875⟩,⟨(R u49 Z2921 49),(R Z7135 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4218 u84 84),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1277,(R Z5797 u106 106),Z1277,Z1277⟩,⟨Z2084,Z6620,Z2084,Z2084⟩,⟨Z3195,(R Z7379 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R Z480 u12 12),Z4708,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1403,Z5999,Z1403,Z1403⟩,⟨Z2373,(R Z6777 u118 118),Z2373,Z2373⟩,⟨Z3328,(R Z7486 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u70 Z708 70),(R (R (R Z5231 u48 48) u84 84) u112 112),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R Z1550 u86 86),Z6256,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2633 113),Z6870,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3619,(R Z7667 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3847,Z7786,(R u65 Z30 65)⟩,⟨Z1064,(R (R Z5577 u48 48) u112 112),Z1064,Z1064⟩,⟨Z1912,Z6512,Z1912,Z1912⟩,⟨Z2981,(R Z7161 u118 118),Z2981,Z2981⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),(R (R Z4408 u48 48) u112 112),(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨(R u18 Z1303 18),(R (R (R Z5824 u48 48) u107 107) u112 112),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2142,(R Z6651 u104 104),Z2142,Z2142⟩,⟨(R Z3225 u118 118),(R Z7416 u104 104),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4879 u48 48) u112 112),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1479,Z6027,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6808,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3412,(R Z7590 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z735 15),(R Z5257 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1631 u24 24),Z6308,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2706 49),Z7060,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3665,Z7689,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z88,Z3878,(R Z7817 u118 118),Z88⟩,⟨(R u88 Z1158 88),(R Z5637 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1941,Z6547,Z1941,Z1941⟩,⟨(R u63 Z3024 63),(R Z7305 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4496,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1336 u82 82),(R (R (R Z5857 u48 48) u107 107) u112 112),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2300,Z6699,Z2300,Z2300⟩,⟨(R u127 Z3249 127),Z7440,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u76 Z608 76),(R Z5108 u106 106),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u22 Z1502 22),Z6130,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2534 113),Z6829,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3495,Z7619,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5290 u84 84) u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1712,(R Z6342 u118 118),Z1712,Z1712⟩,⟨Z2774,Z7095,Z2774,Z2774⟩,⟨Z3699,(R Z7710 u118 118),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z141,Z4138,(R Z7849 u118 118),Z141⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5721 u48 48) u112 112),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2024 u104 104),Z6579,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3127 63),Z7349,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4620,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1377,Z5958,Z1377,Z1377⟩,⟨Z2345,Z6740,Z2345,Z2345⟩,⟨(R u63 Z3268 63),(R Z7459 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5174 u48 48) u106 106) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u22 Z1518 22),Z6156,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6847,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3575,Z7642,Z3575,Z3575⟩⟩,⟨⟨(R u22 (R u18 Z877 18) 22),(R (R Z5427 u48 48) u112 112),(R u22 (R u18 Z877 18) 22),(R u22 (R u18 Z877 18) 22)⟩,⟨(R u100 Z1797 100),Z6428,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2862,Z7115,Z2862,Z2862⟩,⟨Z3745,(R Z7734 u104 104),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3810,Z7765,(R (R u1 Z18 1) u17 17)⟩,⟨Z978,Z5558,Z978,Z978⟩,⟨Z1892,(R Z6487 u118 118),Z1892,Z1892⟩,⟨(R u113 Z2946 113),Z7144,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4238 u48 48) u84 84) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1285,(R Z5801 u106 106),Z1285,Z1285⟩,⟨Z2096,Z6627,Z2096,Z2096⟩,⟨Z3199,Z7385,Z3199,Z3199⟩⟩,⟨⟨Z484,(R (R (R Z4716 u48 48) u112 112) u124 124),Z484,Z484⟩,⟨Z1412,(R Z6004 u104 104),Z1412,Z1412⟩,⟨Z2384,Z6782,Z2384,Z2384⟩,⟨Z3355,Z7572,Z3355,Z3355⟩⟩,⟨⟨(R u70 Z714 70),(R Z5238 u84 84),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6272,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2647,Z6878,Z2647,Z2647⟩,⟨Z3635,(R Z7672 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,(R Z7796 u118 118),(R u1 Z37 1)⟩,⟨(R Z1072 u86 86),Z5585,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1922,(R Z6526 u118 118),Z1922,Z1922⟩,⟨Z2989,Z7169,Z2989,Z2989⟩⟩,⟨⟨Z300,Z4426,Z300,Z300⟩,⟨(R u18 Z1308 18),(R (R (R Z5833 u48 48) u112 112) u124 124),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2146,Z6663,Z2146,Z2146⟩,⟨(R u63 Z3232 63),Z7424,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4898 u48 48) u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1483,Z6110,Z1483,Z1483⟩,⟨(R u49 Z2515 49),(R Z6816 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3452,Z7596,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z742 79),(R Z5263 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u88 Z1649 88),Z6316,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2739 113),(R Z7066 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3674,Z7694,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3882,(R Z7822 u104 104),(R u1 Z92 1)⟩,⟨(R u88 Z1165 88),Z5654,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u70 Z1968 70),Z6559,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u127 Z3062 127),(R Z7330 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z371,(R Z4506 u124 124),Z371,Z371⟩,⟨Z1341,(R (R (R Z5864 u48 48) u112 112) u124 124),Z1341,Z1341⟩,⟨Z2318,Z6707,Z2318,Z2318⟩,⟨(R u127 Z3253 127),Z7445,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z5123 u48 48) u112 112),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1506,Z6135,Z1506,Z1506⟩,⟨(R u113 Z2538 113),Z6833,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3506,Z7627,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5296 u84 84) u106 106) u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1734 u36 36),Z6347,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u63 Z2826 63),(R Z7100 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3706,(R (R Z7716 u104 104) u118 118),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4172,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1236,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1236,Z1236⟩,⟨Z2029,Z6592,Z2029,Z2029⟩,⟨(R u127 Z3152 127),Z7354,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4636 u48 48) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1387,Z5972,Z1387,Z1387⟩,⟨Z2354,Z6745,Z2354,Z2354⟩,⟨(R u127 Z3292 127),Z7467,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z671,(R (R Z5187 u48 48) u112 112),Z671,Z671⟩,⟨Z1529,(R Z6162 u118 118),Z1529,Z1529⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6854 u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3587,Z7648,Z3587,Z3587⟩⟩,⟨⟨Z926,Z5510,Z926,Z926⟩,⟨(R u100 Z1847 100),(R Z6442 u118 118),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2881 u24 24),Z7119,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3756,Z7742,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R Z7769 u104 104),(R u65 Z22 65)⟩,⟨(R u18 Z985 18),(R (R Z5562 u48 48) u112 112),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1897,Z6495,Z1897,Z1897⟩,⟨(R u113 Z2955 113),Z7151,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u70 Z277 70),(R Z4250 u84 84),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u18 Z1290 18),(R (R Z5811 u48 48) u112 112),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2108,(R Z6632 u104 104),Z2108,Z2108⟩,⟨Z3209,(R Z7393 u118 118),Z3209,Z3209⟩⟩,⟨⟨Z491,(R Z4732 u124 124),Z491,Z491⟩,⟨(R u76 Z1423 76),Z6015,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6786 u104 104),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3392,Z7577,Z3392,Z3392⟩⟩,⟨⟨Z720,(R (R (R Z5243 u48 48) u84 84) u112 112),Z720,Z720⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6287 u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2670 u36 36),Z6882,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3642,Z7677,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R (R Z7801 u104 104) u118 118),(R u1 Z44 1)⟩,⟨(R u22 (R u18 Z1083 18) 22),(R Z5601 u106 106),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨Z1926,Z6532,Z1926,Z1926⟩,⟨Z3009,Z7294,Z3009,Z3009⟩⟩,⟨⟨(R u79 Z328 79),Z4458,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1320,(R (R (R Z5843 u48 48) u106 106) u112 112),Z1320,Z1320⟩,⟨Z2156,Z6670,Z2156,Z2156⟩,⟨(R u63 Z3237 63),Z7430,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z5061 u84 84),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1493,Z6119,Z1493,Z1493⟩,⟨(R u113 Z2526 113),Z6820,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3458,(R Z7605 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5278 u84 84) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6324 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2750 u118 118),Z7071,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3682,Z7699,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,(R (R Z7830 u104 104) u118 118),(R u65 Z117 65)⟩,⟨Z1181,Z5679,Z1181,Z1181⟩,⟨Z1980,(R Z6564 u118 118),Z1980,Z1980⟩,⟨Z3086,Z7334,Z3086,Z3086⟩⟩,⟨⟨(R (R Z379 u6 6) u24 24),(R (R Z4538 u48 48) u112 112),(R (R Z379 u6 6) u24 24),(R (R Z379 u6 6) u24 24)⟩,⟨Z1364,(R (R (R Z5871 u48 48) u112 112) u124 124),Z1364,Z1364⟩,⟨Z2330,(R Z6712 u118 118),Z2330,Z2330⟩,⟨(R u127 Z3258 127),Z7450,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z632 15),Z5137,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1510,Z6140,Z1510,Z1510⟩,⟨(R u49 Z2543 49),Z6838,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3531,Z7631,Z3531,Z3531⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5304 u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u100 Z1750 100),Z6410,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u127 Z2841 127),Z7106,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3724,(R Z7721 u118 118),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4186,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R Z1260 u17 17),(R (R Z5743 u48 48) u112 112),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2046,Z6600,Z2046,Z2046⟩,⟨(R u127 Z3163 127),(R Z7360 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4668 u106 106) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,Z5985,Z1392,Z1392⟩,⟨Z2358,Z6767,Z2358,Z2358⟩,⟨Z3317,(R (R Z7472 u104 104) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R Z695 u6 6),(R (R (R Z5218 u48 48) u84 84) u112 112),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1536,Z6167,Z1536,Z1536⟩,⟨(R u49 Z2598 49),Z6860,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3594,(R Z7653 u104 104),Z3594,Z3594⟩⟩,⟨⟨Z960,(R (R Z5528 u48 48) u112 112),Z960,Z960⟩,⟨(R u100 Z1854 100),Z6452,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2885 u24 24),Z7125,(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3769,Z7747,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R Z7779 u104 104),(R u65 Z26 65)⟩,⟨Z1023,(R Z5569 u106 106),Z1023,Z1023⟩,⟨Z1905,Z6504,Z1905,Z1905⟩,⟨Z2965,(R (R Z7156 u104 104) u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u70 Z288 70),Z4372,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u18 Z1297 18),(R (R Z5817 u106 106) u107 107),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R (R Z2133 u106 106) u107 107),(R Z6644 u104 104),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨Z3216,(R Z7397 u118 118),Z3216,Z3216⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4822 u48 48) u112 112),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1447,(R Z6022 u118 118),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6791 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3397,(R Z7586 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z730 15),(R Z5247 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1627 u24 24),Z6298,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u100 Z2679 100),Z7056,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3649,(R Z7685 u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,Z7812,(R u65 Z65 65)⟩,⟨Z1129,(R Z5625 u106 106),Z1129,Z1129⟩,⟨Z1932,Z6540,Z1932,Z1932⟩,⟨(R (R Z3015 u106 106) u124 124),Z7298,(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z340 79),Z4478,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1327,(R (R (R (R Z5848 u48 48) u106 106) u112 112) u124 124),Z1327,Z1327⟩,⟨(R Z2210 u44 44),(R Z6694 u118 118),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3242 63),Z7434,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R (R Z5069 u48 48) u84 84) u112 112),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1497,Z6124,Z1497,Z1497⟩,⟨(R u113 Z2530 113),Z6825,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3488,(R Z7614 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5283 u84 84) u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6335,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2767,Z7078,Z2767,Z2767⟩,⟨Z3692,Z7704,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4036 u48 48) u112 112),Z7839,(R u65 Z128 65)⟩,⟨(R u88 Z1228 88),(R (R (R Z5694 u48 48) u107 107) u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2003,Z6571,Z2003,Z2003⟩,⟨(R Z3095 u44 44),(R Z7341 u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R Z4596 u106 106),(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1370,Z5918,Z1370,Z1370⟩,⟨Z2341,Z6736,Z2341,Z2341⟩,⟨(R u127 Z3263 127),(R Z7454 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z647 79),Z5147,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u22 Z1514 22),Z6147,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2547 49),Z6842,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3559,Z7637,Z3559,Z3559⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5310 u84 84) u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1787 u36 36),Z6419,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2850 127),Z7110,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3739,Z7729,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4202 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1267,(R Z5789 u106 106),Z1267,Z1267⟩,⟨(R Z2054 u48 48),Z6608,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z3177,Z7367,Z3177,Z3177⟩⟩,⟨⟨Z455,(R (R (R Z4680 u48 48) u107 107) u112 112),Z455,Z455⟩,⟨Z1396,Z5991,Z1396,Z1396⟩,⟨Z2368,Z6771,Z2368,Z2368⟩,⟨Z3324,Z7478,Z3324,Z3324⟩⟩,⟨⟨Z703,(R Z5226 u84 84),Z703,Z703⟩,⟨Z1545,Z6244,Z1545,Z1545⟩,⟨(R u113 Z2622 113),(R Z6865 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3615,(R Z7660 u104 104),Z3615,Z3615⟩⟩,⟨⟨(R Z964 u84 84),(R Z5535 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6464,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2912,(R Z7130 u104 104),Z2912,Z2912⟩,⟨Z3787,(R (R Z7752 u104 104) u118 118),Z3787,Z3787⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34841 ok34841)
