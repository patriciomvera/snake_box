import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s35927 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 7305793440084505690132) (lf 57349)) (node (lf 88521223348365) (lf 7379562399781945344016) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564855) (lf 1004396184519131144) (lf 1564855) (lf 1564855)) (node (lf 7315693605) (lf 1004411581708681284) (lf 7315693605) (lf 7315693605))) (node (node (lf 40133315338245) (lf 3162443) (lf 118760543928356) (lf 40133315338245)) (node (lf 3557072901) (lf 900805692213329948) (lf 3557072901) (lf 3557072901)) (node (lf 14564270277) (lf 1004423672578670604) (lf 14564270277) (lf 14564270277)) (node (lf 16980484331) (lf 1044957723861254236) (lf 16980484331) (lf 16980484331))) (node (node (lf 9346855575561) (lf 3441021) (lf 8707854088174666743850) (lf 9346855575561)) (node (lf 131403384938639) (lf 105558753935412) (lf 131403384938639) (lf 131403384938639)) (node (lf 1646737) (lf 122608834625572) (lf 1646737) (lf 1646737)) (node (lf 16712130803) (lf 8117450172732132589576) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268893319) (lf 12483584058) (lf 8707854098070271393852) (lf 10268893319)) (node (lf 66524279119897) (lf 9150512907644345892928) (lf 66524279119897) (lf 66524279119897)) (node (lf 121510733439179) (lf 1062954526829281322) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007711) (lf 8560136003903971360780) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1138823) (lf 3309863) (lf 1062968269248233492) (lf 1138823)) (node (lf 270363) (lf 6715317487938654404632) (lf 270363) (lf 270363)) (node (lf 680003) (lf 118756383383560) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 1062972120760156228) (lf 15638257863) (lf 15638257863))) (node (node (lf 13490135177) (lf 3424597) (lf 6936741474914936373286) (lf 13490135177)) (node (lf 100617059360903) (lf 7600959364060951412764) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175328513094792527882) (lf 801722103908155412) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040714415) (lf 8707493781512778776584) (lf 16040714415) (lf 16040714415))) (node (node (lf 1187977) (lf 900827137522073616) (lf 1062968271261499442) (lf 1187977)) (node (lf 92487031301390908245950482) (lf 981902372551442484) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102158438020456222074355730) (lf 129755190755364) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130793) (lf 666609714423037964) (lf 16712130793) (lf 16712130793))) (node (node (lf 10330428900450345598984) (lf 13826023502) (lf 8707809067571555745862) (lf 10330428900450345598984)) (node (lf 138001394393259) (lf 8043744296414825070664) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718556701) (lf 990896933328093234) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023615) (lf 8707908114877520871436) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 118758664650788) (lf 2483134469)) (node (lf 1826977) (lf 1134990677303001112) (lf 1826977) (lf 1826977)) (node (lf 47834057990151) (lf 122604942032908) (lf 47834057990151) (lf 47834057990151)) (node (lf 136904835915977) (lf 945866978798223434) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13624369291) (lf 3309923) (lf 990910676418134054) (lf 13624369291)) (node (lf 129205167022219) (lf 864786790262145070) (lf 129205167022219) (lf 129205167022219)) (node (lf 13624713357) (lf 1004413777510744084) (lf 13624713357) (lf 13624713357)) (node (lf 17248952557) (lf 1044909887320260616) (lf 17248952557) (lf 17248952557))) (node (node (lf 12013756563) (lf 10940022812) (lf 945864778902454328) (lf 12013756563)) (node (lf 29140480991253) (lf 9150449851752004452406) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104422856248672278) (lf 945860936248999974) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980598971) (lf 118756651335692) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107144219) (lf 1080983770423492698) (lf 6107144219) (lf 6107144219)) (node (lf 33539064504349) (lf 16107044948) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827031) (lf 122609640030264) (lf 1827031) (lf 1827031)) (node (lf 1157563659344281792) (lf 765693304271880212) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 4764803079) (lf 3506497) (lf 127550328602660) (lf 4764803079)) (node (lf 4362346513) (lf 109961363914776) (lf 4362346513) (lf 4362346513)) (node (lf 8486466157489704943750) (lf 882782499154460684) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 1044950569250971730) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140973575) (lf 3457393) (lf 7231970447087142141994) (lf 1140973575)) (node (lf 1433647) (lf 131953073193006) (lf 1433647) (lf 1433647)) (node (lf 12322920488879339913230) (lf 105014500835364) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315731) (lf 882780298319167496) (lf 16846315731) (lf 16846315731))) (node (node (lf 86321931657349) (lf 426019) (lf 1062977062656868408) (lf 86321931657349)) (node (lf 135801968418983) (lf 109963645616186) (lf 135801968418983) (lf 135801968418983)) (node (lf 136903762043081) (lf 860290894329774122) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980598973) (lf 801717703244398604) (lf 16980598973) (lf 16980598973))) (node (node (lf 51129505521685) (lf 85771570872336) (lf 51129505521685) (lf 51129505521685)) (node (lf 139101174472891) (lf 122608834625599) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876131) (lf 1004411581171810364) (lf 1876131) (lf 1876131)) (node (lf 3375377) (lf 846758097833099284) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 548869) (lf 3440927) (lf 8707745989688981749780) (lf 548869)) (node (lf 121506840682637) (lf 109960827043856) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806492703664705601592) (lf 74773166489608) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638241477) (lf 945863680263340100) (lf 15638241477) (lf 15638241477))) (node (node (lf 9740205143287027277828) (lf 3293515) (lf 1044946171204288548) (lf 9740205143287027277828)) (node (lf 30239724199943) (lf 819740899725983772) (lf 30239724199943) (lf 30239724199943)) (node (lf 119310502109321) (lf 1062954524816015372) (lf 119310502109321) (lf 119310502109321)) (node (lf 1957999) (lf 1062977062656868447) (lf 1957999) (lf 1957999))) (node (node (lf 1224996691971784716) (lf 3359103) (lf 118759201636402) (lf 1224996691971784716)) (node (lf 1974447) (lf 109956800512052) (lf 1974447) (lf 1974447)) (node (lf 50033618231379) (lf 115455096930340) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880279) (lf 8707754990291166740488) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642899) (lf 927847087293972544) (lf 8117459212916736180292) (lf 14429642899)) (node (lf 11511308765289750364184) (lf 9150548936441364922432) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 138003407855819) (lf 860290894866645042) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138689183988937637950) (lf 8560172032700990390284) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1204363) (lf 3359023) (lf 765703198936973348) (lf 1204363)) (node (lf 221207) (lf 9150287705672744402968) (lf 221207) (lf 221207)) (node (lf 1728707) (lf 1004423672310235144) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 1004418178912763974) (lf 16577781959) (lf 16577781959))) (node (node (lf 2885787659) (lf 3490135) (lf 8707628905994274553894) (lf 2885787659)) (node (lf 1908903) (lf 9150485866255372320796) (lf 1908903) (lf 1908903)) (node (lf 15772278987) (lf 122605479067668) (lf 15772278987) (lf 15772278987)) (node (lf 13577380161132323242088) (lf 7231790284410349322248) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1812111379) (lf 13087408144) (lf 909830483788398648) (lf 1812111379)) (node (lf 133603213631667) (lf 16643981364) (lf 133603213631667) (lf 133603213631667)) (node (lf 981902380672499858) (lf 860285396503117862) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17249018073) (lf 972858892767887372) (lf 17249018073) (lf 17249018073))) (node (node (lf 88520954912905) (lf 1335380) (lf 8560280150977884684358) (lf 88520954912905)) (node (lf 138001260044443) (lf 136352864600136) (lf 138001260044443) (lf 138001260044443)) (node (lf 12839492372788973043740) (lf 1044957721042681906) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8658067577) (lf 81367618846740) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630814725) (lf 3277113) (lf 97860293378084) (lf 4630814725)) (node (lf 1826971) (lf 100065759117336) (lf 1826971) (lf 1826971)) (node (lf 98531217821732469624815622) (lf 860280996711710732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835899593) (lf 990902975072010314) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1140957195) (lf 3309929) (lf 6936777505910978658346) (lf 1140957195)) (node (lf 1053944578863022218) (lf 819750795330633774) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1613965) (lf 118760074805268) (lf 1613965) (lf 1613965)) (node (lf 1974505) (lf 6567806576947399835656) (lf 1974505) (lf 1974505))) (node (node (lf 1220629) (lf 1134996726765027356) (lf 118760812396600) (lf 1220629)) (node (lf 33538661720085) (lf 113261912113206) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441748119) (lf 118758396649510) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846250171) (lf 6272640659568023879692) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361555) (lf 16644333688) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 131955757547606) (lf 68723570860061) (lf 68723570860061)) (node (lf 827427) (lf 120959097602104) (lf 827427) (lf 827427)) (node (lf 3219847) (lf 972870987932844052) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 909830483788398628) (lf 11208302727)) (node (lf 10805780625) (lf 10201235480) (lf 10805780625) (lf 10805780625)) (node (lf 57729259986953) (lf 1004411577950584844) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 1062972121699680338) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154239495) (lf 3252619) (lf 8117414162626811232298) (lf 3154239495)) (node (lf 11142328850567594852390) (lf 837769590141796404) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16040714439) (lf 122606955348004) (lf 16040714439) (lf 16040714439)) (node (lf 16980582629) (lf 990866690986672136) (lf 16980582629) (lf 16980582629))) (node (node (lf 83572884127876) (lf 138549404860468) (lf 8117450201319434911804) (lf 83572884127876)) (node (lf 1107989974220161190) (lf 12482936890) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136354006221000) (lf 891817740988891178) (lf 136354006221000) (lf 136354006221000)) (node (lf 17249050813) (lf 846753699786588172) (lf 17249050813) (lf 17249050813))) (node (node (lf 51131384569869) (lf 819734300642934800) (lf 51131384569869) (lf 51131384569869)) (node (lf 138551351550138) (lf 1004379691844468744) (lf 138551351550138) (lf 138551351550138)) (node (lf 1892515) (lf 1004418178241675324) (lf 1892515) (lf 1892515)) (node (lf 3490065) (lf 945837291111645204) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 155659) (lf 3178789) (lf 8707754996888236507156) (lf 155659)) (node (lf 121508719730837) (lf 117657408552976) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953559201) (lf 882780300131205128) (lf 12953559201) (lf 12953559201)) (node (lf 1892455) (lf 122610043617348) (lf 1892455) (lf 1892455))) (node (node (lf 110511187370119) (lf 3490127) (lf 1044950569250865188) (lf 110511187370119)) (node (lf 10847144907794593103878) (lf 7379535384781250838556) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15638012041) (lf 81370236092436) (lf 15638012041) (lf 15638012041)) (node (lf 7449731119) (lf 6272523563778688778248) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956873) (lf 3539327) (lf 972880885550907442) (lf 9731956873)) (node (lf 131954281660560) (lf 1080973869248479284) (lf 131954281660560) (lf 131954281660560)) (node (lf 50033483997203) (lf 14967046180) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577650871) (lf 1044953869933412360) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026202252887867526) (lf 1080969474624847936) (lf 8560235113882099269700) (lf 7896026202252887867526)) (node (lf 32439015923739) (lf 138551351017536) (lf 32439015923739) (lf 32439015923739)) (node (lf 8191345281055680184474) (lf 1004410480989077554) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105567) (lf 8707754992490189996044) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1597587) (lf 3506479) (lf 1062940778772611108) (lf 1597587)) (node (lf 778263) (lf 9150368770466037219352) (lf 778263) (lf 778263)) (node (lf 11953940559313576148996) (lf 1062954524547579912) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908841) (lf 990900776048754758) (lf 1908841) (lf 1908841))) (node (node (lf 5033517067) (lf 3490139) (lf 1062940778772758566) (lf 5033517067)) (node (lf 1400875) (lf 10469670940) (lf 1400875) (lf 1400875)) (node (lf 15772246155) (lf 1004406080929234964) (lf 15772246155) (lf 15772246155)) (node (lf 1657395039200706664) (lf 8559955857719852957704) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5570256915) (lf 13087473688) (lf 1044938474622779448) (lf 5570256915)) (node (lf 1089971177395601554) (lf 837769591886659638) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51132995625029) (lf 860290894061338662) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056315) (lf 765688905285795852) (lf 2056315) (lf 2056315))) (node (node (lf 720660063086346376) (lf 131954482479188) (lf 8707908148962381332554) (lf 720660063086346376)) (node (lf 9224227824150619963546) (lf 13825114190) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103053766813) (lf 122608163455032) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034753) (lf 945837291111481364) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10000375941) (lf 3473723) (lf 990889780730806308) (lf 10000375941)) (node (lf 1564815) (lf 102264782405656) (lf 1564815) (lf 1564815)) (node (lf 127008023060679) (lf 1004400582834143244) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712081641) (lf 1062960575552520266) (lf 16712081641) (lf 16712081641))) (node (node (lf 86321394720907) (lf 3244397) (lf 8560090984400371990570) (lf 86321394720907)) (node (lf 7315218469) (lf 7379562416274619760686) (lf 7315218469) (lf 7315218469)) (node (lf 15906611397) (lf 990873288258060308) (lf 15906611397) (lf 15906611397)) (node (lf 8255332435) (lf 7305676339897124077576) (lf 8255332435) (lf 8255332435))) (node (node (lf 29138736029701) (lf 11678277678) (lf 990907372917112888) (lf 29138736029701)) (node (lf 31339772796951) (lf 119858981978166) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116164807) (lf 1044940128051331110) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926889492573) (lf 6936741460621285212172) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12550627475) (lf 1135043456478969976) (lf 12550627475) (lf 12550627475)) (node (lf 4362575901) (lf 138553095848026) (lf 4362575901) (lf 4362575901)) (node (lf 843811) (lf 127558314950712) (lf 843811) (lf 843811)) (node (lf 3318163) (lf 801722101290909716) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 3342661) (lf 1062952873400696868) (lf 11208417415)) (node (lf 1335331) (lf 136349643374616) (lf 1335331) (lf 1335331)) (node (lf 119310502125765) (lf 945860934504169484) (lf 119310502125765) (lf 119310502125765)) (node (lf 15772246187) (lf 122610312216668) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956871) (lf 3473785) (lf 972885283060613162) (lf 9731956871)) (node (lf 11745452175) (lf 12214255668) (lf 11745452175) (lf 11745452175)) (node (lf 8781650092016033906830) (lf 14965735460) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16644980964) (lf 7305757404690416893960) (lf 16644980964) (lf 16644980964))) (node (node (lf 1677910035) (lf 981891933365026870) (lf 8560181066288524214332) (lf 1677910035)) (node (lf 35737953558581) (lf 131953878499386) (lf 35737953558581) (lf 35737953558581)) (node (lf 1117012018962432152) (lf 1004418177033715754) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16980353213) (lf 945832893065134092) (lf 16980353213) (lf 16980353213))) (node (node (lf 85837127663780156267462668) (lf 9664102416) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 138551351550108) (lf 105012487553032) (lf 138551351550108) (lf 138551351550108)) (node (lf 1990851) (lf 990895278490615868) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 1062930883168108564) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 8560235087493820203028) (lf 1138821)) (node (lf 8117414157133615939732) (lf 138548129792016) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1597507) (lf 1004411577682149384) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 1044942872669577284) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490004101) (lf 3227987) (lf 129756868476964) (lf 13490004101)) (node (lf 15503581351) (lf 864776895999770652) (lf 15503581351) (lf 15503581351)) (node (lf 58829979639883) (lf 860280997248581652) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943823) (lf 7305541231908302716936) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731940489) (lf 878301992559493136) (lf 972885283597484082) (lf 9731940489)) (node (lf 32439150206995) (lf 117653516222516) (lf 32439150206995) (lf 32439150206995)) (node (lf 102158438020456222141603906) (lf 127556167467044) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1693423836756623416) (lf 8707908112678497615880) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 31338296188949) (lf 13423370312) (lf 8560280149878373056580) (lf 31338296188949)) (node (lf 103916399648939) (lf 113263120072776) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810525) (lf 1004413779524010034) (lf 1810525) (lf 1810525)) (node (lf 2056415) (lf 1044953870201847820) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1409359877) (lf 3309875) (lf 882798990016725028) (lf 1409359877)) (node (lf 1319067) (lf 900803493190074392) (lf 1319067) (lf 1319067)) (node (lf 1026930679425286276) (lf 666609717040283660) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282196222757368004680) (lf 1044957722384859206) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 13624254603) (lf 3277149) (lf 972885282792177702) (lf 13624254603)) (node (lf 90068884532267569981440010) (lf 131951865233436) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1810635) (lf 891817739512496148) (lf 1810635) (lf 1810635)) (node (lf 16175194345) (lf 846751500763168776) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013707411) (lf 837759151358033948) (lf 118760409694264) (lf 12013707411)) (node (lf 31339638579237) (lf 7600923349557583544374) (lf 31339638579237) (lf 31339638579237)) (node (lf 1531274456545771540) (lf 1004410480183771174) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 8255135803) (lf 882782497342259212) (lf 8255135803) (lf 8255135803))) (node (node (lf 972865490711134344) (lf 14362894422) (lf 8707908153360427843666) (lf 972865490711134344)) (node (lf 4362575931) (lf 136353267253326) (lf 4362575931) (lf 4362575931)) (node (lf 778331) (lf 108858027065400) (lf 778331) (lf 778331)) (node (lf 17249050817) (lf 1062930883167944724) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1105927) (lf 3375425) (lf 107756703383588) (lf 1105927)) (node (lf 2214830097) (lf 8855301930079440338968) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489772093634) (lf 860290892316508172) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315742795) (lf 118761349439570) (lf 7315742795) (lf 7315742795))) (node (node (lf 10537246853) (lf 3285391) (lf 118758664765482) (lf 10537246853)) (node (lf 4093943821) (lf 9150485876150976970798) (lf 4093943821) (lf 4093943821)) (node (lf 1695823) (lf 1044957719029415956) (lf 1695823) (lf 1695823)) (node (lf 1990867) (lf 801715504221143048) (lf 1990867) (lf 1990867))) (node (node (lf 83418980732527781374738436) (lf 107214866432052) (lf 127557845188664) (lf 83418980732527781374738436)) (node (lf 65424633159703) (lf 9150666024534118629430) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191327264458147414166) (lf 1062940778773078054) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020088513050138345532) (lf 972870987395973132) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14698373275) (lf 83572547584016) (lf 14698373275) (lf 14698373275)) (node (lf 8389107765) (lf 9298276037806919712880) (lf 8389107765) (lf 8389107765)) (node (lf 1892581) (lf 882810542942093372) (lf 1892581) (lf 1892581)) (node (lf 3260681) (lf 972875385979420692) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1122313) (lf 3260743) (lf 118760409694244) (lf 1122313)) (node (lf 417827) (lf 7379481341585722294300) (lf 417827) (lf 417827)) (node (lf 13490512009) (lf 118756651819020) (lf 13490512009) (lf 13490512009)) (node (lf 8389533805) (lf 129756868477023) (lf 8389533805) (lf 8389533805))) (node (node (lf 13892706439) (lf 3219847) (lf 8560181056392919564330) (lf 13892706439)) (node (lf 16040452239) (lf 900822184887795764) (lf 16040452239) (lf 16040452239)) (node (lf 16174932169) (lf 107758515421220) (lf 16174932169) (lf 16174932169)) (node (lf 8121147479) (lf 8560136001704948105224) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838659603) (lf 1135007172595253302) (lf 990910677894529084) (lf 5838659603)) (node (lf 66524816023607) (lf 109964048269376) (lf 66524816023607) (lf 66524816023607)) (node (lf 67626206978131) (lf 1004423674591936554) (lf 67626206978131) (lf 67626206978131)) (node (lf 1056879) (lf 1062926485121597452) (lf 1056879) (lf 1056879))) (node (node (lf 121506572230805) (lf 8855256889685120040976) (lf 121506572230805) (lf 121506572230805)) (node (lf 516151) (lf 747672311309844488) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 1062952873400983612) (lf 7315726437) (lf 7315726437)) (node (lf 3244315) (lf 972880883537641492) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 90117) (lf 3522845) (lf 972885281584218132) (lf 90117)) (node (lf 103914654638229) (lf 105562780467216) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564847) (lf 860285394489851912) (lf 1564847) (lf 1564847)) (node (lf 6778560549) (lf 909834883244310596) (lf 6778560549) (lf 6778560549))) (node (node (lf 40133852274697) (lf 3195211) (lf 1044943972181000228) (lf 40133852274697)) (node (lf 6778429477) (lf 10469408796) (lf 6778429477) (lf 6778429477)) (node (lf 15638012101) (lf 1044940126306500620) (lf 15638012101) (lf 15638012101)) (node (lf 16980517101) (lf 1062970465587028060) (lf 16980517101) (lf 16980517101))) (node (node (lf 18143082815497) (lf 3473789) (lf 8707908131370195288106) (lf 18143082815497)) (node (lf 8781505959233624260750) (lf 12885426228) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174882961) (lf 111057050353700) (lf 16174882961) (lf 16174882961)) (node (lf 16712130791) (lf 8707745983091911983112) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282175639) (lf 13087752250) (lf 8707908141265799938108) (lf 12282175639)) (node (lf 66524816023577) (lf 12885590080) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003542139091) (lf 1062972119015325738) (lf 138003542139091) (lf 138003542139091)) (node (lf 974959) (lf 8707709956493916209164) (lf 974959) (lf 974959)))) (node (node (node (lf 1204359) (lf 3326247) (lf 8560280123490093989908) (lf 1204359)) (node (lf 270359) (lf 7084252369413516525592) (lf 270359) (lf 270359)) (node (lf 1614019) (lf 122610043125768) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 909835982755938374) (lf 15638257831) (lf 15638257831))) (node (node (lf 7379382255801213173892) (lf 3359063) (lf 7231889380094826070054) (lf 7379382255801213173892)) (node (lf 127005875364007) (lf 900805693018800156) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328519691862294538) (lf 1004400583371014164) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8855513644349823500462) (lf 666607514057605128) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1319057) (lf 89619862028304) (lf 8707908135768241799218) (lf 1319057)) (node (lf 92487031319405306755432466) (lf 14362001460) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 120410953375891) (lf 129749620613156) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130777) (lf 6936642381429482881036) (lf 16712130777) (lf 16712130777))) (node (node (lf 84122774184073) (lf 117658683621460) (lf 990910678565617734) (lf 84122774184073)) (node (lf 138001394393243) (lf 117661166649416) (lf 138001394393243) (lf 138001394393243)) (node (lf 1567320846287716436) (lf 990889780932476978) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 1958111) (lf 747678904554389524) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630618117) (lf 3473719) (lf 990885382684229668) (lf 4630618117)) (node (lf 1269911) (lf 7084369463003828371480) (lf 1269911) (lf 1269911)) (node (lf 98531217821735768226848834) (lf 860278797688422412) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16712016103) (lf 1004418179181199434) (lf 16712016103) (lf 16712016103))) (node (node (lf 13624500363) (lf 3342691) (lf 1044953871946678310) (lf 13624500363)) (node (lf 837765199679471754) (lf 900815587817979950) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 15906463885) (lf 945860935041040404) (lf 15906463885) (lf 15906463885)) (node (lf 17248952557) (lf 1062924286098178056) (lf 17248952557) (lf 17248952557))) (node (node (lf 14161240211) (lf 13087506460) (lf 118760543928376) (lf 14161240211)) (node (lf 33538930286629) (lf 9298023804341949300790) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104422856248573974) (lf 945847187588923430) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315739) (lf 990868890009763852) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107127827) (lf 1135026963804553306) (lf 6107127827) (lf 6107127827)) (node (lf 68723570860085) (lf 16643981396) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827023) (lf 14497079352) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 6936741465019331723284) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4765048839) (lf 3522881) (lf 129749620293668) (lf 4765048839)) (node (lf 10805813401) (lf 9150485864056349065240) (lf 10805813401) (lf 10805813401)) (node (lf 1646665) (lf 1004410478438940684) (lf 1646665) (lf 1646665)) (node (lf 16846266603) (lf 1044957723190165586) (lf 16846266603) (lf 16846266603))) (node (node (lf 3154255887) (lf 3482023) (lf 7305757423382114566186) (lf 3154255887)) (node (lf 25841409253391) (lf 136351119769646) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893198023) (lf 91265840758820) (lf 13893198023) (lf 13893198023)) (node (lf 16846315699) (lf 891787497708126216) (lf 16846315699) (lf 16846315699))) (node (node (lf 702645114753925252) (lf 1335348) (lf 7305793462074738245692) (lf 702645114753925252)) (node (lf 135801968418967) (lf 9150485882748046737466) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441666201) (lf 882810541734133802) (lf 119311441666201) (lf 119311441666201)) (node (lf 139105067180221) (lf 6936777489418304241676) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 33537050976269) (lf 9150287701274697891856) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021021) (lf 122610311200831) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925351) (lf 909830485197799484) (lf 1925351) (lf 1925351)) (node (lf 3408145) (lf 882786895388934164) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 90119) (lf 3473695) (lf 972886381095862292) (lf 90119)) (node (lf 121508719763613) (lf 9150485859658302554128) (lf 121508719763613) (lf 121508719763613)) (node (lf 96718788228421268288241696) (lf 122604673761288) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1941733) (lf 1004418178778546244) (lf 1941733) (lf 1941733))) (node (node (lf 84122371432583) (lf 3342667) (lf 1062960569982205988) (lf 84122371432583)) (node (lf 56628540203047) (lf 100066027552796) (lf 56628540203047) (lf 56628540203047)) (node (lf 128106595131529) (lf 1062926485121916940) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584211023) (lf 1062977070374420584) (lf 7584211023) (lf 7584211023))) (node (node (lf 1224996691971784712) (lf 3383707) (lf 990889780730855474) (lf 1224996691971784712)) (node (lf 1581201) (lf 963880277192015924) (lf 1581201) (lf 1581201)) (node (lf 63227757764691) (lf 122609640030244) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577880247) (lf 972888579313844232) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 981890282822516800) (lf 8707755023276515573828) (lf 12282159239)) (node (lf 11511308769138242387992) (lf 119859653066816) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 120410684874907) (lf 1004406082942500914) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105595) (lf 8707745985290935238668) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1335435) (lf 3408175) (lf 846767993437601828) (lf 1335435)) (node (lf 221199) (lf 783709901536215064) (lf 221199) (lf 221199)) (node (lf 1613893) (lf 1044940126038065160) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 118760544133190) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033271307) (lf 3539287) (lf 972875387187380262) (lf 5033271307)) (node (lf 15637733513) (lf 9298059818845317169180) (lf 15637733513) (lf 15637733513)) (node (lf 13893197963) (lf 846758098034458644) (lf 13893197963) (lf 13893197963)) (node (lf 1657386792662171752) (lf 7305577260705321746440) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3422724115) (lf 1134996725959720976) (lf 945859281344233528) (lf 3422724115)) (node (lf 133602945163411) (lf 16912449588) (lf 133602945163411) (lf 133602945163411)) (node (lf 1089988771729391762) (lf 1004400584578973734) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712016089) (lf 8559955859918876213260) (lf 16712016089) (lf 16712016089))) (node (node (lf 119307817394325) (lf 688195) (lf 8707854103567829532742) (lf 119307817394325)) (node (lf 7010609527555859234970) (lf 138551887888456) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1567320846287667228) (lf 1062954527366152242) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 8658067569) (lf 846758097832935444) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 846774590507466788) (lf 9463472261)) (node (lf 1237135) (lf 8855256894083166552088) (lf 1237135) (lf 1237135)) (node (lf 98531217821735768159698950) (lf 1004396184787566604) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712016101) (lf 1004423676739420234) (lf 16712016101) (lf 16712016101))) (node (node (lf 1140957189) (lf 3342697) (lf 7231925411090868355114) (lf 1140957189)) (node (lf 8633913991695749628042) (lf 100067235512366) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1941725) (lf 118757188689940) (lf 1941725) (lf 1941725)) (node (lf 2105585) (lf 765686707202113544) (lf 2105585) (lf 2105585))) (node (node (lf 29139004465171) (lf 107214061076526) (lf 1044946171204288568) (lf 29139004465171)) (node (lf 11363464596172608782356) (lf 9150512902146787754038) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 135804250415303) (lf 122610043371558) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846119099) (lf 6936723446222775697420) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361547) (lf 16644595832) (lf 10537361547) (lf 10537361547)) (node (lf 4362575925) (lf 138552827412566) (lf 4362575925) (lf 4362575925)) (node (lf 876647) (lf 120952655151160) (lf 876647) (lf 876647)) (node (lf 3227907) (lf 8117333085738890510356) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355786375) (lf 3227973) (lf 118759872757796) (lf 13355786375)) (node (lf 12953329817) (lf 1116976278525345816) (lf 12953329817) (lf 12953329817)) (node (lf 57729259970569) (lf 909832137485139980) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 120960775323711) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301723143) (lf 3375481) (lf 8560136020396645777450) (lf 5301723143)) (node (lf 11142328850567594852366) (lf 864791188308672564) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13893165199) (lf 105015306240036) (lf 13893165199) (lf 13893165199)) (node (lf 138555110080740) (lf 1044909887320424456) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 85771907383428) (lf 878304194132918326) (lf 8560172059089269456956) (lf 85771907383428)) (node (lf 1107989974220161174) (lf 117660227125306) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 119311374549144) (lf 1004411579963850794) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304224653501) (lf 882782497342423052) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85835946946058649289785356) (lf 864770297587728400) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1135012671898730652) (lf 860268901815189512) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990891) (lf 118760075132988) (lf 1990891) (lf 1990891)) (node (lf 3522833) (lf 118757188370452) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 286739) (lf 3195173) (lf 8560199058696801173524) (lf 286739)) (node (lf 121508719730829) (lf 119856431841296) (lf 121508719730829) (lf 121508719730829)) (node (lf 17248559293) (lf 1004410478170505224) (lf 17248559293) (lf 17248559293)) (node (lf 7449944167) (lf 990899676537126980) (lf 7449944167) (lf 7449944167))) (node (node (lf 13490004103) (lf 3539279) (lf 1062964968028782628) (lf 13490004103)) (node (lf 10847144912192639614982) (lf 837755298235498524) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107668906121) (lf 122605478903828) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175194347) (lf 630578718380752904) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187983) (lf 1335363) (lf 8117414167024857743410) (lf 1187983)) (node (lf 1466419) (lf 1135017065582231604) (lf 1466419) (lf 1466419)) (node (lf 63228026216531) (lf 120959097602084) (lf 63228026216531) (lf 63228026216531)) (node (lf 9150697582724241866934) (lf 1062968268442927112) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1253401) (lf 1135012670153392192) (lf 990910678431400004) (lf 1253401)) (node (lf 67623924949035) (lf 9150666030031676768320) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029675162) (lf 891810589130145842) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105535) (lf 972888579582279692) (lf 2105535) (lf 2105535)))) (node (node (node (lf 7158066364012550996100) (lf 3522863) (lf 801734195516096548) (lf 7158066364012550996100)) (node (lf 516111) (lf 819738698689445912) (lf 516111) (lf 516111)) (node (lf 97926681115941660810297348) (lf 1062924286098661384) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642313) (lf 1004423676470984774) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9597722763) (lf 3539291) (lf 972880884745601062) (lf 9597722763)) (node (lf 3959808043) (lf 1080949679992766492) (lf 3959808043) (lf 3959808043)) (node (lf 129207314800843) (lf 882810540257738772) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192107241) (lf 8707529810309797806088) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5570453523) (lf 1134996726496591896) (lf 1062952873400696888) (lf 5570453523)) (node (lf 1089973376418857106) (lf 8855274924974350483510) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51132995624981) (lf 1004406082137194534) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615707) (lf 801717702841630732) (lf 8389615707) (lf 8389615707))) (node (node (lf 7969714099905612644488) (lf 138549404860500) (lf 990910679370924114) (lf 7969714099905612644488)) (node (lf 9224227823600260169882) (lf 117661569302606) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353181) (lf 107764957872184) (lf 16980353181) (lf 16980353181)) (node (lf 8657969217) (lf 118757188206612) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13221601413) (lf 3506491) (lf 1044932977064558628) (lf 13221601413)) (node (lf 1826959) (lf 7379562404179991855128) (lf 1826959) (lf 1826959)) (node (lf 118210990497927) (lf 105012756152332) (lf 118210990497927) (lf 118210990497927)) (node (lf 16712016073) (lf 1062960569982378058) (lf 16712016073) (lf 16712016073))) (node (node (lf 10537246859) (lf 3260781) (lf 846770192461004842) (lf 10537246859)) (node (lf 4093992973) (lf 105564793733166) (lf 4093992973) (lf 4093992973)) (node (lf 14832672909) (lf 1004423673115541524) (lf 14832672909) (lf 14832672909)) (node (lf 7718199347) (lf 972870987127537672) (lf 7718199347) (lf 7718199347))) (node (node (lf 46732801155093) (lf 13087653934) (lf 1044950569250865208) (lf 46732801155093)) (node (lf 65424767508531) (lf 131953610063926) (lf 65424767508531) (lf 65424767508531)) (node (lf 118211661586583) (lf 1044926379995160614) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020102025499227553852) (lf 7231889365801174908940) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 14698111123) (lf 684626311687372816) (lf 14698111123) (lf 14698111123)) (node (lf 8389140541) (lf 136355548954736) (lf 8389140541) (lf 8389140541)) (node (lf 942187) (lf 129755190755384) (lf 942187) (lf 942187)) (node (lf 3326211) (lf 6936777493816350752788) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355901063) (lf 3162439) (lf 891820483057057828) (lf 13355901063)) (node (lf 303139) (lf 138548666662936) (lf 303139) (lf 303139)) (node (lf 110514274869385) (lf 945832893937762316) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234301610) (lf 127557845188703) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745222795) (lf 3506553) (lf 8560172049193664806954) (lf 11745222795)) (node (lf 16040452267) (lf 1080963973643681844) (lf 16040452267) (lf 16040452267)) (node (lf 1695945) (lf 105015977410596) (lf 1695945) (lf 1695945)) (node (lf 16913416420) (lf 7748479262460251439112) (lf 16913416420) (lf 16913416420))) (node (node (lf 1677910023) (lf 12215148598) (lf 8707755018878469062716) (lf 1677910023)) (node (lf 31339772813337) (lf 136351925076026) (lf 31339772813337) (lf 31339772813337)) (node (lf 136354006106264) (lf 118760074985514) (lf 136354006106264) (lf 136354006106264)) (node (lf 9445872513899808129212) (lf 118756651499532) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 85837127663781805736230924) (lf 1080943082922737680) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564735) (lf 74773166325768) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 1004423675799896124) (lf 1990819) (lf 1990819)) (node (lf 3326229) (lf 7231970434992514236436) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 8707809040083765051412) (lf 1204357)) (node (lf 8117414157133615939724) (lf 9150666003643397701648) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 565315) (lf 1004413776705437704) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 1044957722250641476) (lf 6912794663) (lf 6912794663))) (node (node (lf 10268844169) (lf 3277139) (lf 1044956066809085988) (lf 10268844169)) (node (lf 12282290311) (lf 105563585773596) (lf 12282290311) (lf 12282290311)) (node (lf 50033081278475) (lf 765693306889125908) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943791) (lf 972854494452875272) (lf 16040943791) (lf 16040943791))) (node (node (lf 10805715085) (lf 878304191582781456) (lf 972886383109128242) (lf 10805715085)) (node (lf 63225878470707) (lf 119852807913524) (lf 63225878470707) (lf 63225878470707)) (node (lf 102157552558725185994768402) (lf 127550328922148) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1693419988264484920) (lf 666609713080860684) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 31337759285257) (lf 1080973872671359048) (lf 8707908145663846449220) (lf 31337759285257)) (node (lf 103916399648923) (lf 963880277192114248) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718605909) (lf 1004418177570586674) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056383) (lf 1062968268711362572) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483101701) (lf 3326259) (lf 891806189405683748) (lf 2483101701)) (node (lf 1319063) (lf 10200973336) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 1004384090159480844) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044872) (lf 1062958376529264710) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 11476787339) (lf 3318163) (lf 972886382303821862) (lf 11476787339)) (node (lf 102816082649227) (lf 136349911810076) (lf 102816082649227) (lf 102816082649227)) (node (lf 1941707) (lf 891794096455729172) (lf 1941707) (lf 1941707)) (node (lf 1974511) (lf 882780298319003656) (lf 1974511) (lf 1974511))) (node (node (lf 14161191059) (lf 878304192388087836) (lf 990899676335603768) (lf 14161191059)) (node (lf 31339638579221) (lf 864791189650931766) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 891817740720455718) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 891789696731217932) (lf 16980599027) (lf 16980599027))) (node (node (lf 972865490711117960) (lf 1080981571400237142) (lf 1062977069904658536) (lf 972865490711117960)) (node (lf 35738222026781) (lf 138552290541646) (lf 35738222026781) (lf 35738222026781)) (node (lf 778327) (lf 122608834625592) (lf 778327) (lf 778327)) (node (lf 17249018097) (lf 747678905762365460) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1006706695) (lf 3408193) (lf 108856349229092) (lf 1006706695)) (node (lf 4362346525) (lf 9150449835259330035736) (lf 4362346525) (lf 4362346525)) (node (lf 7896134315035445444742) (lf 846753702135431180) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742763) (lf 122610043732050) (lf 7315742763) (lf 7315742763))) (node (node (lf 702640716170477700) (lf 3375473) (lf 990885382684344362) (lf 702640716170477700)) (node (lf 7315365925) (lf 113261375242286) (lf 7315365925) (lf 7315365925)) (node (lf 61028197556295) (lf 1062954525352886292) (lf 61028197556295) (lf 61028197556295)) (node (lf 1990835) (lf 6936777487219280986120) (lf 1990835) (lf 1990835))) (node (node (lf 83418980840614172431630340) (lf 105564055535668) (lf 129756868476984) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855638) (lf 7379562422871689527354) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571222) (lf 1062972118746890278) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020102025498287898684) (lf 8117333081340843999244) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 8043618171440365453450) (lf 8855121781696298680336) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570810909) (lf 122606687084582) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925349) (lf 882808887433527356) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 8117369114535909539860) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13745036271623) (lf 3293511) (lf 990899676335603748) (lf 13745036271623)) (node (lf 1368227) (lf 95667980976156) (lf 1368227) (lf 1368227)) (node (lf 128107668906183) (lf 122610043158540) (lf 128107668906183) (lf 128107668906183)) (node (lf 8389501029) (lf 129757339123820) (lf 8389501029) (lf 8389501029))) (node (node (lf 13892968591) (lf 3375485) (lf 8707755008982864412714) (lf 13892968591)) (node (lf 96218744414351) (lf 102260219002932) (lf 96218744414351) (lf 96218744414351)) (node (lf 13893181585) (lf 122608700391460) (lf 13893181585) (lf 13893181585)) (node (lf 8121147447) (lf 8707709954294892953608) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838659591) (lf 1135014320695902262) (lf 1044953873423073340) (lf 5838659591)) (node (lf 66524279136281) (lf 9150485886046581620800) (lf 66524279136281) (lf 66524279136281)) (node (lf 67626206978123) (lf 1044940128319766570) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056863) (lf 7231970430594467725324) (lf 1056863) (lf 1056863))) (node (node (lf 103914386186381) (lf 9150404794865009737744) (lf 103914386186381) (lf 103914386186381)) (node (lf 516143) (lf 1004393985495842824) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 1062972120223285308) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 8117414150532183326740) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 155653) (lf 3359007) (lf 8117450179329202356244) (lf 155653)) (node (lf 121506840682645) (lf 9150449830861283524624) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581121) (lf 801715506838388744) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 1004413780731969604) (lf 15906709733) (lf 15906709733))) (node (node (lf 9740205138888510980100) (lf 3244363) (lf 1062958370958917668) (lf 9740205138888510980100)) (node (lf 10773348927598900822020) (lf 1080949679992504348) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13490495625) (lf 1044912086343999500) (lf 13490495625) (lf 13490495625)) (node (lf 16980484325) (lf 1062972122370768988) (lf 16980484325) (lf 16980484325))) (node (node (lf 10035172900632860393480) (lf 3506557) (lf 846774590507515954) (lf 10035172900632860393480)) (node (lf 1581231) (lf 1080969471201902644) (lf 1581231) (lf 1581231)) (node (lf 131955221397648) (lf 122609103093796) (lf 131955221397648) (lf 131955221397648)) (node (lf 16712130775) (lf 972886380290555912) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429659287) (lf 1135009371618508858) (lf 7748524331441874059332) (lf 14429659287)) (node (lf 11511056563710617616408) (lf 1116998268757901376) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 121510733439131) (lf 97862910672946) (lf 121510733439131) (lf 121510733439131)) (node (lf 974943) (lf 7305793435686459179020) (lf 974943) (lf 974943)))) (node (node (node (lf 1335431) (lf 3162411) (lf 8707854076080038838292) (lf 1335431)) (node (lf 270351) (lf 7379400274593406222360) (lf 270351) (lf 270351)) (node (lf 1630403) (lf 990896930509520904) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 1004413780866187334) (lf 16040911047) (lf 16040911047))) (node (node (lf 1138699) (lf 3408215) (lf 7305676356389798494246) (lf 1138699)) (node (lf 8486322024707295297670) (lf 8043681221830785957916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 105013293023252) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 666607515399782408) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 981874338628845584) (lf 882808885621522488) (lf 1204243)) (node (lf 92487031319406406267060242) (lf 14630469684) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 133605361344659) (lf 129757338239012) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905775456473) (lf 7231790286609372577804) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 119307280507029) (lf 117660831105108) (lf 1044953874094161990) (lf 119307280507029)) (node (lf 102816351084699) (lf 119860189937736) (lf 102816351084699) (lf 102816351084699)) (node (lf 1567303803656110108) (lf 1004423675128807474) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 1958079) (lf 765693303332306964) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2483200005) (lf 3506487) (lf 1044928579017981988) (lf 2483200005)) (node (lf 1269903) (lf 7379517368183718068248) (lf 1269903) (lf 1269903)) (node (lf 98530627489893313900199942) (lf 747674510333100044) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257865) (lf 118760812568650) (lf 15638257865) (lf 15638257865))) (node (node (lf 7453250302387237781643) (lf 3178857) (lf 1062968270456193062) (lf 7453250302387237781643)) (node (lf 1053944579064422562) (lf 95663149187118) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1810629) (lf 945837291984273428) (lf 1810629) (lf 1810629)) (node (lf 1974509) (lf 6272640657369000624136) (lf 1974509) (lf 1974509))) (node (node (lf 14161436819) (lf 1080953531236483100) (lf 1044943972181000248) (lf 14161436819)) (node (lf 33538930286613) (lf 109963377180726) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748167) (lf 1004418176765280294) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315707) (lf 1044912086343516172) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107389979) (lf 16107462768) (lf 6107389979) (lf 6107389979)) (node (lf 4094124061) (lf 16912449620) (lf 4094124061) (lf 4094124061)) (node (lf 843877) (lf 14496292920) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 7231889370199221420052) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 882808885621522468) (lf 9597689991)) (node (lf 10805813393) (lf 113259898847256) (lf 10805813393) (lf 10805813393)) (node (lf 57729259987013) (lf 891817738975625228) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726091) (lf 1062964973599031378) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301739535) (lf 3506545) (lf 7748479281151949111338) (lf 5301739535)) (node (lf 61026049810471) (lf 138550143057966) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040714443) (lf 122606686879780) (lf 16040714443) (lf 16040714443)) (node (lf 16309182643) (lf 945830694041878536) (lf 16309182643) (lf 16309182643))) (node (node (lf 702645114753925252) (lf 548916) (lf 7748515319844572790844) (lf 702645114753925252)) (node (lf 135801968320663) (lf 9298059835337991585850) (lf 135801968320663) (lf 135801968320663)) (node (lf 136903762043033) (lf 882798991828877354) (lf 136903762043033) (lf 136903762043033)) (node (lf 17249050861) (lf 972875385442549772) (lf 17249050861) (lf 17249050861))) (node (node (lf 51129237020685) (lf 7379481334988652527632) (lf 51129237020685) (lf 51129237020685)) (node (lf 139101174472861) (lf 860264503768612872) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990887) (lf 1004413780195098684) (lf 1990887) (lf 1990887)) (node (lf 3440913) (lf 891794094777892884) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 155655) (lf 3490079) (lf 8117459186528457113620) (lf 155655)) (node (lf 103914386137229) (lf 113259361976336) (lf 103914386137229) (lf 103914386137229)) (node (lf 11806492703664705601568) (lf 846751503112175624) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906676933) (lf 118760410701892) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731907719) (lf 3359055) (lf 118761349333028) (lf 9731907719)) (node (lf 10846928735012479320070) (lf 8855256896282189807644) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15638143177) (lf 1062972117002059788) (lf 15638143177) (lf 15638143177)) (node (lf 7584210991) (lf 5460866824533992112136) (lf 7584210991) (lf 7584210991))) (node (node (lf 1224996691971768328) (lf 3408255) (lf 1044932977064607794) (lf 1224996691971768328)) (node (lf 1974465) (lf 981894675969933364) (lf 1974465) (lf 1974465)) (node (lf 47834460741651) (lf 14497079332) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577781975) (lf 972892977360420872) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642887) (lf 12886237248) (lf 972888583340376132) (lf 14429642887)) (node (lf 1531963) (lf 131954281152576) (lf 1531963) (lf 1531963)) (node (lf 138003407855771) (lf 882810542271004722) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105591) (lf 972886380558991372) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597579) (lf 3440943) (lf 882796790993436708) (lf 1597579)) (node (lf 778267) (lf 6715398552731947221016) (lf 778267) (lf 778267)) (node (lf 11953940565910847266882) (lf 1044909887320743944) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15503777959) (lf 122610043633734) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033287691) (lf 3359067) (lf 846767993437749286) (lf 5033287691)) (node (lf 1908873) (lf 113260167282716) (lf 1908873) (lf 1908873)) (node (lf 15772377291) (lf 860290892853379092) (lf 15772377291) (lf 15772377291)) (node (lf 1657395039200723052) (lf 972858892499451912) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5570207763) (lf 878287699444989976) (lf 118759872757816) (lf 5570207763)) (node (lf 837769598262853778) (lf 7084387493895012302902) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1089990970752647314) (lf 105014500982822) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 141303956185305) (lf 8707529812508821061644) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 119307280490633) (lf 1597524) (lf 8707908146763358076998) (lf 119307280490633)) (node (lf 9224227824150620029098) (lf 9150666034429723279432) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353243) (lf 1062972119552196658) (lf 16980353243) (lf 16980353243)) (node (lf 8658067521) (lf 882786895388770324) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 882803388063301668) (lf 10000343173)) (node (lf 1564823) (lf 9150404799263056248856) (lf 1564823) (lf 1564823)) (node (lf 118211393167559) (lf 860285394758287372) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638241481) (lf 1044946171204460618) (lf 15638241481) (lf 15638241481))) (node (node (lf 1946296333) (lf 3506539) (lf 7305712387385840779306) (lf 1946296333)) (node (lf 4093992997) (lf 9150404811357684154414) (lf 4093992997) (lf 4093992997)) (node (lf 1810573) (lf 122610043224084) (lf 1810573) (lf 1810573)) (node (lf 1990771) (lf 6936741458422261956616) (lf 1990771) (lf 1990771))) (node (node (lf 29139004497941) (lf 878301994572759086) (lf 1062960569982206008) (lf 29139004497941)) (node (lf 1499191) (lf 981884780365381686) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 990896932522786854) (lf 119311441649815) (lf 119311441649815)) (node (lf 9298289549712696230074) (lf 8707610877302113878028) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550643867) (lf 16912769148) (lf 12550643867) (lf 12550643867)) (node (lf 35738221977629) (lf 131956025983066) (lf 35738221977629) (lf 35738221977629)) (node (lf 942183) (lf 122610311200824) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 8560054943508725055508) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 990895278289027108) (lf 11208351879)) (node (lf 12953329809) (lf 119856968712216) (lf 12953329809) (lf 12953329809)) (node (lf 1477237857281687560) (lf 909804096918732812) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16846250187) (lf 120960776134748) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301985295) (lf 3424633) (lf 8707709972986590625834) (lf 5301985295)) (node (lf 11142328850567594819598) (lf 900819985864507444) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040714383) (lf 122607492284452) (lf 16040714383) (lf 16040714383)) (node (lf 138555110080740) (lf 1062924286098341896) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 85772108734596) (lf 864791194952532022) (lf 8707746011679214305340) (lf 85772108734596)) (node (lf 1107989974220062870) (lf 119859250413626) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136354006220952) (lf 1004413778987139114) (lf 136354006220952) (lf 136354006220952)) (node (lf 16980484317) (lf 891789696731381772) (lf 16980484317) (lf 16980484317))) (node (node (lf 85837127663781805736280084) (lf 900799095143563280) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1135012671898730652) (lf 666607518017028104) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925315) (lf 118759873044540) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 990873288056438804) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 972892978165727252) (lf 77978150488493595035746308)) (node (lf 6936696433977169445004) (lf 131951059927056) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 17248559265) (lf 891817738707189768) (lf 17248559265) (lf 17248559265)) (node (lf 7986815079) (lf 1004423676336767044) (lf 7986815079) (lf 7986815079))) (node (node (lf 9731907717) (lf 3162451) (lf 120960775323684) (lf 9731907717)) (node (lf 12282355879) (lf 102265050841116) (lf 12282355879) (lf 12282355879)) (node (lf 8560262138234951729288) (lf 860278798225293332) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175194343) (lf 6936606350433440595976) (lf 16175194343) (lf 16175194343))) (node (node (lf 88520417976457) (lf 734172510832263184) (lf 8560136024794692288562) (lf 88520417976457)) (node (lf 32439284441139) (lf 113255335444532) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033618214931) (lf 120952655151140) (lf 50033618214931) (lf 50033618214931)) (node (lf 2039929) (lf 8560280116893024223240) (lf 2039929) (lf 2039929))) (node (node (lf 13745439023113) (lf 109962102210632) (lf 1044953873959944260) (lf 13745439023113)) (node (lf 94905178124558541550665754) (lf 9298276011418640646208) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029609626) (lf 1004411580500721714) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056439) (lf 8560199054298754662412) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1089541) (lf 3162419) (lf 93462246801444) (lf 1089541)) (node (lf 778255) (lf 837753097467363352) (lf 778255) (lf 778255)) (node (lf 11953940565910645915652) (lf 1062972116733624328) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196226605860044900) (lf 1044943978019749958) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10403029131) (lf 3178845) (lf 8560136018197622521894) (lf 10403029131)) (node (lf 32438747488267) (lf 117658213859356) (lf 32438747488267) (lf 32438747488267)) (node (lf 8634058124478159274122) (lf 882786897200971796) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194349) (lf 765686706262540296) (lf 16175194349) (lf 16175194349))) (node (node (lf 10134659219) (lf 89620667072540) (lf 891820483057057848) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 9297996782744185028662) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 46734814781461) (lf 882810541465698342) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615675) (lf 76969572335628) (lf 8389615675) (lf 8389615675))) (node (node (lf 972865490711134356) (lf 981902379597906006) (lf 1062968273408983122) (lf 972865490711134356)) (node (lf 1548349) (lf 119860592590926) (lf 1548349) (lf 1548349)) (node (lf 138553297944732) (lf 107758515421240) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050873) (lf 990873288056274964) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13221666949) (lf 3522875) (lf 1062947375842476068) (lf 13221666949)) (node (lf 8191210140627507527822) (lf 7600923333064909127704) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023109831) (lf 76972189745164) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150666052579048063176) (lf 1062972121162809418) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 86321394720901) (lf 3309933) (lf 882798990016839722) (lf 86321394720901)) (node (lf 7315365931) (lf 7600959373956556062766) (lf 7315365931) (lf 7315365931)) (node (lf 15906611341) (lf 1044940126843371540) (lf 15906611341) (lf 15906611341)) (node (lf 2023667) (lf 8560054936911655288840) (lf 2023667) (lf 2023667))) (node (node (lf 46732801187861) (lf 107214597963828) (lf 1062964968028782648) (lf 46732801187861)) (node (lf 30239992635415) (lf 136351656640566) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116066455) (lf 1044957720237375526) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025499227422780) (lf 7305676342096147333132) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12550627467) (lf 6715299469142098378768) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311901) (lf 138554572243056) (lf 68723839311901) (lf 68723839311901)) (node (lf 942115) (lf 129749620613176) (lf 942115) (lf 942115)) (node (lf 3350935) (lf 7231925398996240449556) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3211591) (lf 909834881834975268) (lf 13356032135)) (node (lf 319523) (lf 9150666008041444212760) (lf 319523) (lf 319523)) (node (lf 14564270279) (lf 1004418175020449804) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 127558315868264) (lf 1941613) (lf 1941613))) (node (node (lf 13892706443) (lf 3539321) (lf 8707746001783609655338) (lf 13892706443)) (node (lf 11745419407) (lf 1116992771199516724) (lf 11745419407) (lf 11745419407)) (node (lf 1974479) (lf 122608163455012) (lf 1974479) (lf 1974479)) (node (lf 16913465572) (lf 972880882732335112) (lf 16913465572) (lf 16913465572))) (node (node (lf 3691192343) (lf 13087719478) (lf 8707773033276978577468) (lf 3691192343)) (node (lf 66524279136309) (lf 138550948364346) (lf 66524279136309) (lf 66524279136309)) (node (lf 1794139) (lf 118758665084970) (lf 1794139) (lf 1794139)) (node (lf 1056891) (lf 990868890009927692) (lf 1056891) (lf 1056891))) (node (node (lf 86322065875085) (lf 7084369458605781860368) (lf 86322065875085) (lf 86322065875085)) (node (lf 532543) (lf 122604673597448) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 1044957721713770556) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424537) (lf 7305757411287486660628) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 990910675210174484) (lf 1335429)) (node (lf 8117414155484147122316) (lf 9298275985030361579536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 581699) (lf 945830694914506760) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 1062957277017636932) (lf 16040927463) (lf 16040927463))) (node (node (lf 110511187435657) (lf 3293523) (lf 1062970465587003428) (lf 110511187435657)) (node (lf 15503646887) (lf 9150449837458353291292) (lf 15503646887) (lf 15503646887)) (node (lf 12175328519692063694914) (lf 1004396185324437524) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911055) (lf 8117197971152999383048) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187981) (lf 864780748316999696) (lf 8560199075189475590194) (lf 1187981)) (node (lf 92484965266054652776169490) (lf 688180) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102158438002440724053245970) (lf 127558314950692) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872528070710259417144) (lf 6272559594774731063308) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10330320810210796666888) (lf 1080973874818842696) (lf 972888583474593862) (lf 10330320810210796666888)) (node (lf 138001394393267) (lf 981894675970031688) (lf 138001394393267) (lf 138001394393267)) (node (lf 51133398294557) (lf 118759201955890) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023663) (lf 8560280119092047478796) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630585349) (lf 3424565) (lf 909820588183601188) (lf 4630585349)) (node (lf 1319055) (lf 1080947480969248792) (lf 1319055) (lf 1319055)) (node (lf 47834058006599) (lf 105012755988492) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196226605860028488) (lf 1062958370959122502) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 13624270987) (lf 3514795) (lf 8560199068592405823526) (lf 13624270987)) (node (lf 129205167055019) (lf 138548935098396) (lf 129205167055019) (lf 129205167055019)) (node (lf 1663117) (lf 1004411578487455764) (lf 1663117) (lf 1663117)) (node (lf 16175177961) (lf 891787497707962376) (lf 16175177961) (lf 16175177961))) (node (node (lf 12013723795) (lf 864780749122306076) (lf 1044942872669356088) (lf 12013723795)) (node (lf 33538661834789) (lf 105565330604086) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426781003847) (lf 1004411579695415334) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599019) (lf 909804095509135372) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269787) (lf 14631067738) (lf 8707908158857985982556) (lf 1269787)) (node (lf 68723839311931) (lf 14362001492) (lf 68723839311931) (lf 68723839311931)) (node (lf 778319) (lf 111057050353720) (lf 778319) (lf 778319)) (node (lf 17249018049) (lf 6936723450620822208532) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1543577607) (lf 3440961) (lf 14495973412) (lf 1543577607)) (node (lf 2214797329) (lf 9298023787849274884120) (lf 2214797329) (lf 2214797329)) (node (lf 8486430125394151096454) (lf 1004406080392364044) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7181262891) (lf 990907379560972370) (lf 7181262891) (lf 7181262891))) (node (node (lf 1171471) (lf 3408241) (lf 1044928579018096682) (lf 1171471)) (node (lf 7315169293) (lf 11677630510) (lf 7315169293) (lf 7315169293)) (node (lf 43435743043599) (lf 1062930883168428052) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880275) (lf 972875385174114312) (lf 16577880275) (lf 16577880275))) (node (node (lf 83418980840616371454885892) (lf 109964249595956) (lf 1044956066809086008) (lf 83418980840616371454885892)) (node (lf 93696104730989123407757334) (lf 864793388674187322) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061472918) (lf 860285396771553322) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599021) (lf 8560054939110678544396) (lf 16980599021) (lf 16980599021))) (node (node (lf 1286173) (lf 9150269686876188377104) (lf 1286173) (lf 1286173)) (node (lf 8389107741) (lf 105014501302310) (lf 8389107741) (lf 8389107741)) (node (lf 1990885) (lf 1004410481660166204) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 8560090972305744085012) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40133315338247) (lf 3342663) (lf 1044942872669356068) (lf 40133315338247)) (node (lf 1400995) (lf 819740897712701468) (lf 1400995) (lf 1400995)) (node (lf 119310502125705) (lf 990896930777956364) (lf 119310502125705) (lf 119310502125705)) (node (lf 13429788193594314408036) (lf 1044956072647655516) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7600842263877932630150) (lf 3391869) (lf 8560199070791429079082) (lf 7600842263877932630150)) (node (lf 131403384971431) (lf 12482723892) (lf 131403384971431) (lf 131403384971431)) (node (lf 16174932113) (lf 108864469516324) (lf 16174932113) (lf 16174932113)) (node (lf 7986798679) (lf 7748515291257270468616) (lf 7986798679) (lf 7986798679))) (node (node (lf 5838921751) (lf 864793393975787578) (lf 1062968271932588092) (lf 5838921751)) (node (lf 35737953542169) (lf 9298059838636526469184) (lf 35737953542169) (lf 35737953542169)) (node (lf 51133398212635) (lf 1044928579018416170) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007735) (lf 7748479264659274694668) (lf 1007735) (lf 1007735))) (node (node (lf 121506572230797) (lf 9297978747454954586128) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581247) (lf 860280996443275272) (lf 1581247) (lf 1581247)) (node (lf 7047258149) (lf 891820491177246788) (lf 7047258149) (lf 7047258149)) (node (lf 3440925) (lf 8560136008302017871892) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 286725) (lf 3408159) (lf 8560172037099036901396) (lf 286725)) (node (lf 103914654638221) (lf 7600959357463881646096) (lf 103914654638221) (lf 103914654638221)) (node (lf 11806208975238779568160) (lf 105012487716872) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1908965) (lf 945863686705791044) (lf 1908965) (lf 1908965))) (node (node (lf 9740205143286557491204) (lf 3260747) (lf 118760812396580) (lf 9740205143286557491204)) (node (lf 1368103) (lf 7084369465202851627036) (lf 1368103) (lf 1368103)) (node (lf 128107668906181) (lf 1044957718492545036) (lf 128107668906181) (lf 128107668906181)) (node (lf 1135039063399416036) (lf 1062977068226936936) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1224988445433233416) (lf 3539325) (lf 882803388063350834) (lf 1224988445433233416)) (node (lf 1433745) (lf 1116998268757737524) (lf 1433745) (lf 1433745)) (node (lf 1728595) (lf 115461539381284) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 8117459179931387346952) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159251) (lf 900825489529700416) (lf 972886384317087812) (lf 12282159251)) (node (lf 11511308769138242404404) (lf 117660629778496) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 138003542139035) (lf 122607492333618) (lf 138003542139035) (lf 138003542139035)) (node (lf 909407) (lf 972885281047347212) (lf 909407) (lf 909407)))) (node (node (node (lf 1597575) (lf 3309867) (lf 8707908119275567382548) (lf 1597575)) (node (lf 778273) (lf 85772107743256) (lf 778273) (lf 778273)) (node (lf 1663171) (lf 990866691188293640) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 945864779774967878) (lf 16040911015) (lf 16040911015))) (node (node (lf 1812045835) (lf 3424599) (lf 972870989140803622) (lf 1812045835)) (node (lf 1368201) (lf 109961632350236) (lf 1368201) (lf 1368201)) (node (lf 14698537163) (lf 81370236256276) (lf 14698537163) (lf 14698537163)) (node (lf 70926084186217) (lf 6936642379230459625480) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1543675923) (lf 10939924496) (lf 891816085010481208) (lf 1543675923)) (node (lf 102816619585683) (lf 16107044916) (lf 102816619585683) (lf 102816619585683)) (node (lf 1089990970954113218) (lf 1004396186532397094) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 17249018089) (lf 7748299120674179547148) (lf 17249018089) (lf 17249018089))) (node (node (lf 119307280507017) (lf 688163) (lf 1062968272603676742) (lf 119307280507017)) (node (lf 138001260109995) (lf 131954818023496) (lf 138001260109995) (lf 138001260109995)) (node (lf 1567320846287716380) (lf 1044932977064927282) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 9445859000902036996286) (lf 801722100888141844) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630683653) (lf 3211577) (lf 1062942977795899428) (lf 4630683653)) (node (lf 1564827) (lf 7600878297068635340824) (lf 1564827) (lf 1564827)) (node (lf 98531217785703672605851654) (lf 1004393985764278284) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803301) (lf 122610043666506) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1155085) (lf 3211625) (lf 801734195918815274) (lf 1155085)) (node (lf 1053937981793255562) (lf 11677368366) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1941701) (lf 1004418175557320724) (lf 1941701) (lf 1941701)) (node (lf 17248952553) (lf 972868788104249352) (lf 17248952553) (lf 17248952553))) (node (node (lf 7748434236364146507923) (lf 1116999920441557020) (lf 1062958370958917688) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 9150485880549023481910) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415315) (lf 118760074952742) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846250203) (lf 1062926485121433612) (lf 16846250203) (lf 16846250203))) (node (node (lf 85232590957988797898440714) (lf 16107724912) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8389107771) (lf 119861129461846) (lf 8389107771) (lf 8389107771)) (node (lf 942181) (lf 14967046200) (lf 942181) (lf 942181)) (node (lf 3195139) (lf 7748398204264028389396) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 891816085010481188) (lf 10134560903)) (node (lf 12953329821) (lf 9150512885654113337368) (lf 12953329821) (lf 12953329821)) (node (lf 40136939708425) (lf 891789698409218060) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726059) (lf 1062964968028889170) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301723147) (lf 3539313) (lf 972880885014036522) (lf 5301723147)) (node (lf 11142112669538808283150) (lf 9298239972726016966702) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13893197967) (lf 105014769303588) (lf 13893197967) (lf 13893197967)) (node (lf 16980582643) (lf 118756383064072) (lf 16980582643) (lf 16980582643))) (node (node (lf 85772108734610) (lf 1597492) (lf 972885284268572732) (lf 85772108734610)) (node (lf 855784546461073558) (lf 113262180548666) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136903761928345) (lf 1004410480452206634) (lf 136903761928345) (lf 136903761928345)) (node (lf 17249050845) (lf 8560090967907697573900) (lf 17249050845) (lf 17249050845))) (node (node (lf 51131384569877) (lf 95667175669776) (lf 51131384569877) (lf 51131384569877)) (node (lf 105565801365660) (lf 630578720997998600) (lf 105565801365660) (lf 105565801365660)) (node (lf 1892547) (lf 945860937725395004) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 909808493555810324) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 286727) (lf 3522847) (lf 8560181044298291658772) (lf 286727)) (node (lf 121506572181645) (lf 9664364560) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806492703664705568800) (lf 882810539452432392) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876165) (lf 118760409915460) (lf 1876165) (lf 1876165))) (node (node (lf 10268778631) (lf 3440975) (lf 990907372917112868) (lf 10268778631)) (node (lf 10847144912193109418018) (lf 9150404801462079504412) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14564270217) (lf 105013292859412) (lf 14564270217) (lf 14564270217)) (node (lf 7449960527) (lf 630578717038575624) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731956877) (lf 3506559) (lf 1062947375842525234) (lf 9731956877)) (node (lf 1974417) (lf 13422362676) (lf 1974417) (lf 1974417)) (node (lf 63228026200147) (lf 14496292900) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577781943) (lf 990910674404868104) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429905047) (lf 13087801408) (lf 972892981386952772) (lf 14429905047)) (node (lf 33539064487979) (lf 136352327729216) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029675210) (lf 882803389875388466) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105583) (lf 8560181039900245147660) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1335443) (lf 3457327) (lf 118758396182564) (lf 1335443)) (node (lf 188431) (lf 95667712540696) (lf 188431) (lf 188431)) (node (lf 11953868501719538221060) (lf 1044957718224109576) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9076870068535266164902) (lf 990900782491205702) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033385995) (lf 3391835) (lf 118758396330022) (lf 5033385995)) (node (lf 15570616456) (lf 981870486714220572) (lf 15570616456) (lf 15570616456)) (node (lf 14698504331) (lf 846758100181942292) (lf 14698504331) (lf 14698504331)) (node (lf 1657395039200723048) (lf 8117233999950018412552) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5570224147) (lf 10939990040) (lf 990895278289027128) (lf 5570224147)) (node (lf 1089973376620322978) (lf 7379535399074901999670) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8929206034056095482002) (lf 122606687027238) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153058410315186392) (lf 747674506507878412) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 119307817394313) (lf 131952334995540) (lf 1062968272872112202) (lf 119307817394313)) (node (lf 9224227824150620029082) (lf 963883575726997582) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853149) (lf 105015977410616) (lf 14832853149) (lf 14832853149)) (node (lf 8658034801) (lf 891794094777729044) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13221568645) (lf 3440955) (lf 118759201587236) (lf 13221568645)) (node (lf 1826967) (lf 9297978751853001097240) (lf 1826967) (lf 1826967)) (node (lf 127007486189767) (lf 801717705861644300) (lf 127007486189767) (lf 127007486189767)) (node (lf 136905372803273) (lf 1044957722653294666) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9887580933094851559428) (lf 3178861) (lf 972875387455815722) (lf 9887580933094851559428)) (node (lf 2885984269) (lf 102266258800686) (lf 2885984269) (lf 2885984269)) (node (lf 1941645) (lf 990896931314827284) (lf 1941645) (lf 1941645)) (node (lf 7986896947) (lf 7231889363602151653384) (lf 7986896947) (lf 7986896947))) (node (node (lf 46731190542357) (lf 927848737299611694) (lf 118761349333048) (lf 46731190542357)) (node (lf 31339772796967) (lf 12214501430) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415255) (lf 1004423674323501094) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072701) (lf 765688906225369100) (lf 2072701) (lf 2072701))) (node (node (lf 14698127515) (lf 16913031292) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311925) (lf 136354072559706) (lf 68723839311925) (lf 68723839311925)) (node (lf 843843) (lf 127550328922168) (lf 843843) (lf 843843)) (node (lf 3293443) (lf 8707628896098669903892) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 1044938474622779428) (lf 13355835527)) (node (lf 864779649611399312) (lf 131951596797976) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 13490512069) (lf 1004413776973873164) (lf 13490512069) (lf 13490512069)) (node (lf 16846250155) (lf 120960775348316) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956875) (lf 3449251) (lf 7305793452179133595690) (lf 9731956875)) (node (lf 11745452199) (lf 100061195714612) (lf 11745452199) (lf 11745452199)) (node (lf 131405532717255) (lf 12818251812) (lf 131405532717255) (lf 131405532717255)) (node (lf 16913465586) (lf 7231970428395444469768) (lf 16913465586) (lf 16913465586))) (node (node (lf 1237015) (lf 900827140072210486) (lf 972886383780216892) (lf 1237015)) (node (lf 9076653868811560468630) (lf 9150566947541339553850) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117012018962432152) (lf 945860936517435434) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16980484285) (lf 909804095509299212) (lf 16980484285) (lf 16980484285))) (node (node (lf 85837127663781805736280076) (lf 79170474770448) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138551150198940) (lf 1004384089891045384) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925283) (lf 990896933999181884) (lf 1925283) (lf 1925283)) (node (lf 3277077) (lf 1044916484390191124) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1106053) (lf 3260709) (lf 8117513229723985657876) (lf 1106053)) (node (lf 8117288054694580748428) (lf 136349106503696) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1153027620231151776) (lf 891787499385962504) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047274567) (lf 1044942878508122180) (lf 7047274567) (lf 7047274567))) (node (node (lf 10268778629) (lf 3195219) (lf 127557845188644) (lf 10268778629)) (node (lf 11745419399) (lf 7379562406379015110684) (lf 11745419399) (lf 11745419399)) (node (lf 1663051) (lf 1004393986301149204) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 7231754255613330292744) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731940489) (lf 878297594512916496) (lf 8707709977384637136946) (lf 9731940489)) (node (lf 63225610018867) (lf 13825065012) (lf 63225610018867) (lf 63225610018867)) (node (lf 63228026183699) (lf 122610311200804) (lf 63228026183699) (lf 63228026183699)) (node (lf 1693423836756623464) (lf 8707854069482969071624) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 31337759301653) (lf 13423108168) (lf 1062968272469459012) (lf 31337759301653)) (node (lf 94905178124558541550600218) (lf 927851480038883400) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956382669815962) (lf 909832140035276850) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056431) (lf 8560235083095773691916) (lf 2056431) (lf 2056431)))) (node (node (node (lf 872488965) (lf 3195187) (lf 846770192460890148) (lf 872488965)) (node (lf 86441664369572614215221262) (lf 864774695634239512) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15369576645) (lf 860268902083624972) (lf 15369576645) (lf 15369576645)) (node (lf 13282160193960349040712) (lf 1044943972181205062) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11476770955) (lf 3244381) (lf 8707709970787567370278) (lf 11476770955)) (node (lf 58827831894059) (lf 119857237147676) (lf 58827831894059) (lf 58827831894059)) (node (lf 1663173) (lf 1004410478975811604) (lf 1663173) (lf 1663173)) (node (lf 16175194349) (lf 74770549080072) (lf 16175194349) (lf 16175194349))) (node (node (lf 10403094675) (lf 878301993364799516) (lf 945863679390810168) (lf 10403094675)) (node (lf 33538930286643) (lf 7379562420672666271798) (lf 33538930286643) (lf 33538930286643)) (node (lf 51132995510293) (lf 882796792805621798) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255332411) (lf 846753699786424332) (lf 8255332411) (lf 8255332411))) (node (node (lf 972861642219094152) (lf 14362632278) (lf 8560280157574954451026) (lf 972861642219094152)) (node (lf 35738222026805) (lf 131955220676686) (lf 35738222026805) (lf 35738222026805)) (node (lf 1826911) (lf 122608700391480) (lf 1826911) (lf 1826911)) (node (lf 17249050865) (lf 1044916484390027284) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 882786900221427845) (lf 3350935) (lf 103358120001572) (lf 882786900221427845)) (node (lf 2214830105) (lf 105563317338136) (lf 2214830105) (lf 2214830105)) (node (lf 118211393151111) (lf 122604942196748) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925227) (lf 118761349333055) (lf 1925227) (lf 1925227))) (node (node (lf 10537279629) (lf 3342701) (lf 891806189405798442) (lf 10537279629)) (node (lf 7315218445) (lf 109962840309806) (lf 7315218445) (lf 7315218445)) (node (lf 1062970471896088716) (lf 1044916484390510612) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 2056435) (lf 8707628889501600137224) (lf 2056435) (lf 2056435))) (node (node (lf 83417800140907063963435012) (lf 102265520603188) (lf 120960775323704) (lf 83417800140907063963435012)) (node (lf 65424633258023) (lf 138550679928886) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061571270) (lf 1062954526560845862) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672121417788) (lf 7748398199865981878284) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698111115) (lf 7084234350616960499728) (lf 14698111115) (lf 14698111115)) (node (lf 4094074909) (lf 138555109113976) (lf 4094074909) (lf 4094074909)) (node (lf 106994141370981130044981282) (lf 129757338239032) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211529) (lf 7305712375291212873748) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7305658333200028598407) (lf 3227975) (lf 945863679390810148) (lf 7305658333200028598407)) (node (lf 352291) (lf 9298275989428408090648) (lf 352291) (lf 352291)) (node (lf 15638012103) (lf 118760074739724) (lf 15638012103) (lf 15638012103)) (node (lf 7584194667) (lf 129756869156972) (lf 7584194667) (lf 7584194667))) (node (node (lf 11745222791) (lf 3187075) (lf 972886382572257322) (lf 11745222791)) (node (lf 16040452263) (lf 864793387331960884) (lf 16040452263) (lf 16040452263)) (node (lf 1695889) (lf 107764957872164) (lf 1695889) (lf 1695889)) (node (lf 2023543) (lf 8117414143935113560072) (lf 2023543) (lf 2023543))) (node (node (lf 5838675991) (lf 1080971125167358006) (lf 8117513251714218213436) (lf 5838675991)) (node (lf 35737953558553) (lf 7600959383852160712768) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398278219) (lf 990896932791222314) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056887) (lf 1044912086343680012) (lf 1056887) (lf 1056887))) (node (node (lf 103914386186389) (lf 100065222246416) (lf 103914386186389) (lf 103914386186389)) (node (lf 516155) (lf 860278797419986952) (lf 516155) (lf 516155)) (node (lf 1876069) (lf 1062954528037240892) (lf 1876069) (lf 1876069)) (node (lf 3490073) (lf 7453331363877431509012) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 1044953870738718740) (lf 1597573)) (node (lf 8117414157133615890572) (lf 702645108243398680) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 614467) (lf 1004418174752014344) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 1062957271447494724) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490069641) (lf 3342675) (lf 1062977062656868388) (lf 13490069641)) (node (lf 15503515783) (lf 9298023790048298139676) (lf 15503515783) (lf 15503515783)) (node (lf 12175256455500754599946) (lf 860285395295158292) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911023) (lf 8559919828922833928200) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715081) (lf 900809545336029200) (lf 1044953872751984690) (lf 10805715081)) (node (lf 92487031319406406334308386) (lf 131948912214068) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 102158438020455122562727954) (lf 129749620351012) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1693423836756508728) (lf 6567707499954620760076) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 10330428900450345598996) (lf 13825761358) (lf 972892981521170502) (lf 10330428900450345598996)) (node (lf 103916399583387) (lf 13422461000) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605853) (lf 122610043469874) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023647) (lf 8707854071681992327180) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 945849385739436068) (lf 1409392645)) (node (lf 1564833) (lf 1116976278525083672) (lf 1564833) (lf 1564833)) (node (lf 56630687948871) (lf 76972189581324) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803303) (lf 1062972120894373958) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476885643) (lf 3162467) (lf 972892979373686822) (lf 11476885643)) (node (lf 129204361715851) (lf 819750793317351470) (lf 129204361715851) (lf 129204361715851)) (node (lf 15906463941) (lf 909832138022010900) (lf 15906463941) (lf 15906463941)) (node (lf 16175177961) (lf 118756382900232) (lf 16175177961) (lf 16175177961))) (node (node (lf 14161207443) (lf 89620667334684) (lf 1062957271447273528) (lf 14161207443)) (node (lf 33538661834773) (lf 8855301946572114755638) (lf 33538661834773) (lf 33538661834773)) (node (lf 47834326425623) (lf 1004413778718703654) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599003) (lf 945832893064970252) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959660571) (lf 14631329882) (lf 3959660571) (lf 3959660571)) (node (lf 4094124085) (lf 14630469716) (lf 4094124085) (lf 4094124085)) (node (lf 1827035) (lf 115455096930360) (lf 1827035) (lf 1827035)) (node (lf 17248952513) (lf 6567806583544469602324) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2617319431) (lf 3473729) (lf 120952453529636) (lf 2617319431)) (node (lf 4362346521) (lf 900803493995544600) (lf 4362346521) (lf 4362346521)) (node (lf 8486466154191170060422) (lf 882810539720867852) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 109412288176133265261412394) (lf 1004423677276291154) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1140973579) (lf 3441009) (lf 1062942977796014122) (lf 1140973579)) (node (lf 7315365901) (lf 117659421818926) (lf 7315365901) (lf 7315365901)) (node (lf 12322920488879339945998) (lf 1062972117538930708) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880243) (lf 846751500763332616) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321931657363) (lf 119852807651363) (lf 1062970465587003448) (lf 86321931657363)) (node (lf 100617327796375) (lf 105565599039546) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 122606955462698) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599005) (lf 8707628891700623392780) (lf 16980599005) (lf 16980599005))) (node (node (lf 51129237069845) (lf 6715317483540607893520) (lf 51129237069845) (lf 51129237069845)) (node (lf 106115557187741) (lf 107764958093380) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876163) (lf 891816086688284732) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 8707664924895688933396) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13745036271621) (lf 3490121) (lf 1062957271447273508) (lf 13745036271621)) (node (lf 1466531) (lf 864776894657495068) (lf 1466531) (lf 1466531)) (node (lf 128106595147913) (lf 990868890211549196) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091627) (lf 1044956066809110620) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1187857) (lf 3416479) (lf 1062968270724628522) (lf 1187857)) (node (lf 131403384971407) (lf 900825483422728244) (lf 131403384971407) (lf 131403384971407)) (node (lf 1974473) (lf 108858027065380) (lf 1974473) (lf 1974473)) (node (lf 7986667575) (lf 972885280778911752) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893331) (lf 102265520816186) (lf 8560280145480326545468) (lf 10268893331)) (node (lf 66524816023605) (lf 113262583201856) (lf 66524816023605) (lf 66524816023605)) (node (lf 104576584825608357357961242) (lf 1044957720505810986) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007727) (lf 972880883000770572) (lf 1007727) (lf 1007727))) (node (node (lf 121508719730843) (lf 102264245534736) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564859) (lf 765686709819359240) (lf 1564859) (lf 1564859)) (node (lf 7315693637) (lf 891820484734795844) (lf 7315693637) (lf 7315693637)) (node (lf 3473693) (lf 8707709960891962720276) (lf 3473693) (lf 3473693)))))))
set_option maxRecDepth 524288 in
private def p35927 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a3646487db91761f6a907c269037120a69078828a517038c176528984ca0f8c2d9928487630ffc1d8528787fe1d041d85285839a086a941c67101860b22940c7a90ea949fe2fd8638a4f71a7c34d85f4885f106c2175195a4f646542349186a4fb474c24a527b88d6119c8d25279942e033455d52779ee6066c7944b0788d617ec2194af589ca12d251fca43147e2c1c575838315e92c1e1bb837b160d28fe5218a3f14660de451b52758f2a1e2c3975273830a156a938c3ff0dae1b6c1d9526f808649a2936c239048606ca935c3ff0dae1b6c1d652698bfe10d2437c8bb10dd1fc611c824303711b1e45d87f08d731b1c35c87a6a4cf182c3b786eca4cb1dc4377526390e21fce42b87f28e9b178c2f2874ca4c305540f6525f8f721dca92ec68d07f6038c175525b91fa23fc46e52598d1a19e435652578f5a102a92ad2410f6a1e9a41ac4250b86170423041bb91ee20d20dbc1b7047606ea929c1450a5d0d6e1fc835aa4a31f5c434524f807a10c2926c42500de03ec230432b8066477c195836aa49717048f0803303920952924c90b10511fee47f87faa48f09ac922c1850371490e907888ca4831cf439d85f4a47f19a4351523d8456042291dc73f0b621dca91cc051001200ca91bc18304d606e291ac739038a0e52919c6930f4d48c62df83ff0e961e9a917c6e5028a0cc210fc6d50bea1c0c378421d843a08e410f522d8bfa0a12915c61b00c61122914c269091a06e2913c085244b204c3ebc8f90fad488e09c922180a208340b547c58f8a181c8ac521f8e821e9a90ec87310cd486e2ef85d908f2117290cc26b0369485e13181b4a423036c0fa820104a9482e0338065002e20741cf825491a323a4468481d840e045406d47d185a243623e2c5f70c1e417489c841b00921f1440e88190fa221bc218488184c609ac1f3481da41641743079139009209cc305915b0bee17842ef85db1b86371c16e82d105b63dcc86c912d058e0b24178839922120a141a08feb00a2083440e80db23ba09a408b81b88f8b482c82e860f22720124139860b22b617dc2f085df0bb61764231846508d622048a18ee71fd601ac22e84e3229219643e282d121b20a1416d8341059244b41cc91088f8b20643e8886f20ba183c89c8049083617dc3e28feb0862220630791390c0e45642f085df0bb2370c6e3846308ca11ac8a18ee700d6117402684eb006600240d4811f01451f1640c87d110de20443e2888120ba183c89c80490836181c8ac85f70bbe17649089149086a10c429b846308ca11ac8ab91431dce01ac22e84d9094202ac2668f72a423183c89c92170a6e484290bd05d0c1e44e4024841b0c0e45642fb85df0bb210cc231846508d6450c77384e300d6117290ac711031e0daa902c0b52409482e305905d2416456a909c88111ee219a908c4b922ad482e16882dd21b202dc7b9520785ba3dca902c021003202cc08c80a3240306a40d18254a3f71c440c7855aa3f3205c3f7c8d90fdd47b639087270f4d41d638e902d8fee22f4479416d8e7e164a0b3c16d0036059a79ec0b701b52226392872d0f4d21d621184870871209e05b82ef058d20760b180290012046c06d4009826e04d412a4007800e00242648009007a00ec9024081a40e2072004c03d007600dc8f6400781c6020407280ff01ba3cf400384c90011208e2e186a109e1207e16a90428f9340f416a9068801300f401d8039006a00240018cfb19ee3eb425e90750cb2128444188890f921f4440f8875104e482c900902d20e609ec21280750c5a474c8fc81f50402034c4114007899200f401d907d242200ec01e84bd20ea47ec44187c9103e00e47d6800700020a341a69059069e41348e8c27f23a14846154902ca3f7002400191fa9047478412a47d58faa208a8f3c82110f722ec43d4f3d8102039401e803b006e00d400480030002479c79c84230c1e3cf2907c90b11b5483647b888090e71f14439520b800e000430c8290a41321cc903c8f71189209647b8824a40b133c83f51f9a40a00f401d80391f5a33dc67d8035000e000c83280db23f200a405a82b902c60e340c283e708220952902c2d523f1480e014816a9e7b10e425b846f1e7a3cec32c84a10c2e111c8fe88829137061412a47cd8f9a226a900c009000247fe30b8446918f1f2446351fd8f9221d28fdc659094147e606d80b7099240e28fbc88511d222628fac4230871479e01e803b006e00d48f38f391e8a47ce2118483087147c644088f7119d47be47c881ea3db3ce42638f46a3d704e40b551e98fa222228f3cf390c123d128f2c8f7103941d62649074a3c704ec0b547e791c61f9a8f0c189031a00ca8efc18b030e00ca8eec18102fe00ca8edc73f039e164a5a0c0e3021508ce119822b0e6a0e5c3ab8a4d9096242c47d440d87ea103237ac0bb05e20b2a04ac13906610236046809500651bbe37a85dd0ddd290e5268b4107020dd45214b41949a2d041b98a5a949b0dfc1b8837d1499476613d82fb0585475e1df8b5ca3ab44e4298914ea3a7117c2798460a3a304e436d8330a39f08ec121821aa39b098c0c181b8a39708f4122821aa39311942358f04a38f09ec2f28329054947163c9878b039a0eba8e1c06d00e209528e0c05102d546fe8df91c1006e00ec78d51c1a37e3a8c0208e8ca37f00e401f80451d1d) (ReplayFast.packedGroup 6 0x92c0d8530fa3be0db2986c0ed09c14c2e12c80cd01c61a343d593098cf23df2983c74b0b2d4c1607284e108d21aba981c0e32603103496d8108a5ff4b7c97ed2b50d594bee0ec8594900f1fec40352f98eae200e4018906a5ef071439c8396a5eb3d6416e90fe8fff07bc3ff8108a5e70c9c1b352f183060db291ed23d03dd4bbe96d840ca5db1eb420652eb839e1652974c62d08bd4b9e2538594a51f1cd447c868d0566236c924884b251e0ae2119c7350eae08cc47d92e5a4920ae2971c4a725c307643a585948d63053c0f646ab8d621de435552df84b64b763d9840ca5b71fa443052d9919a1aba96bc73f0b294b56345843d09c14ad643188e6a5471f0c43352958fee2182947c22b072d4a2e284857e8fd71fac0855269911a1f8292cc69105d9495e08687ff8fce1ffa927c7cd10d948ce399857ea45b496c3ab5229849606e2908c01b2521482e0bb819ea3ff01940338254a3a708dc45f4f7d82121ab43f5c7eb11cd2c1e072810a95eb051437283329223005c011816a921f09fc951430188060c02486c0512421242e2138f7c9213109c57a432b88020caa47fc021241523f6234928e813b027491448f98f56496247bc5b9252923be01e8b0691d31cf491948e384f64ad2470c3fb251523661fa9256917b106c93448bb8836493a413c41d23fd2076139922c881f012c40e431d84fa209a13cc27906390bae1fa840e85730fec175427784ee0ae2252c41f094922c61308b40888710742214449883a11221aec3f906b90a4e13a8292851f09d4147429184ea0a42146c27505190bb61fd82ec85cf0fec17344a1883e1282174c3fb05d10a161398284864b09e4192432384f20c8a18fc279063d102e1fa840a88130fd4204440787ea101a432c42523a510c620d8430885b106c2164435883610d228ec4210a39111620e8444888f1074223444b883a112a28cc4210a31148621085208a37108428d44df8b7a137a402c8651009218e432886290ab219442a483390ca20ca3f5c8650fd508de45e8236900322f44004891917a224243fc8bd11611fa645e87e890af22f443f47f7917a1fda00ac8570029206e42b881a8fbb215c3ee483b90ae20ea3e7c8bb0f9d1f7e45d87de913b22ec44e48cd91c62382417c8e3105d228647788a0907b23bc41e48a791de229a461c8ff11f922be47f88ae909b23fc426480f9216203a3e9c90b0fa522b648588ac9147242c451488d92162232425c90b109520fe485883e9173236445c484991b221220e3c8e9038d22de47488b6910b23a4442484791f2211a2ebc8f70bad1f0e47b87c2912b23dc44a478992221e22460c90d0f1122fe4878788901f24243c4465f919a197a2ebc8bf0bad203646185d6901723042eb4237901a08da404c80b046d201640782368ff3202411b47d3900a08da0e3c7f9038d00563e980148f9f1f3c00a47cb8f9600523e3c7c700291f0e3e18014a5a7138c25a439587ee0e521cbc3f7072d15fe2dc857e8a8316ec2a045438b76150a270c5bd09c1127e20f849e8947107c251449d883e127228fc4210a3d4b0e13e92c2a0f70ffc83d4439884610e20b6c5bf02d94a4e1fe9292a4e71704939529987fe4a62944c0d725114aa621492a8a4a71b94929521b80d6486a91ac3f7246948ae20e922a90eb182443a51db8b62476a181c403060513c62e184f0858709f416142c784fa0b1a162c27d0589163e2df858e896b109c25a409584fe02521b4c40106d10db6200836c86df10041b745278852149a1d9c3ff07650eb61ff83ac87570ffc1d542a584f60a92164c27d0591476605d91d88deb09f437a432d84fe0cb2198c27f066114be214852e8a5310a4294445f884a117a2afc5c10abd15762e0855c8ab717042ad436788020d9a1b5c40106d50cd613f8334865f09fc197433384fe0cca165c27d05951186212846088bb109422e4459884a116222dc42508b514b6214852c8aaf17042ab45598b82156220bc3fd082d165e2df85968b2716fc2c945918b7e16422cac5bf0b294afe21292bea54310a4950528384fa4a0a8fdc5c123f548be13f922ea42b100490a52d18422059a3fac8ef0fe94b3e11581ea900f201c11b52cd83ee0952965c04708654b262f286eca58f2114454c8bd115121064778840a58b073410a52c385e202ec16352c180d201d424a43018f4e0c0412a52bf80ea18b423040f781ee03cc0194433883610ca95ec4010e0e060c1b5452b885214aa95dc1bf03d9200e4328802a52b071439c85090afd41ee3a083aca0ef4a5483b8fad0a6641ea21cc04f08714ae62e08568a56f1a5434985f49d3b10040c1836691db23bc4764e8da56e3a740f381e91d193a7675781e31d394ade7538e9503ca3bda95ac2ef05894ace20d804702b6498c219452b8dca14aa228c5c10e1a11442ae452b828a14aa7bec49509c611827bdcf7d1e4614d47bd52b180a23cf21d7c3ff075d4abe11c824303614ab6120824f03614aae94e826304860862954c13b0a594a9e846853120f14a962e0856ca5470cd401982bb03aa0ec2950c5bf0b82149a94fc62b0c4e1e9a190c27906414a7613181b0a53710a409d852aa2ef14d48bb52998e820eba94bcf0f0a663c3294ad08f1f6214c47da508f8a6e14d484752338f6e48ca949c7b9082d4a46214852aa51f185c0308639010e)) (q (ReplayFast.packedGroup 6 0x2ff2a29c469103221bc45d54518076185c234806108060ff443888690fba231c042863701fe1a94188544f87fe0ff440e82cf06820cf46448cdb19c237daa26c3ff080619c406182caa8970aa424554498cba1282a23c7c310220a1299fc5fd267e2072a22c9d506f2275aa21c2c31ab951061628d5c992b04ac1a08c94a87f227440c543d8802100ca1dc62d00ea0a92a1cc045068e066c64a54378bc600841525361a6c207b2a1ac7150ae550ce30b8442a8631514a17c06b08bd50b6058865d094550ae366851ea853084c1f654278c1e121421c542584260ffc1fe94238ee20fb2a10c8310fd2042aa0fc6d90dd550761ff8401283705143728334a833015443a541797260dec59f541588060ff4a08c6c9062150261ff84031a6934b61ff8403265d338610683e68917122c6704d2987fe0ff41f3448ba81e34a424583391a59501e3b786ee9aaf083c8e04d518eda1bba6a6c6d90eda1bca6a3c3ff07fa0fa269ac0b7058532560ad91f910392b06234861700c21122245c48b158234d464a82af014235063078438992b093411f8c950142121c0dc4d3b808a056c698d1f905093256304824d047e501a5eec737055d2b062458193049a08fc3018049050a206440986c7118e2b0464a81b503625024050808f02b614dc29a8d4d1a821b645ee87150aca1cac2938d51188634ec22f85d90b5a1bca621c4650c2e49fa5eecac1192a0124301828510321b1c24581932812056c29b8d4d02ae499469881e3099a310a57bc40307fa0c42560c0490c060a1440881bb091634b4a078d2907fa351c9d8872b0c0e2ca437886ef0d9a1b646a0813306420de458085311a9a49943b68d3105b6355a51ac545253528ce310845e90130ab4397448b9a5a10041fe8a3f09161cac6a346cf827605a2245c40107fa34b451f848b0e2a503c69487930f42354439782af0bfa20744088819102606ec36388c728221b3c64a47378c1e122624484388d9f502403c840107fa28fc38a8bdd07fe0fcc20181210d9e28dc5198a351456274c0ab835101c6098408581bf10111b3e1ff83f30802100c0cb819915820ddc5748abf064227a42e687370d9e038c08586350fc21a343d9880e95830ffc1f9840307fa2b0457b89eb01c6042c3f092490fa60e441735411809a05a40118bf71a6a5044a09c12101455046231847d24fe185c69d4bf7809a183c24491f489171e4c3d08035007601245fb8d350c1e47d424584890e5d503e1ff8401281b1b6c197540b8ede0fa2a04c3ff08020494095832d1a51501e8fa940700aa06c2a03c6090871501636c92a8a8071a34356540187ee1cd440748d9877a05f437f831506e20d6c46c883f10b14ffe3d9930184c24c029feca8116260f2457c53458dc64d129fdc7350ead4d1e0769346a7f308ac08553f781ae099410d53f5810e489414253f380be00f40439251085d4fc60ec874b0b254fbe07780f100654fb696d82eaa7d706fc9f4c73507294f9e37f817d06b94cce1ee82b326654f96420884e9183213446052f987924be29f1c68b0d5948e605b827d24712cce2cf859d17892cbe597863316654f861bd81750df60d729efc6790eb54f760c7855ea7b71be438c53d9839208529ebc143027e09529eac21b250a072c16453d3809a05929e8c3ff039a09529e7c1cd07614f360e784ad0b294f2e0419358a6a7471c9a953c9852a0c0a9c6c17d27194f1e1dc92f785664bda9e2c655055d4f0e1018008a78301540b453bf872e10349dec84d10b54eee05b93b6a7734de421853b78cce0b1a9a8c3e326a14c7e2d6931ea76b073494c53b38db61bc29d8c1ad055d4ebe130925d0f66492442c82eaa4c307042ce9260a75b1ce49c0523d84b21fa4400923ca757202408453a98096036a92bd25703d54e7e9cf81d306594e9e02f8292a74b020c0d0539fa45e4e7c19753a38cde0b229d0c7330ead4e7e3718592a73b0134051539b830e0d9a9ccc0e30fd623e29cbc31524694e5647286aca727063c2ae5391830a15729aec25d26b908ce1598232a7030acc92e9381072d4e3e159925ca71b1bfc1ad538b895e4e260eb8594a70f008c0b153858f56096433c9323819a3df2447d323111d4e0e40181eea703213441552f9837e1cd497c81eea6ff200c3aa537d80a2036a9bdc8850f954de631c9377918e21a29bac04d23fe00ca9b9c7f510ba0baa9b8c62908bd4b9e39f92e6a6df060c0da536d835a059a9b5c5db0bd61bc297dc2c7058619c497d5369a45a23e29b3c2b107614d9630386f0a6c710340f79361900221829afd31708654d7634580e51ef902360e481cb01194d6e0e481cb00654d660ba81a0a6af073c10d53558db24a6a9a9c35f066120263f38808a6a30734943534f89ae4d3630786f0a6971e343ca8772a6931c243d353478d22137a9a2c6df0f4d4d0e34882b8a683099c942533f8c72231c409533d8cde0b2a99dc74907614ce6071868d1ef94bb61ea92eca4d349a4084533781c6042299ac79d06054cce0df8735072d4cc691783aea65f199c162532d8c1e47d244dc5c111354cae3d6840d0eae4ca6461885aa64f05840af8032a64b0acc1cb5323914e150a990c08302154c7e39f81cf25cd4c7634692fea637033498a52ff8f664bfa98cc7f50fc94c5e40d8870a62b038c159810924ba4c4e92487e0a623) (q (ReplayFast.packedGroup 6 0xa2c5f58ca50a6e14c466a8cc3182a3322652c28b17d6329429a94251cfa39747368c158c0e1b6439586f097d730545f58ca5a84a333a5f5c3f30c32180c024840307fa14c46618cc9194a0d3c19c828510224794149939500b2018c5f58cb91933045c23e854508b6309627a8310982b180c0248341025614dc1428811103247943638d2903ba084c0ab8e6d03260fcc30c8dc9272a0d3c6128293009601640318e2f022e11f40514b3184b64d8a145d4090c0601241458d5d19320d0460a4289856a0a22564c60300923052145c3ff07fa0a2c56482d107d21dbc66d4ac981620fcc20182d1197e0d040958ac9158a0a263018049083609d4144944695930ffc200840316620acc5644cbf87fe0ff4a058daa85170a2c6cb8cbf068204ac69882d11ca134c6301804907fe0ff43b78d3085170b442618cdb1b56180c0248341050a106c1454d3187da0774656cd3102b92f7e0998bde85170a2c4084bdf8da6147a1c7caeb281e0e3c6ec8c5917be50246b04bdf97be0b446fb4bdf8092180c6c48cad06820a14408841b17be358414585350a6e379c6a68dee9aef1db418dc60b0de50a2e1f9827507fe10042018aef15f62b1418d828a871f2baca07823f048e0e3c6268215067a0fcca46834f18a52ba616682db189234b4644438f95d6503c1c782cd15d135be1a7838895d350246b1438f87fe2ba46b78c9f067a2bec1c794289adf0ffc1fe834915f60ee45804ae995d2327c29b84cd1b412ba61f983ff08020ff419e82cd285214d429b8d6f069e2ba26b7cd6f05b6374a6b7cbdf1ade35dc6a6c60b1a9950a6a048c9891eb218c47a4aeba81e33dc5758cee9a271c5431c480d864620ec4064b358f621c6447a886305d52cb62bb8b1a95d730f4a408b2d15d60ffc1fe8b35191e14dca144b3587fe0ff410683ec965b2bac67583f3069e0ffc20083fd19e65024673838f165a0f4c59a4aeb99d6344c679833707e60d3c1ff840107fa2ba657483b915d5344ea4b8d0707fe0ff4a458d132933084c1f3548b8a6e323c028948aa92f14c43b88d12a91f176ca33548d87fe10041fe8ae915d60eec53e548b841a478aa43c5770a3d52066758c3d2902323ca4383ff07fa0cdc6708cf2a90f0fcc1a7840115dd520667583f3069e100419d8aee8fab1f5443854778f861fb2a14d4291a2551c623b8654a8c7066c23592b2a8b701241a38c15982a0a12a2bc60528ed0ade20183fd0d7e0c42145c28b056e175aa26c3f328830a1c157543d8d921952a0ec05f010d4e561f98631050e01e41574e358036008ca094d7b8a6a10d260ac819180721bc21a4bdf87fe100c33394568917047457b43f38916516c1f98c1509163134267944087e73054a3883f317be5134a4082cf1ab92f7e60a848b28b6365a1f9d471182a0fcca4082dd1b550fce055841f290e51c4601803b00f230546bd85fd04e6122ca1e83f30cea518c40e88111032204c43987db10de231c71a8d8d1bfa2f7ca47948b283a185c224844728d61f0c04286370c72381c0bc868b09ba097409887af046e4e52a43d471182a131c26494811b560b746265481a8b6122a601c48b28b6300aa2ac5770945300e60a8c0309155146234946a982b3054a38848b28e65144a2a82cf05ba131c6c05455891651cca388c4905a2131c644545189923052a27c085251a18da60ac48b182a513ca40848b28e651c41679454a89f51c460a848b28e6512c6bd85fd289e38d2a25cc5f059e358a60ac48b054e305298bd31710393056a259487091651cca388d7b0bfa50f460a8431289e2ff416884cf1861513e438881b091651cca2594711af617f4a1e9451103a35a4a3182d1289d521e245947328e2358c16884cf1c3952061538be4a897122c1539471007601040248c0f09922f926bdd44b290235ec2678e869af751c4a25848b05a235eaa40d44b190651c4a25848b059e35eea398d7a9c6b51c401d8e35086151c624582a728e2521c5f88037187951c6a3894872902525aa43d48d290e525e2648cf6a92b3124a268c6aa92712048fa54918c2e18daa46d48d187a3484a4882d719cd5246a39848a80d301a4a36548f981e01846fe548da90e131c67b548b981e11a46fe5489802e47d2a43d44b1a3217ec245943d054e30542188869118e21c43ee886710e633f45f880610c2e310ca3584490e2a064c29d856d1a1938d6a25848b287a11ac2338e34a90b1b649485483850a4c5c2185481809200f45f8547f966e0dec5bd547d8e561952a3dd251086551e601e843324a20212a3bc6bd0ca951d601e887110d21f74463808706f649fa60ac46508d63052a39c3ff0802100ca1bc2c5286e0b0a70bce170bfa17ec67b4e179c2e180c68c5471854e122aa37c11928db01340d6848f014540b6816819ea8c30124a308284a8d7018404353f5808a066c9fa54678bd61bb2a31d45b28c633aca338cee9a8f1dbc6a3546787fe0ff419b940b19e5518ea31833d0672519c6a38daea8d3005c0118168a8cf1dbc6d754658ede1bcaa31d45b07fe0ff46968d5d059a502c6c454619026231c621545fa6be0a12a2ed4530509510e030819b010d51061ff840328b633ac6d594430bc60b44a204c03854e300aa21c3ff0802100c152802105a2510aa2dc3ff0802100c197832d0bca516601182a4a8af02dc1655455854e) (ReplayFast.packedGroup 6 0x47d423184c7090212142378e471c5e107c0558e711cb639d473d8c231c5a196401b80610c2e333c6f7888b10ee11242868e63002937be4428dee9ceb16fc736c577177d398e1398d109c9f0bbc1524e1b9982334c7178cc70aee16fc70d8bbe9c73337c16e8c929c3738bc6638531196e3334703c60f09124ab46d44dfd8aee2f7a6fac139066537be32c8ccf05ba342a6e8c6670c161dbc66cc6c50d0d321e43688b90b4a168c12b875109b514a673a85291bfa386a294ce2f1cc616fc2948def0a6233647408c871bea34763b88e06990f347464382db1d15321e68e8e2f1cc614a42988e811bde336426a921f190d14a66e88529009234726e8c6031a3914a673684330a52219a223c0630c36111a294c5c10a5237447178e630842093c3cf85bf0b862efc5de8bb1134e14542898e4f1c724afc1b68b4f06e62c72727c5bf0b86110421f87c30bae029424d8657096a393a736c52903261704231856b1ce937f629481931b531704240856a9aff484c45e45298a5234725a6c65911321f34442886d0946000c45e45299cfa33649748e1b0a523a047368e630a6237f47278577169a196402488bd10ce483444a84a317be02c46d48d7f0db604e4199839905b637d273ed2e91c3614a47408e6d1cc614c45a68047025a22f443887f302b634741a38dd09cdb14a47408b4d25d2386c2e085bf0852494c6d48e1719b2011c29b812b117a21c43f9815b0682347229ec06b106914a65a692e91c3616fc2668c871cda16d42948def1cfa3362294c5bf1cda16d40ee92e91c3613346438043169a170445e88710fe60b7c6fa821119b214f40ac8e63024a14a2736c4cd190e1dc47368b4ca5d3183c9748e7509124ab46aac60f185f0154a494b4d969a321c2678e8a969b3a2c6fe8e4f25d2093c2e0879f0b7e170c30584cb1d02131c70d80431c5e398c2bb94250a62336473a81ad1ba230bca1484671c724afc6aa836d23a22d341a78da8a85338bc73185bf085e2e744338567112a4ecc5ef8da8a84b031c12082490b7e05240f282170aee14cc55754238bca0cc2a05c5bf177d303e6078870a80f16fc2e193dd818619c425a526f827214fe36d83328a7b00fc09684210a6a394493744dd8ee216d226dc53f0a7a137426d91d281d7008406d40e781ce03ac3e1539587320fa29b1c5c10b7e38329aec39907cd4d0e09c8168a5d328ec6e892e91a3a0d0c1a383391bea33646d4820d0db604e4643833307320b3c6bf53298db61bca974cd1d1ba20d1c0b38cd8a5b303b49a152638d06141290fc5bf05ba0b647458df50eda381a73ec2111cdb0b7c6fa4e5d88fa36aa6fec4bd0976321c6fe8e8a9ca3498c0ac4dfd85ba34726f7c5351c5e398a6f3c7b30d1609846e4cdb305d5230639c88c1272d36ce96c885e9b434ca43aa48cb919631ea6a8c8710fba379ca3548cb990e36cc2fd8dfd18ba232c61d80471ca210cc43488c71b421c540238e51086621c43f9860b0dde1bc43b686d90db6320463a8c5103ce04b419f815c9197321c6e48e1718ea36cc2fd8e5d1bde1f7443888cb0866368429887151aa2320272ecdb30bf617042b687151b42232443784309c2f17042df8e169ca314d463a8e2f8db24a8270bc13b0a51383621492529c0f08442da4dfd9b9236cc2fd843110d2231c6d08715280d379e43488c710e21f7443388730c2e31c4030863726ba0212634cde718d137be2e085c3032606b45f4946b010e31a402f8de7a57e311a6e4c049188136ce2e085c308c611ac2328be918d236ae035845a9b4317ec2e085c3188631a495f8c470c3218e4231846b08b601ac5f44d978e9607641d84d8d80ea4ba26c4c7bb0e5d35763db921e9a9b17ec28286a5085a34c69bb86369a534f5c9484cd580c60a42667c0ab28a933261678ed69987174c28f4cbf8c42117244ec5eb059120e644e883899731cfc2c7413185de4eda053c4210262029c3e14cb38ae632943dd87a6994b15cc382856a993f186402f829099330e641994c7d815631aa638c61708d201842234c6b8cb21282632c469234d313630c93a69893185c2348638986f47bc3e34c0f8fe6056a596c71127b92ba6020803b1d2d0a2662682890672314a3cdd24f08690a265748c59181e31f4301804907e61e6ca4a828918e21b6463b8a3518a631941a7861b00c60a1414991ef10250a26298813305111e6e63e879b048e125c2ca940518e214c45964c0f87fe0ff41089422871f180c15bc04905090ad63d8840b11ea1c62145caeb281e0ffc1fe838f0516363462f8cb3008a0d040958e0d056a303c40882850c02385c70e876f056e035c1f64c0f87e6100c1fe91e503760c842e686d30526381c02c805f00c6303c64c8dfc97cb06ec40842b5a81e36341f9834f1b650a2e1c78aeb281e0fcc02486030516313461b834102560ad46248c53069e0a1440891e503760c842e686cd0da60a4c638805900be018c5f28c6518ee0ffc201847d0a8a117c94885e300520b2a15ac12b06820ad41444beb8fa62162144c3f307fe10042018aef15f60a2456242b582560d0430180490a6a14dc6388c7d18ee1b6462983f3069e0a1440891e50376483419082790ba617341478293056a016402f806317ca319423e854508b6149c26c85750b021294635428b87fe0ff41458beb193e14dca4c8da097d7)))) (q (q (ReplayFast.packedGroup 6 0x1f3495f836d0c2b474469545798c2e1864a2a807902924ab40cd86170c32143430a85791c5e066429a8a688c2b185c30c86110c2a51543e688358292381a3e6c0e70c2e18643188015051e31a45578339068636549118de08c2b17042e1847108b1173e6f092bf1a650d4643588d10cf9039e30b861901ce14320cbcd95257e34aa073c6190c2e51542e2835126c6039c60c819702924ab40cc85cf1b5215e22e7c12d0a6a518a0ccc5c10b86351495f8e28832f186430b945501ce30641a885c50f321e443188015051e31a45578bf702724744028803b03260d340b58285041a083c40b884907121c543778c3b0ee5056e2e08149255a15b2073c15b06a2185c4d187cd0c32515439b857926c6185c32f8e2917f620d40968be10c2a17142e685cf0ba216dc64a846308664acc43388710332065c44a87f30a3e14740ae8543038222ac40280e70b862c5264ac5c10ad5056e1a893630c2e197c71489a30f9a2fec41a812d0b8a064c0ad87ef10da1cdc21a857897f714d439b8578934706b45fb435193461f341a88835808a2aba1a8caaf13461f3430c861728aa171430885c10b860a1440c87db06a24afc32f8bfb033620d21a8c6190c2e51542e282851026231c40b884910321f6c36388110376268c64a87cd0b9a17042db8be11b2a04ac191832106a2519460c819b02ae4a942b581bf0e2a118c31e838b01124fd43d983bb04b603845f5840ca8cb186430b945f854e34f264ac7cd0c2e064c956865f1b2a2abc64a8e2f0e6e38a429a85789347093c3cf836b0c32185c2e286110c62052400a8aaf18d22fdc0c981ad183200ec14288190fb620d469e89a328be11aca32545f8b86021c044805901fe0a9418485049347186430b86110c6205245578193035a306401d88351a7a00546348463010e016415282ef1ad60b4426789a2906b17042e18459106a118c02c8086983317042e18c19257e2fea5fbc6190c2e18c40a48aaf002a31a42e0856b28be012401d857908e22fdc60c545f88c61714142881910de517ca32c4c90af1517e2e28430a8ab17042e18dbb257e34ba634c5c10b8631a2a23c04928bd020631c808105212abe2e085c3155d50a605b82c6a817182ca3252e99c2e370419c83431b36488c6f44e398b82170c6d54e058a62384264bcc9706720d0c6c54c979b620cf46c3487d8fba21f261dc015099e38e2465c0492905202e4658c62851f005461d828f099e337a32dc04908610a3e00a8c3b0a520a3c40592e90c1e32da147c65b0a52324c2fe82730f9a005461d8e050bb6183c65b841b009210c4433887123ca175c40d82d1193a0b6c658831d192e0a1405b82c9058e0b841cc8ca3062e0a3a9bbc5bf0b8602e425a465b8cb2196c660940719394ba6231880b196e494e02991f49c0b38146498015187614a492984c9196d494e13985fd0f9a1084024843110ce175c3668869118e49fc38a86f0a43f386c2164e8b88ca3842740cc4b280e31ba73ec1ad254939d610683f09cd30cc41d94e6386fa067c94a840a9cbb39542bb8e689c73232c2638c629bdf0c3c3434015802a12ec6f74e059c5e331a6f7ce051bde0054a038ce89c4b167c5df4ce985ae33a270dd37724fd38166f78d24934717042e186190c2e268a65ec02902c5202e4058465197937be00a94071bde360e16e82cf1b0537be25d801497df04e40b14baf88d622ea4d1ce3f257e356a00acbaf002a268c5f78d1d1bf60b646924d1d842216fc26e4d0188d651d25f7c2dd05be00544d185bf1a3a33d25d7c4cb00292c6e33382c8955f186430b89a599ca4afc68049a3802a132c71c480b8b82170c231846b08b601ac5f747cd8b82170c30c8617192e4afc65e468f8e2a310a32fc5c10b863972009c577083e333c44391e90f9a202c009851e8af317042e186190c2e145e69c92bf1c011456611851180c2185c23285fb0b86353407f94788a1b17042e18d4b257e38b224cc1210a09005606385291c5e386c00a850d083e02ac2bc8e5f1c2a17ec02184d70cbe12647388d71185211ac218886710d2483446385150946143c28885d70f86185c3478e328a2b182c2e586571a2e18dc16c86a50d0e1dbc6f94499818e14a470d80150a1a15e470a84d7008617ec7178e5f0156090412485bf086a219c90688950932128c5ef865d1b4a35e493783991636086c6f983d7155d126632f860b0a5217ec7178e5f083e17042e18515134a2ebc4d184991bde04cc28b8da50bae1b6c30886f30d0217d26f7c8951c5e397c29487910b821e7c3e1851d0d1e1b4c7198da508ca01849d98b9b1852123c39745158a2a1f0c3478e3300c239c46b88c288d1f01642e085c3257e116c6a7847900be30a232fc2731a2d15e606384d70d1e197c29885789ae317040d6848f0ad515e63058cfb059e0b646b385791bb9197e717865e8d1f031c26b850d1c5e502c2bb865f8c16342c16c82cf1bd235c42bcc76f0d8a144e33386868a1b38bc7218e4b1c0a17ec0218531086a219c44a850d1caa182c2898bdf1b321b6c6f786f28a27392c7178e430a62010c2fd843510ce10842e085c30af22ef45d889a70a2614540738e471cc6389430b84410bae1f0c34780a909be224432f4e638b82170c23a845b173e01ac2358c1a9bdf1dbc6f282d91a091436063867509ad0056294860f00aa) (ReplayFast.packedGroup 6 0x17ec318850b002a18dc6208c5d0d1e01241a1945c8a17065c23285fb0842011c096843310e21fcc40d850d19ea31041a2850a8c6f18c4557415d8c2a003c31886d10d1e2abc30a842d001e065c23285fb01ce1084023812d086621c443487f31036231c28686390c6e0572557cd71051d1b460cb85fb0c6200f43688015051e30ec6208c8d28a60a1419c82d118a2312c4afc39924dd1b4601e819708ca17ec210947b28851a3e0cb84650bf618c45f48bf5002a00fc286842126bd05760ac838102b918de2df81dd09ba31040f28d168c2b003c0cb84650bf6039c3188cf10092315c00a842108660b644348db1118e0b7416786371bae357c35285178c16199c4d1450b83c60572216c00f1c5e31d46e08631002a00fc0cb84650bf610842198871103600fc28b400f832e11942fd8e2f001e10b42108047086621c440d850b0a2f342c286c3470509142e00784db9c5e3702216c5fb0b8218c41478e171a160124974828528c2514c38a8c1f035a15b2007c1970c62003c216828f187634946eb850b06720d0c6d692231bf510b60078047032e11942fd8421086621a4463886d117221c440d87f310ce225407386390c6e1c5435285170986182c286850f085a1b6c376874f0eda136c2e7c347069236c228bc19708ca17ec0238421086621c440d8d25050a0d1c6eb44db9a0a345c26d85770b51143e30592670ede17ac343450d898604b40ae82851a0a135468b84db0aee50ac933450b88ca17ec2e08631051e30ec6928049050a518440c87150fb615b40c981ad28d630d226dcd1703ce33d2216c42d19da0d246c5442d86820cfc67a400f832e11942fd84d101ce170c318800f085a0a3c023843310e21f7440d84db19e204746a6848f28862fd226dc28506920d1c1a082d11b0e357c6d88399016e0bbc161442d88ca17ec216944709b600f46b88bf489b711942fd80e7086621c443487dd118e18e438a92a51ae2064ca358bf4885b11942fd80e709b633c4216887110d21f744638639070235c45fa803d28d5136e028867508ca17ec07387990f220124287843310e221a43ee88c70c720b4438a92a50dde064c0d6877328d62abc600400f832e18c42108531051e014426d800f0a16143c6e68339068636942868df28a1f014468e820f23d6325a285c05119e2345c68e820f19ea05ac19b813919d9136e01e804917ea345c0d6820f02cd003e23285fb083a039c2df84db0a2e21cc28585d7001e1124284895e8a1717042df850b0a1e2c8228bc8670861136e2fd86570cb24ddc6829461050a1c54a298e7d183513460cb841d01ce093c3cf863109b600541478c4719ca385c13985fd1a8a173c1b691d11a561b4c30a8d390a2e30ec1428d5b102213442eb46158c622f746a545cf849e1e7c697836d0672185226dc421032e2f8469c84650a2e17ec2198869118e173c6a584db0d1e4aca26dc421032e2f8469c84650a2e17ec21985cf10e21fcc2df8bdb02b2077426d86d10b6a353a5edc421032e2f8469c84650a2e17ec2198869118e352c347c1930d1e4a92368c4db1a9e1dc41eb8d3289b710840cb8be11a72119428b85fb086621ac46888710fe6219c44a920d1c5e35142e78bdb0b6e2fec6098d3f0aee146c28f85d30da2128c24e80af099e356c643815903c2136c35387510cf9304e2108e2f1a8a2f8469c8517032e11942fd843310ce483444a84bd17f7173c6238bfb1a7e501c69382cf19c92fee2bb8cc3199d2f860a48e071a95269600d91f48b9f17042df812d025635147068d2a8a2f012467244218842173c28b83471b6e38bc2bcc5351b81145e71785cf0842065c4d285171c1614cc70a85791c21145e71780450bfa14d428b8e5a934b38bc2e785fd032e17045f085351cb6518438a89a497c3173c02285fd084238441428bfb0e2a2f825fdc813118e17f407385c30c7218d423186a509312f862e089a58ada02842b445cf8b9e23f67178d0a8a2f37040a48c1f255a145a2e7c4210a6a33ea2bcc5790bf2132c7104579982600e40a492ad1b6e145e952819b0e2a23f2210c4c50292381c7178e710a66396a0ccce2f029214cc7038e5a832f065c2e085c31349065e3188197051e108470b819889a3195c32c93771a7d108621081970c62005463484d10992145a268c19709a218c400a8c69051e15e460c803b0bfa17042e188ef187621c440d828517f64afc5f08e3f0b9e0b441068d6b1a7b04749584bfb8c62065c147801518d201446ad82d105b6349c2e78aaf823a083479e45178b82170c28b450d841a47aa268c631002a31a414785c10b86385c0cc84d1257e14347008531099a38ca286c631002a132463444d18c620a3c70b8199002a31a402884d11a7214c42668d4e89a334f430791f508e214320cbc5c10b8614340cb8e2f033214d429984d1257e34e4238860f2912116a268ce331c02134c2688c6905ba38fa0cbcbfb025a04ac55781990dca065a5fdc579183250e4a2a45cf8b82170c2e74bf78bfa0d1ca1c800d27e92f861a194548af315e4a2f4aaf8b8216fc092812d0a5e06624d1c76f0d0d1f36106937c8af311e471c453d841a059a073c6110c32185c2bc8c190a7a039c3e6945481cf186430b80e7155e0d1ca2a41978b82170c0cb45798c2e1864073824f0b821e7c2e1863128aa15e41478aaf0672)) (q (ReplayFast.packedGroup 6 0x5376530838317510cae600832a8eef52943bb54db8c3242eaa6cca5704ae2a6aa6bc37f168d53562ed86a296df07040df8b6ea9a717fc93354d18c663c548d4d1a908ce4662a67c0b501660952a66c017003203f2a65c06f08b9532633582c6a98f0c549c654c5817e0952a61c53511dd5306513815514752db63998b6c957f0dec55f54ad8cd60b12816c381295920d637c8177205a1c723fec1bf02aa20d43fe81eaa97f019c0c84a89829a054c5444025804a11729fac5e50bd61a8a205c2570816217443087f510024fd238cc1750df61c62a5ec37d165152ee9d9836a9c030eb470083aea7d7075416347f9a7d61fe2a5bd4b706dd52662d09498a97311d42af54b784860ecaa5ac6610d0d52ce13d827f06d152c63359428a7eb4fd40cf54af8c3a195296ac0ed25a91a3e34e868e91831ecc46054ad82a61c62a55c05102c952a63c7879d0ca6159c39754a7830a026c2b2920e831b156c2ab818d08b9529621484250aad15fe39c81c50afd528e841846720f91dde8f0855c8e3f1b64378471b8e3e1ddc38d54a1839e085aa4fc0fd04a952762d685948a73055429c549b81760b1a447c0ed02fa223aa4cc755100607b2447c43d0dfe223aa4bc14f03e152560e785af0b2916c62d892ea8e3340b438c5493831e0dba559c17d0a812a16a498ab31509524e0a6814f163d2ace0a98ab291830fe4460548d94fa053c577487d80c22b0443e8084a9171d4c3be8718a9130f84199487b90f63352447c88f09c1521e2848540a03f0e0c1bb8b58a017400c8058465203d2fa601481cb17d1520e121836ea90305d41ad547b8b2a163c0e99290a32b1be42a1435d90820d720d0d195034141ce235846920e551e60248434a8eb50a488154658c36112aa31c1d903a214b2a30c18f06d9517e01180a2a8bb465c23291a6a8ab440c87a846521f5514e7d08ea108d23e42a21c46721f146b678c919b08ce46b2a1cc3e30ee5335630d8cd4a857407c1a0911ea6bf05049af5425a7ae14b2808d01108d2409a9c1c1c127064e820f9cf13232e119c8d341f183e208840f953f5845207b29f5c84106b54f7e9ef93eb13a60dd44ea53eb86f60e044f453df93f62ca41b989dca79b4f345948af306f628f29e6d3cd07020dd452553cd96b20dcc53a53cb94b20e045c95251a13e3b0c235907ea45702d491551c9809e028a83ac0670abd3c460ec83b2811349440444e058df641d46ca47f79c0a0a923e5c05f24cd071e20588f50e39068678891c91dfd05463d480e50b7a097438c88f311d61fdc44882372802203c0cf81a109be04a40578733029a054403d81c70f954e4e039854d08bd4d7e1cd83328ffb20f43fe53538f521c62075c01701d54bb682c92ed1d6d4c161cc8514a45707ec06d416380a2058a43dc82110f648aa738c0191ce14c0e75f907908ce4202976c46720b54ba601c8ebaa5cf10f42a1518b88d211ac8c54163841a058c965c02901b54b1e14a836ca51f0a549785267807a499a23fc47f00d632fa933c08523b7494445d5017839a0eba745c8ed11bd39f617e86a29ce300840514e47827a0cc271fc06b08b934c669884309c0b00841634e01817e0b1a694ce2f1a5124263348908865717c41954289a81e0a222d4c5310b5135ee0238d7a9bf717eca304de180e24d4a6d6c7ab27bd365612e93ca9b230f1c9474d8b84c24c0a61ac61d186935c608b93a88a1b011428649a38c16268a268c53309a110862fd84209abb0ffc6ae4d6f808610d26b5c261266d196e301865a9803062c6004d6787a24b7a574c04915d1356e1e493ea9a9b16bc9e64d4b84b64bb26a2c5ad25cd23be20d88ee9a7f16fc8ed4d3987d20fc4699c1cd07652ebe2fd8bae9a5f08440b54d2b801205aa693c04d035a05a2672c7112725330e30e861f0f4d32b619c8d6e86b71bec1ad4c87839e164a634d1a3233e15dc8ce4c5d8bce177c32a4c4b80e6116a623c2430476085a61dc669096930d633086050be9306e2d7852c9833189422e4c1380de0952600c29b06d92fee5fd8fd9067a3eca5fdc349067e413a5f4c169042d0a261448c5e97c34d141994bdd84be067a5edc17d0dfe0dc418a8541258e4e32590c27b084a18b492045a98aee37f42d488b711312abe284859d202d20d618a834a901b1a2c072886110be1fa444888cd260a042a347c6990be918de33c87ab0d591856072868b09c1145605b82c88a23099c20b442188ca4b2a007c00f084238bc2888c7b1cb6131431880151ce2509425b8e468a23132421044d1825a521a210c197087618c40078615084200541478e1709a2144415384948a2331ec72d8e8b01ce170c2668e711c0a14446a681191845108621082a709a1108630a800f032e10ec31884950842003c28a81968c2b003c708442d825a34ea007c631001e10b430a8e21187610b400786151c4233ec2fe8e2f1c161084096863718c60b646ee876f0d1e1b441a38db68fe71b6c37646d1808a32b2347c5bf03ba07942da8e148c6f003c2168615099e388230ac00f085a33ec2fe8e2f1c1613440cb841d01ce1854096827305ba0b4416d8c631ace377405b82ef063a0b0c32b838d073236443698341101918563188015051e318c08e82d105b6359c6ee850b841a4ac2216c8350c1e18c4617828e82bb0e64161400f82ba1854216800f032e) (q (ReplayFast.packedGroup 6 0x5716107937cab8702e40194115816a533c90081152889570605b8032ab7f16f42dc8659093950ce2de85bb286556f6055849ea49f493cadd45a583ca1692addc5b90b7604b428d55b9893e483445a55b7827600ca907c06108890c8636983208117022c90755b58cb2128a680c61900be219c68091e5274d1fe62b2959a824f04a4093812b0ff1510e37386e90d1d470e20087070f4d191e03a95b48c7f191c31f85f4a1e7470c15250ef88d6510a767d0ef21e611a476754a39f0e3e342328f989d7b3af483994a2ab6b18b422e4ebd9d823aec2328ebcab671c342ae53a387424e8a526c6e10dba1e9a1cbca4d072d56c636b86d50f4d23d613087b111ea0baaad7c25907ba03340f755ad8e820eca991c26124b30f4c2064dc784b24c8a076c0ed24b1370e6e38dc304a956ae3028654ab531c0c38085f4ab4f0bac117885d0fea4e92ad2c26106ee4dcc6ca55a38efe1d4a9f6c26127d93a2e74594248c9f193c6c453eda7da042aad0c707251d46560bb9194a74b09749d2559fa52a544aacec7830d5d566e382855cab3314942cb55978c1247d2acac42500d6025c925559388b25384ac8c6290f4d563e6618654a4db49b410b558d82c2057c20180f704aa072c993558b84f60c0aac4d2830605561e130954aab0b109c21184d6a66b4cd41b7558380de116aac0c68d284955fe130840c901b09843d9880d08191ab634686ad10520bb2a12c7af284955f61599562aaf74fb4084555b8c66556aabcc183036147e6022828523f2055a8ccc2ad036146468cc853323214f1613d85e90bc24f12abbc6070caa17949b254678c16519c34355758db2149a8ebc5e50ca92bee8eb83cb07722bea8ebd1d7160155ce319871c804b17a40125571aae22bfc1e98b12aae30f2c1ec8b7caadf1a2caa552efa5de04329ffc0e527fd55b639a93beaad717642f18686aab7556c357556985aa41ba9c1c25907ba03349c15567854e06c2ab2c6470c7e49029dfc3b905661ecc34695650572089411593beaacb20ac924884d10b20e5c11092dcaac74b649a39561912220c2a81c00f0a514bf63d992fd081110b63018535085951f630e947c9ea710947a95417aa06505aaafcb910b3e2e2aaaecbcd17aa167c55c555b9d161c5a6f0c13d1bc139f63358e7caa6f180ca9b548186f65202986c6912619556601d881c8b631cfc2d854618e2251826a6c7471a994ed61f193b49aa311a46a8527daa0e49f2aa7cf771eda11947b5507580d641d2a8bc4e918313d4e31285f49ea30b7481a49c19e62545a4ddc9bb05ba0b5c81c49bb9ea60b4479c49b19376270428489b09e633cc47a8552da13e54b47d04f3185be0b5416d8f309ea3553c79b82d11ea1553e16e954eaaaf01ac60c4f818c3a1a8a226c44d19c918368378f81059e43aa21cc60d087122de21a85a3116e21aa465c6031195553679782d320515516aa282cd05b23d4a97ad2f52a994ad695a95129cfb189c73e5555a0c20b4486e555385b23d7aaa8d0631ef20b3c86f554f85ae0b7c81b552faa9e54ba97ad2f520820b5c7a0554f85ae0b7475a554da1fe3e6c1679098aa1b189427486a2aa0b5434a82554ba56a4b72aa4ce9308d63daa74cce9908ca3a7a95ad2b52a11551e0589448aa8b40e41698f38aa870b641668f48aa833dfc83582cf21cd54fe1668e90aa7b063c2b6553b85a63ad2959c12d0a6a4acaa9cc5350da154de2ff85fb213d54d62fe86010c06466aa99c867241a128aa98c5730ad206142af552f9d220b447474a4786f2291aa96c2cf220533267508cc91d85489e02f9226a5eb0b4497a552b8c0217e484b42fd85fa5322a94cfb303364172913c03b244e0a128b6d07f21ea0b348b65527a3ba06e2044c8bb007a0222a92c2cd22f953ce37294f2aa470114754551f8c020a1298bcefb230641c48b6803d262e2ebaa82d51f15353b2e76582d11d6d435686a82d120b15366a8294d89b671ecc6d992deaa431234157551f878a2d7aa8ec5632489071e12d81c6aa3706c40db81850ad12ce61bd8b388e330dec38c55199f020b7483755179f0643b41679070aa2b0acc96c54258c661aba3d2c7a50f4650923e5c6030f95544e3d982eaaa232d4c1bb8a6e9f1f119c7c7550f84f60abaa86c3d107722a52a85d2b525b94fae83d93eb253154263d986acaa0f10942118494aa0b097c12d8a26aa07540c1de83d51529540e5ba83bb15795406121824b018a4772a7fc35b04520e520a8c3810df205dc0a854fd95ea2cb2a7dc06305251ac62d086b0a9f311342af54f781ca038c56d4843905e210a9edc509202923d647a93daa9eb3f84882834120ad53ce0a2852c93bb53cc4ee8a050702275a4eec37d06fe2772a79cb2913d60e0c4e941c78df60de40e3546580c65192a22c04b014527ee4fd944507060dec4fa49fb940a27741bb89fa95230f0c548548d9f1a11a47cc4a8995125232a48c465292153c67d980411e5145668a1915908ca44e2a77c5730f8953b602480452005505e54d8b5f07922e420b2c13b02c9296636d8330838f1ec40e340f181e201da525ca4b06f2296280fd01f282d53ae030805f217553a68c98f0f08ce468aa15d42b212d539e51f87c4a9cb45ec8b3846b1de9538e33582caa95f181ca5753cba7962c12a70c62508b153562ec94d4a9bf420475f8469212d) (ReplayFast.packedGroup 6 0x1a5c860494f884a108c24a8463005a17b426684cb25ea0b1c17782e12cb2194c4a79197218a469c34b9098929f118c2118425129e420483c902f1d7e17fc45d87d519a9253e21182dd1ee63e1c465837f13951a5e66a87d50cb50376130894f0216037434b494f91622c1c4a75661861a263ab2fc30b131d595e2d6965684670f1c119565d8b321d5ab2ad655139d251e2b58ca50abd24b649692a3128d24b62f880312cba24b449b8e7729124af2b2ec3e52635541e3299506a707271c4e789bf0f564e0ab2dc425085205d40bb8975165a26e29fdc67927f55966182898eaa7f3a54a9f8e8eacaf109c2148cb8acab250c2cf89beaca706142ac54a58ac21c14a52549982aa5262b28c6a1084a109c07d84f0ac9f090c11d8218ac9b17c42ef86f2a36f46dc29a90228d2f1094213869709e1592e27a89a0903f207cb24d18121d20b44836481fac92207c84e5649859a0b6c88056478e564d928c4c4692311208e07d8822ac8b0c241635643a77a48d2b20c53f15ea05040b6563f8dc2149ab1ec26327a1528613194a0ac77006c00c81ff03b558e6b0a8af5257958de3d385892c0d58ce0c1963306d958d627594ccac6718a4388942eac63480410b562f877a4feab16c7b50ad61cbab15c0c1096958a63148705285d589e34b95568cc7198433187a6a93f533ca4f4d0d8c163432b12c7b50e5d588e83c908d0a6a3ecaa9bc6d90a5954d63ce878f0e5d41fea9a953720fe17e483e56218dce1ba42fa50f58f7a43d2566c3731599587e131958d0369587616382c30cde0eba230c6290e0a1182ae0c27d00d6109402595c0ac3717ec30c8d30ac33063c23054478c06511ab0bcaf5242958560c287050aca156aa49c7112925386e2358e1b175d584e1359578a7cb0f0c18a939727ca4e32b08c62d242a0a92b07c0210032504ab06c11f035e39c2b05c4e30c8d58260618671058d581e526852cac0b176ca1e56038bca177432a560189c61172afec60f0de5578e2b38ce0a5df09841e880cd25dd55ce96d8106a9fb1be4ab952df87764b7a73bc7bd2bc537aea7e92149ae7176c2f586f298ef57f473b8d4718ed343636c86f298ef34346f595fd1cee100cb008c7727760b346b9560185b23432affc77109ad57f668695fd1ae6502416e8c76abfb0b4468655b7855a06e29a4c5c1269156769a28334a59b00240b4816b034a4b32ac5c4812659089680f8a74821b0134adb4107820e0894086471d8f5e217442f88ed119a567438e480587f205d440254c5899e1dcaa25c4ad28f54e0e33c9382a8431d0492f53738bb21794379483f878620fa98dc7bd0a214a8e13383e525254a5616180bb298946d6071868d2842238287ac7070e5d3e2e12c931a9ebf160c2934f479fe214d489f4e859e4214d47b54e4ba9e62cb271cc25f26e50c8609983208c97190c32585f485130a2461e4e339e8e0b347af4e1d8bd2178432a4e1585be3cd26f9c6030bfa44f26ecd139229e14d47f54dcd8bc6176c32a4da584fa562a6bcc2dd111d358e3288d889a9f1c1c1b54d178e0e4bc267bd35b0429338605081b699a726ec87a907f059e3e2a61bcc370521317e62f8cd30515320694a819e98bf0ffc1fe8c8119a637646708c5e99a733dc06382dd289634b470e4c8199ee0b6c1668e1d1a5a358a614c11728892f8e004804d1a5605a40fc9200911f40848cb853523691af612f826113b10656348888e8103018c04041638e5615a2056c0ad1a2d02be02a91f2815b09ccafe8e15083601243018e391b9a30a46bc8e4b015a320435e80150156369445d8d4f254502b66bc8e4b1b9a30a471c95fd1c2a180c024841b04e62f8c2db80c7099e3a1416d88bb1be6219c43887dd1a9e047404394d3032609740b18cd31b4a06543e180af015a4eaa6a7c05f2a060aa46a74d79a80e35e416882cf1d0a130c6404dcd8b86373471985c108f236aa6e6d5ff2a06018c29480e71c7257f470a86030cb6232c433886923ca231c149863906ea3732affc4910b861af464081190d92141235ec60705ba0b3c16c8e851af237cc3b786bd0a2538e6afe8e1508c657fc6148e391c6611941568528abff118c2e085c308d6119c29495db1c6557f62648c8105ba131c74255a3816e53fe1069363823a4df272fc6050d7e1a1a6d2c12d025636949b18e5e91d71eb433c95a325f920fe1ba83150df61cd441f88eb26a520fe41f884b29fd57ee1f09298abf31c142ab48af915e2292afbc4030d3e1e9aaedc62108b1075e0eb95daab87012cae155f5830a098c0d955e1abc21d4aaf9cdf11bb614dc65755f18e8e574c2ca55ef8c1e1baaaf6c5311cc157ae0a68b1c89671d1c2fa84b30b2957a636b86d9190d57960ec93070a565792af3c1d92bcb1d2c1d755e384d6105aaf0c90710c61032a88ce670a6a387a9bfd51117191ac62d0937f0d61577e30791f5003a17d2aeece1f0e6e30caae9c4270c16574aaedc1d3006538161bd8e04a60f076498347478e861d1c2fa55d98ac22ee2aebc05523e932f600c8cbcabab16f45d840038b7a16e400155d38cca17d2ae8d1fd28651ade35b87a6a86311f4a1855cf8b7a16e4058865d094957362dd8b6b078e2f2a8f8c6592b7e47c433e55cb8b7216bc5d255c988fa571e02681ad0145000e43b8873110a219c24f8003086156f62de85b92b79))))) (q (q (q (ReplayFast.packedGroup 6 0x255648b848f0bcf0adc48b865312ba009c2f3895512df0a94157495592ba2554b2c495d8be2177c8a186f3056e263c3de90bf0be200c40168423003e109c95180db0666353c11d84170ede57fa4acc9831252254c4e38f8b1b22250c95189ce929b1a348a44917a17e245cb2c837712ea0adc2f88031052a246a4a5d52f1991211e4238812926f108c21290ef1d9d248623590f8922f10942148917165a009c00f8193014615ac097491b866637ea48cc7bd0f760c4248bc02d217e17b41658027003e064c05185f10062108c2f38425066a0a944aa898f1232252c48d8921122e0acc49b894d069e428c23390a4929b108c21290cd08ce432a4a5d0bf12aa263c48c8373129642fc4aa898f12320dcc01385e7054a00c42f88335003e064c051894d010625724a6c02d0bda0b2c49b82b312b124de764834f1d892466013802d0bda0b2c00f8193014625ac4b78919129a25dc49b80db0566033474849778bbe17b4951897b061a1a1c4bb82b30cf23b5a4aac37706fa25528a4c28705d942fe85f914386fa259a87bc70706d9201e07188072b5d43061ef8510a17f593485dc98f07c21ee4b2c8741005a17b420b8239058e0ec27c9c26b1f2542e601e8418a15f594428250a787c20c4284ac6fb06ea4d4a114c5090a8208a49194397965a15a2110c221072d423612f9512a10f550caa64f158a122aca783d20918913c067808f0708ca3c524b7c96f010624627c9c3e125253ab62138429101e50043998eac9f0f59544949383128526d62dd85b9136935be07280e31add3d661e492ba9e1f11a48c24f0da9124a4a785c7ad139d3c1613182151dff090c0da4ee78f5a4fb276ec50109ee2664763c9a1087a4c32756c9bf260e260a735c7b30d5d37f6345868d1adf2684b2889529a5f0f8473b4be58142541a41dc5b3128520de9b0957e8f37038c9c24697819a2cc228fc51f05b20b347ac451f9e820b4c82044a384921e9a192c2dd20d50ade2f885df0de10a0e024860309450a0621182b70502417489c86030092147a140c2b705020a0c697912c85074174097802d05b23dcc08b95c485030adc2148423050204bc6ec82ad20ba108c89c842522b2511a140c2b7064a0cf41a0912d050234bc7f54281864a0a0c14082b70a3f108c21384292272453c8a4915723aa128e3cd8dfc864b417415bc02d0bda108c2138429056e0cdc19d833920d63ecc83c9087211a1a5c09986d31a5e42542518dfd113e22645a6883b110a4264a169041276e0b24b2c838d06e20c9215bc51f025e20dc5f282a7056d2f9641b851f025e10941568be5102223141c790811886425a5f2c425085247940dd87d50642467a41bc12f069e0a9c6b782ad21850ade214902f217e180c1908be5056d147e0978423106e0d3c28f4837884610a48c78425230e04bc190883723de1f5428f4dfb8e0e0da26bbd1e50fa935be2118425205e42e46fd90ba9aaf07341d54cada2de11948bd4c69825a47e262ec5bb0b7214824b8c7151959253e1538d168d2f00c4211801f08524a9cb11816b0422425228fc2a72171128e2138429210e15dc846412f8be200c42118425129e0684154812f069a128c8a190bb069e0cc488d44a3825e0d342118425129e068415485f10062128c233913921720d3c19891188947108c212894f034204bc1a682a90be200c47738ec7069e0cc476e412f89461094211894f034204bc36482a918ba00b42f684270852147c0f9869708ce46348c78e112172132c3ea9193104215dc8f4942d21e20b1c16482f31cbe4c1c3a087b5238625c234bc425129e108c28f81f30946068498182a90be210a477f8f0d1d8e1a5c30187d5104221bc21a85311aee53a228fc4a3084610944a781a126060aa401884290c02147c77f8f0d1dce3b1c34b87d505ba20848f28e9b10de204421a850d0a623ab46ab94e88a3f180401684230076119c89c90b90faa4794408951f05ba14341a18f87200653fc8b344a3884610944a781a126060aa478291872176180c6b791a705ba3e342668425084e467432c8423230e00f4214919f234631a42988b4d086a219c8f2920d274e128c2e680110a3d35be21290bb0852467c2119187084e467426584cf23463e342988d6f10ce479490693a70b96333a72bc6171c35358e6808bae9a5f00c400f8d2e93971c1c6b1494f825e266234bc03d00923afa217c5ff117510668ed8086825f253c2128423092a118c01685ed0ca60aa434b82c7085e04bc87882cf05a23e1c2679196825f118c4a7842f084e10a432d8867241a04bc7868ed31e163c3c2bb942c825f196c43887dd10ce48348f28049119609cc20c8425085253ac042808704ba272c16782d11f26573c0589547285a395c3e180e51cd646cc0e1812f27553e4e21391af099e3e4a72bc25d241a106421495cf0162551ca1687c301ca15dc2be81711cae4eaa4e5d0d921ee429c1b987d58c3653ea217c423084e10a48469079210e425475f92a7208215dc01e842f01621974a99469788c6108c212842905c21a5c4e5908120f240bc75f92a719aa00f43ea842e9397596417084250846118c8579187227242e477f806319aa00ec41087db010e0e0c4e550af8cb6232c024886710e247943ee966319aa42bc8608ec6acc73c148a190c1a9d60df40434697884610948d19193212a) (ReplayFast.packedGroup 6 0x9fc13e89330566261415b83ab128607344e181bd12f225242dc825b12d20dc41718861080d24ce376899304fe09ec13e90a12192434c1a7897912a23a744e8838312650b8e06583fb04fe09ec13e8371220a42b4869835505c608da1acc859249221841fd80e304c223841ac8236922b1eb4abf8d4b12290d5e1ab880e92a309fc13d8dfa928709fc13d827d075a0eac3ca948290f7428481582d1216d1bb6185830d0be609fc2f0802b0bde09f400e86ed0f7a144420b823907561a1c06d89a1138110fe133935681972544065830513190c661359292819725441848951060e27143d989511286267c3458959122609fc138827b04fa249c13093ff2a962034abf80cb019a032416e82d70cf221844a09029206627343f48891276a2c1c30a898112c6017c43d843f063125664a883b512b226044d683b9131926b61828950935326a41df83d7127126a64ab83c5126926864d08957078e25a24d0c3d9077e26123fcc1850ff126767dc833b20a90e4e1c9835506ae474a4ccd5ad07cd263e3d69322930703949f6497b8d164ad24bac27f04fa34ca4b5c9bd128216744d44319863230da4b3c2612a2525764c983c712f9256613f827d07560eb412287971b492556130956e92a70ef4abf494381f61a846d248af915e23da49dc30f01b524de32982ae92631eac33c87528eeb1eac9fd42b783b20ada3adc5e10be61bca34dc69b06051d663ad87750eb124b600f95650d7124a621e888d114613843c192e6863f0a4c2e6831e923715146c64917875e0eac460c66f2851172e39187290f4d0d462e583508d8351bc08c920500ce019448646b58d6a1b04ad8483b97562a9c2cf8ba48fa33634b19463f8a6e14d48a846398c3217f431c45f18e0618ba2f6c047025a394421945e78f5a368420445df803e1d143a4863e885316742d08bd0884f096c12c8a02856f09fc13e874b07650a0612d8259123903763d98dc8806300c4777846922d500c623384651df100b612f959f17b9007e00f8966804f41743e8915a803f0adc21482812c2a037435280310bbe17b400f802d03ba009c3439657137226fc0b589ad02aa132c5574027856e10a41409615005a26e421381dd003e00c40b589cf135a05540139657137e2abc28484cd1f620b747934027804e3fc2016c02d084f0f6406e8679004e25546fe92fc805b273c4a1802d056e1ed406e8027084e16c4951898f079637f42f392fd07c61d0433a883b0ee5179e15b82810be200c419992bd085258544da80dd1bfa254c4dc89bf130625d4b2c86ff077e2302016c0dd004e00b42f6842705c20b1c2f3898f0f660f2c20488591096250c2d89351137e4f1c4c145e7805a17b417082c70502064c01382b70e2a17c40188e77125a0f941f094891276140e1598315218d0a06498895501ba1ecc1e5825f2cb6398c0a989ac825f11a489a40dd81ba0a04097808312520c3c4e3412f92b2259c09789750796037412f89170fea2174013840681bb0adc21489312c2a271cb258281025e25d44dc819501b90a061408998884b3ddc2328f6c850304bc01382b70e2a17c4018842505020cc48844425938e0adc2b385e7025e009c281830d131e25d44dc89310d7a26b44b3817d084a054c6404917804e4d62212c027080e0f2c4b3412f92b204bc4e3830f12520adc3838651084a10a459684ff004e0adc4988d6f133258b40418f0b27d9237677184651dd5224e233846b2289108e7658eec825f0adc09789cb056e56842b392bd1a2e060c013802d0bda108c00f82a7061e2664163889311ba4a7406d89ad128624a40668e8491bb17c401885df003e05ac93793510de504be09788dd0142267246ec12f056e345c2128429165a009c21188dd122e0aac8ac4917804e0adc2118425085226c48a091370e5611948a948dd856e4af42f88031084e10a446e412f856e4af42128429165a17c40188427025e159c4ce88931362237698383329127009c21184250852450489b84671dc9020637f8f14804f25541fa8081056e177c2f68429004e3c2c4498687122e273c1e98931138e58546fe8679137218dc2dd88db11ba047475688c32b0a1df4b2e491792ba224e1878027139e24a415b8429122e58544aa80271e16246c9918861112226e427a89a1087a4c3406ec30912a5009e44989c7004e0c3c49440279126271c04082b70ca213d40138309126200b42f682c70d0613d4b2b8955056e246c214961512d6037449b895504c2246c21284291ade26e44d689bf13420424284843d05ae46824b5c91b0fc222344dc8ec712a5009e07f891b08c60adc013801f0852028cb0a82a70612345c4dc895312ea06544d0489392d6224a4bbc4f10a0925ae07f86a512bb2554202891b08c642bc188489392aa246c04082b7085224c44948dfd2c2a26e41838953112619d4a8484f711ca268444892d491270204498830712a60adc21496151372255408e95851dba20ec44988631acd2566b3089c692ab59844c7830b056e263c3de9659084e10a44ac9307217643047c3491b93320adc48b856717c9245e49880818102450cb2f45e7a94a0ada040c5e7054e42fc15b85f10062246c2f390bf005a17b416482a7055a245c23182b70e2a17c40188423084a0cd44aa82812232413c88f90ab219e446c30188cb0c320204159837312d5)) (q (ReplayFast.packedGroup 6 0x74138875b23ea0c4401287610ee205442e185f304fe00bc015801d07fa0f841f280db056e05ac26b84e5094e172c296896b20ee40741a0834722150b96923870510110ade06589af124625fc7c5893e84e313cc0a8c2b705ca09c40a88025019627344a083df1b290b961388025056e0f944a042b78196054435282e484e3249c0a8827104b2032c07180cd02121f8492484fd24b909c60a8827106b2096406582b70d4a00941da80cd266e1f8c3fd859f138625a493089b28b3f009406582e1214d0d66352802501960b84853892a84e3054415b80cb0d1a1e6c3d58025076a032c49287330b3e19e49b44151924e09c40a880cb004a0ed44c08941019a0adc12c9337137a1f8c0e087fb12d607ba138c92702a2032c4cf89410566096406692d926264cda0a8c151061a27120a8c927004a032c0a88271139a267c1f189810566558c96c8497105616c442693c7137909c601283b5019626244c983e312fa0accab192d9092e20ac2d8884d25ee262a0a8c359004a0ed4065898d133e1eb46c5957f10c221643f48891249222c498680ed006e09ec13f8973292626dc21e80cb0d22244c1fd82710faa254441089c90fb651ac0a8896286b300941da80cb07f626344cf87ad0b7a1a446c5957f10c2216442d88912492230c9a392d91b4a26044ba82b70e6226f416b880f274215f41ac4da58566032a6d0c30d07e136566c889809adf181c3794c138c0a1a1a324c0731825190632486410be9193e2b3864e9aaf03349804d33938e085a67bc263255e085266cd0c920960b4488b40f981f200ca664d2a306211c262ab8ce50e120cc22f4c5e90c46188403b8032990337ac32394608fd717d447486548d9f097404187eb284918f602a86ce8c7718f42e2863a8c4b1894ac84c35a3ce335260dc2a9060522be4578080803f007cb0f4be5803e5882086c01f0219192e00f864a9663007caef4aaf803e57c24e8c01f2b8512ce00f84b28e8f007c3a341d7803e075a4e7c01f19ed271e00f935a937f007cab249b9803e56a24dac01f2b1926c600f930e935b007ca2149a9803e549a4d0c01f2a01023600f808c8d1f007c3474991803e30d24c3c01f27dd261600f932692f3007c91c496d803e49ea4aec01f26e9256e00f92b6921f007c4874959803e49524abc01f2495087e00f821e92a7007c9204949803e477a3c1c01f23b91c5e00f91e08067007c01945f5803e17d2354c6330d521e0c38b4945805e00740b4494385a20b747a4493d9e5e0b5c814493ba1520b3c7a644a3848e128a49cc26105d524d63d68952850714c414149338d1a39aa48fc0752c2124763d794fc922b181ca3e432b8be60caa47fc6e11ebd21f639f949c90f7123cb0648518bfa1432045c181011520be0e99598900f355470347fd816e4e8a07bc01f05c2032c07b477586ea1ff23abc7a929150cae385832a8ea311a443e43578db234a2171d40911fd0a061bd8d9484b717fc33e402584fa032c3a882b3004a0b8a110c1c5275900963a883bf01960acc1ab80ff050209ec13e80d71e62421c12d84f70a0212ec26380252a8a088416c86031eaa0484a9f8467244d088614082210b664fdc0e781dd0e9e17cc13f802f04fa40cc81e90430b5214b481f475184fe09f4110907b13010d5e3a883b906ae1d441df895a8ea309fc13e822120f60d5c3a8897c86af0c34140822125460d5a3a8c3cb12ad1bb6346954a8cf716649a54281850209fc13e822120f613f606582b313010d5e06582e585c20c42140c27f04fa088483d898104fa0a041e282e3a06e09fc86490d30672258a140c27f04fa088483d89a904fa40dc13f90c921a60ce449a425b84fa554c8234221805609f400e86ed04b60b8c140822105ca036c798898d13021eb448a873510b60d56461875285cb0a04065898105660c3c171825b0bc217bc13e868721da19e44e242218bc217bc66c827d05c6032c17282b30442096c37682e1138243b406380d70ea20c4427f84f50d92132401290eb21c2438c23289871b16247a172c28113010886140898104420b8c065827d056643a417284cb21d90b9613e82e301960acc81b827f2192077412d85f3005e3cc433d820f1f8604ac1a084d318364384a9c90e484430a04171825b0dda032c015827d003a0b9449e893905661cd49df8945044224ec79842218e6a1eb4b17822126550b9614082e304b61bb4065835512fa0acc0df82e486ab0a0412d80cb1a962164425933313010b96999885310a2212c400882f11f656bc3ba891d132213f496c8988850309fc13e83ab039a0adc12d828105ca2502140c27f04fa0eac0e68355018e0a0412d87ad037a0b8c598894086ab24cc13f827d0756073417185e1005617bc00e80db19b22702172c59f13790a0613f827d075606f40e68943056e0b8c12d86ed01960fec015827b003a262c4b6893d0b72167c172891d01b60a0406688071e960d547b142e58dda09fc13e83ab039a24f412d82b71316167c2dc894312da0eb439882e304f624cc267887b05c6096c376827d05ca43b433c830f13210b9637680cb05c6096c1fd827f05ca0c3c4c887ab0cf21d5c88b835711f524ce17185e10bde09f46f789c085c7096c376827f04fa0f4c1ee895d1aae24f212dc6ed04fe09f44c9825b07720f444c28d571291096e06586ed1326) (q (ReplayFast.packedGroup 6 0xe64674449b8f3e093c143836d090d1226026816a890f029405691d11a3a325c676833719e910f621e85cf19520d0c658443d99e2324c1a28cf4883f180ca2d432b86e62cf20d9cc2308ce38420bdc5c10b86576a0bcd26f042d05662e085c308f6576a057c5fb008e10d2052c1b3087a540c143817b276210f4a8182870f3e093c1b6832b02f602940d980af02f216fc0ac896b0b321e8c3cc87910b824ab4147865f014218bc2b48be50dce1a0458e8773068e0cec1b88b8307c20cbc676432b815e2d3a0bdc0a5087a540c143879f049e0db40578159083e2c740b3837315120a3a052c43d036614a4073817b015e17046db85fb014a15b42b5871508c6487a052c17b1b6e10f4a818529015e064c0528c0b08d64fca052c193087a14a40bd8db70bf6106c7178dc10366540c13a80af02b2197c0d68dbb051e11942108063008e04b42f688670f8607940528d7118ad06ce0bd843d0912540c143879f049e0db429480af04a6170412082490b8638446e181b3083e06d404780a123a2116c6cf8d111c5a0ce423294468367121c0d980af06551226129824f048209247088dc30332308a243c43d0f221e7c397443d82b2094c127824104920ab4243872b0372107c0b3843c890f0ab40bd80af04a6093c12082490366249c0dc841f1c22370c6888381159106ce0578bc282f7093c403824102f6509c0d9841f04a6092421ecc23199a066c6e1441f815e29a2195c381163905ee307805523ea12140bd8807049e09040dc417b82b2059a057c5c102f614cc195841f015e121c0b140af8c1e02bc666441f865605ec29980150912132463d432b82f614c42998159196e38440b381ad04b7249ca20950282f738bc0ac817b1c1614dc6638e5b02ce37040d68c1f124e06662948d632a0505ee717860f0332331c02a91f50906132400a8c7482f305640bd8179178905ee2df842902f6166c55e417b8b7e10a455b417982b22ac42df8e2482b3056438485990492090425882171c5e05e429985371c86130470541798b32092412084b1042e133c0bd81590e12166412482410962085c06b80c712460ed40ee85bf0b86283c5d88bbf178a16ac1f183e511722da45c188d30e7207149ff81791a0a34949bb84c10cae096c67d417b8b32092412084b1042e248c0ac83b50e9e35cc9bb8d051caa0b4458e8d6d260a22c20acc159065616fc0bd8bbe86571c2429988fc82f7056424b8e2f0eb5056638485bf02b205ec2cd8b25068e1c2429984da82f71c240ac85330b32092412084b1042e035c063892302f60cac595834709b50cae1da824f0b821e7c2df83e307ca2d7c5c58b8716060d1c1a09235109e229c040832b167905ee299824f0b821e7c2df817b143227c450883e3068e27fc5ed89f706570dac7068dc082f70ed42e0826102f603949ff930102121de43f087e7111a217c2708407068e2c8c593843d09fe2c3a0bdc3b50b7e170c5da8bbb162e0f8c1a3834116ce590c20341598b7e2efc0ac87090b32092412084b1042e035c491857b0afa05e61da8a0f163a2f141a3834107c60f945b48b83072a09849de840682b31c240228273083e166412482410962085c06b80d901a6248c0ee85c10b6e16fc2e18a0f163a2ec45df8bbd068e15dc24d857d06562e0c49f817702f605e4a3b8158865717045de85bf177e0f7c5b493e5169e0cac9508dc09017039434593088e13166412482410962085c2df87091c5e331c649880b1cda3302405d407098632741688cde8e13166412482410962085c06c85c10b7e1c24aba8cc68e130a3c2988ccd10ea32da249c24f04821cac95292b9092606c2244d5030c1e1224a2044b18962248c0a4820d1c2e16fc5df887f0e1224ac6b98e5e8e1300544058599002a1c2425f8c6e927f0fd4072898f04c22faa495c4b10b7e2efc70b8923041a1dbc43f44b19c2e248c10681490b7e12c41f1892b002a1dbc43f8c57127e2c92495c923041a249c63d876f1cf60b7468849278e56123495c44b19c2e248c10681490962249c5958c75002a370470b8d6f1a161b6c19c8d9a8963248c10681490b7e166c59284b107be24ac49f86ef24de1cac68883391b3d24fe0a4801518820ce49378c50896316fc2cd8b25137a248c1068253049e09243cf83e9171624fc1be837106fe29b45a88bcf06d60db4600839906520a1c4c280c50962192ca81493f829224ae3778253049e09041248c57002a24963958dc2924709242cc8241043616fc4958925099212f46ee89231bc92496492892b124e0f6449f859b163924fe2df8b24925724942cc82410492086470b821b1bd224ac25e84cf1cba0b6c685492b8b7e2f441ec8b24924f17042df8bcb17a214245e249258b320904124821b0f321e44a6249238aee14c45df491386120b0a43fc87f1226501c6c18ce91a49244e72e82dd0eb522c66f28d99041a0d04660487f991a310463a82d10aee3a02405c57718e91d6e68285771a151c261208249042e202c0a48014832f017c03081968453241443f8901114e08a2361c6ff15651ade36186b68be71a0434289b88bc3081c79e459f9e0e2b0228ec12d0a6a147227ec709031215621acd22f260d00be0178962856f0ae43bf932484e31cc41d9415191b649249c7402f805e13d40a8402f8bc217cc37885ef004a268c06582e10bc2) (ReplayFast.packedGroup 6 0x17ec6984beba7ea26425f1c1a7035e056a5f0c6510f7649d44e58bdb849e0a925e5cd890c1626e25e1c9c702b52d2e09c8032961b046c087815a961709940e68216957f1e0c90b4ab396522afc5154a8986ea2cf2526c3791651292e38b855e93af075c2c949d5848e08fc10b4225a03e292c11249cd97020ddc5a5461fa1ee0db430f865493931c5c2ac418d8e0a0632243c4870661262e4c589c91f220b3c87d49c985a20b747aa49c58cda12d22c6c58d09451d1e3a3859493870ea416549b795ea4b8470649b585b626ce16c8f9a935f413c19d8fb293270d041a3910893173cec84282d7207526268218f4305ae42724c0c2d120b525fe0ea81d1006525f62aa937092f30f84b048d9692eb08f498849738802060c0ad496b8e0e159c329962481df03d4077850492d3099419e49638806061413185cf113606c404b89c692bb0e6457a49598b424a023acc5a10eb125063019478927f03dc181492d85de582248dc475123524ae038806d02b5249e23594468faf3ffc8b98efb124e1f5c409885120e1249e0308469033600e40434925874a056a491c02902d124360fa815a91fb02fc0ad48e984ce07341ef821491a7206c28648b18c160c6c6b986d50dae1adc34348898e0a1584397487f96060f8457e4875aa523afa427c6eb0c921b5436b84c08c93475c375400f801e1922312c00f0c491fae00787ea8d6f003c35b46c1801e1b0235ac00f0d692026007892c8b97003c2e54807801e527a3edc00f2c61198e00786628f4f003cb1b47a3801e581a3cfc00f2c79007e007801e8f33003c9664791801e22223adc00f25291ce6007959c8e13003cafb4115801e045235cc00f17c5197e0078be08bdb003cac745cf801e26d22e1c00f299d17060078a4c8b7f003cad845b7801e564a2bec00f21e515e600791c28aef003c6954529801e4802284c00f1985130600786b88933003c6ae4493801e32ca243c00f268910ce00793c2867b003c9e84323801e25e2180c00f27ad0b8e007895c851f003c8ff425b801e0c0212ac00f1219094e00788e8849f003c94f4249801e2562120c00f23d9066600782e28013003c004417b801e1e9a0adc00f04a90566007864908b9039e007827b0eba1d94340929f0be902b645c85a2802b5824970400f815a039c19185c30b82003c00a84631b56056419e828f0a52011c232856b032638bc7148535025a303c26040e786460054231800f0b8206b42b540ad802a118c00785c30d921262052c6db193100560ac800f067a094c12782410492056c0bd8479092238b429480e70bf638bc72d8015256614d4210886710d2479446395031b8649fc1bd87d4802b02940568015099a31ea0bdc15b091e003a0adc17b0b8215a40ad8d1082f705ec38a8159001e1e443cf81990a521cbc07385fb035a0a3c02393b8833338bc19e85c10b7e1cac72d8b0b161a1424584417b801e1e443cf8c95101105662be857718c633ec05280ad09960562007c00f04b6308a0adc33d11960294056857d099a132c631815985ba3882007c159067a15f4007817b11963842007c0a5015a1334007815b0afa05244938199002a318a0adc0a5015a093c12081b1086613140ad44338b82118c2b5817a82b7056419e88cb02b2003c7088cb70926066c24341599a222fd4007824f048205642bc8149033606c46d4843302b515e60ac8c930af2056e395852882b31e7c2db852902b2056c6498e17091a54c22dbc24f0b8209042bc81b10ad915e65fa800f0c6202940568149002a3104269819919f515de05284cd015910ce19e8cfb0bf611ac95988fc8647344405280ad099a132c63d82dd1cf505ee61180a5015a05ec294846b098a38420bdc57d02f506ce3698322801f090412781b3029206c41298249001e32546e1400f8482093c0d9814904a609246e184811b6e124c0a4800f0a5106ce6788c0b0076094c12785c1048209246e181b30ad215b42318193086636dc24381591b7651ac19e87d710260e3a243c33d0a52540c2bb9558886732a405280ad2832121a0d9c7150e5600ec19e80a5015a14a400a80e718ae4cfc269846b1b6d065e32285f4801f090412781b1001e039c71785c1008e17ec0cb8c1f184614d42b5856d08c610ca0cbc0470482093c0d880e70b82065c23581b30ada1c5493f88c90fb621bc04388ef033615e20d9c253049e09041248dc31cb63404a61417b88c605ec0d945ab8bca1bc20d9c1b31c5915f605284c5015915de91284da88671c549bc843289b700eca0e44c18bf635ea243c01509a6315a21ec02905910cf6243833d1b0e0294056824f0f3e1b6c2609503050e0db48e8832f087a33c43b883991abe4ca430582d11bad13063038487067a361c129824f0482092449293b2867b121c260833d19e113062608487068233c2260c4870982136c65444e1802e4e1a26dc0a51a3a02b2260c4871b6112c64ea837113ad126e02680a117dd121e24d824f0f3e540c30384b10e56124ca5d848689631e7c12784b106da126c15495028963121c66683471a21126e05280ad093610f43b884b1068e0ce41478ca30c0e4ca2258c79f049e0a1c1b6849b096210f405280ad0ee2324c19d8ced0db61e443cf86ef1ade1cba258c43d014a02b43b885bf24ca1cac2da828f04260d1c19d8c4119da1b6c18d832f1a4a)))) (q (q (ReplayFast.packedGroup 6 0x4caa818c23d09e136562008d949daf010c76b4f2580820114792502b83ca45a279dc7b51e7540a62ee8686988748246214f41a9e200fc7a0501fa11244741a09012986f04ac61b500f84760852191d4730645039e34280e69aaf0f446ab45398b4214e2114c59b04511b0624786c0822b02cc08a49cf804a273a2e7c2630b9d366617d8d9897d71acc5f54c1b8d42306a797c6e31e5d385e3d78e16a003061c979482f890a10e23a1c743105d3ec6187802e9f370264049809f005e00ca127c287049d3e461319594906f096441b4c3784ea30da358c2570d613e3e1ed949891d70f4c475411580420452731c25f1cc5049e1fc81268eeb0f043ba469787a21a5a7c2c26324d93db64e393a89c5f0c3c0178e2e87ab3db47c283cf07aa2a0a7c3c36b296625227c2cb0307b62a6a7b6cabd17220f3459546e58dca518c57a49b1a96626c27b1c381170929ae1bf837d14d52cde59b837129ad0cae1958a499ec628ec1b88a489ec70ddc1be8af09ebf0ddc5a74b45968a29841bb8b789eab05040ad4987804a261a734c02903aa39a27a8d1311dbe11ac89241c796062bc459481c715052fee5fd8ff920d60d048884f4d978a2da41de8b82907f2b945658ae3158e20fc5674d5f9abe2eaa717c95b1c5d0b2e05f82ca9e970c043d14f498e0a589208fc95b02f5044608f811102b52a26544817a9e871edc3b94f3b93721d740bd4f2f873a0cba4b4c3f112d20fa2793c5bf26c93c5639f817a9e231e5c3b94f0b8f6210224ccc99907e13afe4e38ebe9e134fc42958ddc849f0fcc1274f078dce1d84374895b1b053c0e3128db696172c2c1f441d783ae1642766c2cf1d993bae896905d05b23dca062c243018a25226b0cd2d1ac13b967b49057059e434a144c2890515147e28f95409dc711f42f84d6199e631641678d609dbb0cc469c4c57851e315a76bc0471e353b4e386862e8a4b14940b64ed187fe056a719ce3305b638cc16890ea9d5b3ab47614ecf80a215da756cead1dad3b2e869905705a244ca49dc93b20613b26024961a9d8f0b4416e8f5c9d8b1cdc3974eb59d8a3ad416a8eb89d8b0b4416d8ecc9c6755a48224a5397ea073452949c1938238cc16982d9208d26d67a089b51efd3afe4bf83ec9d6317649644e219c4226a2756c2cd1df53aaea9290fe9d53437c16691329d371d3c33e4e998f0600cc00481b49d2f19bc1624e9185ae0b746734e858cde05ea4d9d17d13664262740ce931d6e0b747764e7b85b23de2736c2db05ba3da2735c2dd227d397616e90969cb73d1416b904483230b0c0c8875a88b7003c22d815a924b10044924e559d7e0b7474d4925831e249490a4b7daaa22df416b8f5096fb3cd41688f4e96b7456c903905c968f06143894a638bc60b1a529ca5316fa0f1c5ad4a5387a60ee45b24a45968e298c522837914a52a7e1e583d707b22a7a728c32707d12d1ea3f837707062d1a566ca57171e46545c34ab384ba2782518c399065e17ac28a4a2d956628b41c08acc945b28b45184e438aa205ea717c6730be938b611f824d036138a605f82c89c4b18146f44e2180a206da70bc7a917a938462df86f09a57181c3b085ec8e8b0ecc3a28d2a9c1b066c2164e0b817219ca3a4c7450e92192a6f2c7951bc93306660875a9c0f2f8c73845878746161cb1d4dfda8ba46ea6f7c76f0c1637a63318686945b0dd451643a18cde0e826f2c67319f537763a58f109baf3cf405b83df05851ad630586b50de522263de88889b931a143408cfa832300840c843a187420b126e1c5c12521357e5b08b451abe2c3a6e0c475257e36eeb0b91fa9b6f003c22f4db18b7e1bc42ec87129b53099410b4da5849e15f26cfd45906613666a39823d1b31366ea3d85269b33526c2f1857c9b2b33ec0bd4d8b8f2a0e741b54d7b9af63a642358f8e99db418c6768ff09b0f3c4c8cb846b2375360e3da85789af73e147c484691d2d13f691784fc86572c0c1958a5695134d2438685f486f728ec1bd8af093d72a245c749e993d6274c1bb89e89adb523474d4d5f907e2ea26aec4f9257d34c65bc808314ad34ae3a485f49a4b059c13585769927324c7894d1da4ee3a6a688c20b04dd342e1cf81fb07d93416312845c9a0334048038eb108ce403a680cd0108d611947554d019d5211a48004cfb8e1e1c2c2fa4cf585c2032c20182bb073e1e0c0ad4cf183ae1652336c66d02f533b61a0910e99d34164830846520b51f6e13187da99bf425c83c84652101333675f909708d641e2663c6670be9064601481908a9f153c2b84cc3873e0f9a660c39f02b52dee3b1876b02f52cde59b837516f532de3238ca292fb3a4c7b584671ed901ce039897c996702ec07e4cb1a8c215c2654c2630429328e8d6918b1e06119478449219d9e328c4908ed0994711942338ed48faf1f5c8994c9d834a06ac0ad4c51806231448b14c99aa923dda64bc0b7122e0b0a64ac0b501b5324e0cd9020991b066c7fc4c7b9da6066c7e447d78fae460a63ac28707e6056c4a4857c98df091411e821897eb31bc5fa8a9698df0f4c1e88aaa841308240fe815a864702dc191937c98c70d1c69d4323816e095410080710645315e0c8815a98a345c42358ef09883098c44d4c238c2e2fba60fc9b90491303e025944527521e0c3cf4c0b8eca16fa5fac3dd16f9116e2a6845a97df) (ReplayFast.packedGroup 6 0x19ac17f4cc7890639b25a5c27f1695266e13e8cc687ef00bc187899a87270fdc1c94c0f805e303a3ffc2590ffd34ae3b48d2a9b83370422c4c7584f631d2427c607109d2abe3058aae9a4b0ff469251d9a3b22ac2952d0e924814a863028196a53f4b8439f938b163501de23b807696730e0c59c52958d162b6a942d53b1d7149ee4e3821aa4ef0c44936c299060549a60668a82a4c3123ca905255a1d205ea926c6651825433619890cd065d1b8e7f0912f03ca3da2196c139012a1b8c19640c5818a0daa885cee505b2442a925c8230621490e33393eb265d15562aa815aa48310f40bd523986620cbc0a09286a4670a5418842ff85fe526a17cc2f9062137d66fa809503061e7a914c29528c11e863c687a0a44f11dc278522594fe0e0c50f521f827a0cb290bd24d257e0c0a457c8af170548269af82169f0b3e148e58076939304ec4e44cad995a459a903c20303ee0a3a902c01b28bd3d2e2a485471e9548062fd921ea3ff053455851ed87fe0cb28f4c06b08f2545a10ac6b9042920a6a01882924b90d661ac832e80df01bc07e51d78eba1d942f64f85804a475c7c24e438b82390a165c21b250a0b2a8bbc03d008e3a8a8b4c20509c12d963b28b5da13a1bc254cd17722d10f065808b5d07822a62555c245047a0852548d3fd16ca2a445554b6587b60f045b251e1a3c205ea07cc0f501f13b4e22a8ed2a3cf1a3497e47438e860cb2102c20503f2056a491c0191245478612786a29c874aa42c18e4323b91b8e37193cea3bf1cfcb1f508d8e3a42328eec5c12535476e8ed89b5936a0f3c1db8b74a3a7098c8e951db877a2c0a370cd9729e60eb41d586e128c5476655e859b156d475e10d81cb1309474e10e92851be9470e8349547206d1e863ca879d0f422a22584cb09066146ce31285f49e6f41b47d581e51e6d3fee83683471ff51ce655880cd141d10f633783a7087a1ce28d7d193253946b65878ba906fe2de28d1cca305ba3af28d0d4850b2d0de64f58b2916060de45784a0194060dfc50b49ed941627b41bf8a00a33f02ec64e415989d605625aac047007a3a9a4f5c9eb06e20dfc5aa4cfb99f64bc259bc78325392bb659b8aec91fb02ec47e4aed96522bb41bc8afea33b006c9655195a93633028c9c0d901a61e0a8c7c1a511bb170c9be489381b2034c3c181b0896312c44f4412f825e224c46e516f8a8e1e9a4bed16f12f946362b58d050abd462e01180fd0279461e651892105a23af234ac7610b951a4e187802f0d261a545f251858432133410a444f889e11542b551738f5a578275acff31c363ff2756ceb51d5945c6b0484d6986b51842b54447986a111a742d4091d0a145289ed4dd16f104be89e812f1dc145be16e92eca2cb1b241575155aaaa458249cc93925b635aa062c24b018943568aa916521aa295a8b2c38106fa2e3a8b1c3092c1145565948b03070628ea86ac37f14e12e5652e838117290d46218835117dd40d612c89d89e8f3d1c8aa4ecba1aa44fa73dce7b206a3b2a0edc02303b5211e91e890487170e2c423828488b3191c22c515380aa15da6d8c7611b6205ea3dfc26b0f7e105a8a8c07309e1453e00c816aa29309f486f5145847e09340dc425584fa014405b94090f0609528a1c413074205ea8a0c23d2451424e2298076a07f18846db4f3fa07e3cfc16b9092857f0afc18151358d42208c07d95889e973d2c0ad511f8a1217d288dccfb06d91166a308459189618a41b650f1a76e147a873c6a1223509e60958278a0830b4446590f09d57410475582db05a2439a820d041213131968dd8c651e25446e07d83029abb357424a41db8042076c495511984764a4a88bccfb06d140d616a82db2069443e335866f04813aa6a558cbd026e04d4586937c9cf73aa48314e159c2a407473d9062a21b104c20883a1286e52b48ec817b06ca3302885c2d32069442609e83349cdb0154acb4e15a03a39b470a50ffa7c6490c30a50fb90be233435550f9a5461bba879c61501ca49a2877c7932a6a1ef42df86f2a05340a418d50eb816e43a617994c8a1cb19e45955041a0820b5483550df8e4e1c8486f50e38e0a362286fc2490b7e35ba869c3d9219f433c31b46ab8cf21aaa7e4cc9310ea0d1c1688fc8a19f1dfc49850cd82820ec2865c13d066540767b4905705ba44ca136c26d0f7a105a1ddcab117060eec5b443bd95fa0ef45955003a03a400a151c7070545407683c83412231405680190150a6240727d0c2d91f4142fe7cc8e5d237541f6a8c9182854725b41514f899f1241f416e919aa05317ac814474d8e9a117a4dacb5f07862e424d9c9b3217e26d2864c53322c922be59e8b8b170e22bc5af50bf85be0c924e0cf3113810a8e1518248a17704f4487474d8e9a189285bc7650eba3652807c243201d082e10581ff02b542be10381fb02b537963ce8de4a157392c2b64f5586664fd432f455b8e2e156c23e855e827b04f47aa50a9801205a23c9c7a10f261cba830cfef20c20d0488650a78c16198c3ae868685470a8c2f849c58ebe1cfc4e284d6a14b1d8437950a38dca2cb27a5c58d1e953b4652c86db1613050409e8ed1065d2a8e52f8b09029a2a8a850cbe50b693c563dc8f14a13b4fd42df466d8cd219b2843c9c5187615e282dc383297941561248b7b0049410e37482489e4b0124792503d8efe)) (q (ReplayFast.packedGroup 6 0x9ec82152b9a572259a981c2a922c936c66d886ee8d9f038c34686cea11b0e0c84652ff84ba020c3d883832b4e4fb2494c0e5160e24a43f050f1a1e226ca735d0591cd63daa92ad4b306d21b6c2fa4f1da746495278dcf1d1e5a0b4478d4ed79e4a3b5a499d50b12654a96593837d14dd4a36045830f26fd292e3828a4a8c93181c32451d5a3aa455a788c78f1e214a16278920394664aea8d2d4d516b9467e3028c1f2b55466631084772c01454e2988940a28b14dc56450c9811e1fc2861c16102be09f401989c7233d415607c8504909f1cac246884ea02f16cc10e4eeb8d8a2bda767c06501f9027604e94db23493b3622a855c9bdf54fc94282d91d9934a694184d6998f15cca5c856c96cb4a94b0e4085810a4a346244b199476097c5814987858e0b0c33790168ea319bc16346dd95361bb453d462991963ae22eec5d90bba367a2f4c08b0ae5005600a8ddc8597262c72d8751129509a65dc92d915c5075643e956b0e8d072e2a48d28813b185c30d90c28137154431486dd0e25022e0e5809b011609341879145013a058a0e5c09b289a022a0b1c72b2aed022e0ea80d7011503c64c281b4811717a404582cb0552529c0e580250a0207540b1816104d2026c93d91cf01e213dcaed45e98396058c08981d5040a069426589b28597072c28081630116331c08981d506160aa4134809b060e0c3cb018df51d3a261c0ea830f1b9a00940af816104d249ec8e782cb004217a4a2b89c0930f08140fc8185034a40fc98289b2839714040b1808b198e075418782112aee1c843938def01161c9c3218607060e0c3c27b84d7213a48fc864802b21bd058e045809b04d246640db848d030a058a045c09b023a3b3c2808e010a0209a44c381cb011606e4922845f00e62c642d541cb83aa3b3c0b0815f130e044c64e81cb1ef5261e4c387f103aa47341348307055e15f42ec85e50b5618ac86d498783aa3b3c0b0815f034a261c2808269060e044c64e8799055e073ca028eeb0dde2d942b4934b0abd3bae0ea81cf061e1c8c39484f7213a3bac26b866d2c553bae07388b0930f08444c382049d9f07549578da90b6609a4183937316f60aba0eacecf03aa31da767c121023a3b3c28084f71dd6009430381d5060e26cc5b288b117d6190c39090549dd709a40ea81b9030606dc8e883070fe245042bb80190c0e0c2c18793030ed2266469587610a1253248a44ecf83aa09a40dc818302fe1fc40db914122a615dc7678019055e0c1c185857d0bb2178c2f2862b058e0cc44cc90db055e50ec24a81a115da3baa86dd6250de543266b789c504812c66b12937295df189422f49c380be3b7a251c0bf094619bc4e14ac596322bbc562819516291c6e319871a83ab026c0ea4e4b9c9648520eac11d03a9429e29b90c89ef70abc13d807500653c3e86d905f05a2457a700c60f2bad0ea64cc83aa83ab044c0ea8e01091a3c3c7bd8269060e0ea41ff82c32057006490143a9834a32743ad80bf075243a43c84f7b861e373418382c5058e0ffc05f8c9c9e1f380424682690e56546a77ed13b0c7e3fb275acf0f1df938060ea830702260c3c15784f71cfa1404a3982691c02172c74b83a90e8225cc746d3730af93806a39951b034a32743ad8cc1074a0ea49b58e009c5b0b7c75c4b7b850e0fccabc92af0af91dae34592fe8ec71dac3b18b7b05ee47826d9c94b19a611ac72d4c4ba8c2345c2b441d58a0207522d5c5d90b550756183830b02260c3c0ea930f004a312c305902912221d943ae8db30e560abc1278723050e2f941f986629b6715a49d986f1242a25ba625c30f261e0094305826903624abc716951b030a312c1ab87150e521c8c39590a70cc637a41d884c717ca1db43088921173e54146d98aa71ef63a3475a8e1b20554c3e3b7902883ab044c1858307138209a418784f703a935ee3a58d7a83ab0f9c1f883ff0ee21da484e9325034a591c6aa8c9d261e135c0ea81d912121a52992d579255e2c244cc492192423142851d0a324294c3e2b483e707fe1e640ad805507360abc90a943b261d35ee9f884b90b2d248649082d31af52d96377830f0c1613dc5b2489d817e0e9444e90caa6471e842af53118db648e2987cb7d25fa2bb25acc3a5243d2a5e1e583d7152d2bce1b8837f16b129365268af2a613490c28953059dd6147c57686672486397c0d04c4b89ee312a981c30b07e14bf64a58cd308ce262a979cb0307a22a0a976cd8d0606439ca7052e7860e582296ac7950f16429a966cebd1af60b6462852cb9cb6252c234898a92df17942ee865512dd4b2681f92bb9b1a0aba6d9cdb3174d4ae6319871c9d8f0b7c7a24e5baa5a396c763952c9b672a9c56b8b790d1a36ca8f6c6bd23da0974501503584ae40d295bc2f119e947b635e8a56a1c30b4487044fd99ca13f220cc03d0c061062243d1ed090d46ce33191b294ab02cc07e47098e1e1c22523ca4714a94ace2999136a55b198c8f04bb38b7616f45d952a7849e0a9292cc3731685489638380c4828f051c11c81b496db1cd45b65113a44a2ca217dc2fb19652ce68369113067244ba4e6c6bf17951b4609685330da1166e58e8b2b0b362c92405cb39139914963d5880a83a7074c2924ed387be4d0234ec69d1da53c561fe8f14857f1eb492c40f381e60afa6ccc2451b31306e07d8c1a85ff) (q (ReplayFast.packedGroup 6 0x19ae33593d0a31f122c8c753c389164f0a9b8c27d26e14fbe2fd9490a5171674945536181f64d8221ec78b0879095604582548d83122c36041158916045297dc75125f5447e23c911ea73f013c9cf5303855a4c0a8a8c79d22a13b361f094208e1b1c347664ed788563b5a17dc06d05f54fae33392c299cf0c3c673411f861e00bc14383f30f6e047a8c6c05101b62436100848b121942ee652918c9f0b098c7c24393880642ea1c8c391072547fe0a991fe86a317e41a850df8c0e437a151c40105450316a5980c4a2df45bc6e14e118c1e38428a1c3fd228527163ae89c4a53f16b494f527b804a49ea46ec48b11b910f63cb843ca7cb122c75451498c0e452285bc60b216d4f5622c8ce4a60b23f416352ed804a098c93d51e380aa478a0cbc64d032d4b26971883aa38f471c2fa829d066149c63d089b90ae1490e280856aa32b199c6969194981734b460586db05e6490a673c5170c16199c13e8ce71cbe34b43ae87650a1217d436d83072485339e18385170c16144c67393b32611339e13e87b50cce1d745f2824f02420aba169c9c11ac22bac1698ce6a4cf0d0c46542338f5608ca822cf45208a0b4c30652198d0a254c54451d78cc21a8a699c2631a6545e65d487b116f144ae90c9444a253182c3434e1ba4ea54d433946a780be00f42ff8baf08d61864433961b24ce42e470d91e50d4e097438c8c4ca23f138c71f47438972208a1acd22f06b24c1c3a14e8d93a245920e5c6d9039539a66c690e72b064bb267ac797190e30ea5e5c3bf04412db60c583668b5344bc8959125220a16a48944ac5952220ec8bc419fa632067a3edd34b1e220922396c78d0f2a1e749ba448b823a505439684ff09151cb61f9828700a231dc15781ad022e48140b447258bea0a7467d46b38c161acc8eb46b58c0a55ac39286548bcf13f4295432d96da179a0cac195042a1ad4160c2ad036d065635a8215036e025c13182150d6a06d40db936f24ea092c19686511e0a0f8c1ff95350e5a1eec2df95fd1b121c0c1cc86a502fe06140e6808b005e064c38a878319ea030c160857d17965214af1942f22a22fbc0ca8b9f19be2b141c4c3472015065683f87db161e337c7928285102e21241c48ac71646065458b4befa2b237645cf47db911e50ac04e90032c4653b416e94a317dd1cb635a8215036e025c10a82630d6a06d49b7927504960cb43288f0511d2022c67a83108ca3022c0179192865b073439642ff81760bfa10ac16102be1ad40e683ff04c6022c01785df00420cb488f82151a2e1c1c15589190e5d08561ff81cd065a14a410a82630d6a057c0b085df0166472c769808b005e1f6c9a88e8d0e9239a436d8d38865b1f6c13183ff039a1ad40af81610bbe022c8e6832d07be3a3432886532592306c2824e8da4ea49c473447db84c60ffc0e686b502be05842ef8215016e02ec15d82c127aa3b4c4b987db07c64b24a9a8e8d26094b2604586510621177e045802f05c626a210ac6b5039a022c01782111cee4b242ef832d0756083c108816102be07341ff8263011600bc07b82bb042a26a21d5c08b06210cb60e6832d07554b260b0815f0d6a07341ff8263011600bc68b91cd12e624ac07b80f919660aac93a93ce8bbf177c8e883ae8bbf177c93a4e2586221e7e17782ae8e5b3b441d947258e5a1c9471246b5839a0ffc045802f0d6a4f9435a84f50116098c0e6918507be0c4435a856727d615940e683ff04c603ec4118be325911ad62b393eb039a0ffc131808b0f3e06b40d2815f02c2327407b850522ca14140e683ff12560bec40393510d6a380426b821113811e7e2b3808b0a0a07341ff82630f3e132c26284cd0b664fbc5f1916526e60c245bd53ef92ea07341318567011614142b283ff1b560a3c1848cb30ca21a949f68e5b1316334c30b8ed717dd4fb672d898b08ca334a3cfc567011614140e68263005e085c06991930f3e25d41848ecea7d707341ff8263011600bc25e84b9042e06b40af8161193a03dc07c80bd01fa14140369164a7cb057c0b09344a7af1b24887914909d24f461798f80848f090c1238cc08aab15540bd49c3938642b279dd5351e754f1ea338ffe84671a3433c823281e717d44b680f29dc71e5c7719274a787083c9ded18f1d514ec611e824b03694eb60148019057624fa9d3c5ab08b938361a38e0ca74311d4323539f80d611cc0514165809a06b40b2518f8356463a9c3c4752c15029e4548237014e15029c1c08b02be46728c7c08b231d4df6090946c818303047034159840e05648575379809648ac3e680b30a5239c29bbca8915dd4dd60bd85cb26d6087a7b1d57312cd0e0e534838314d63d8a1c1cb2907062c029b8c96d29c537d636d8df526850bae35e82eaa28f1b9c32550d78ada1f124c0d0d71302451a9b4c74128714826904821ca6c34bb4411535b853218ba9acc29706214d5e9998310a6a725b418853498396056a9a2c0f919392be61dc8af8a6830b2416185e30cd6100c124533385ea0aba17fd3a305fe05ea8a8c24b22a14cae2ae85590f1a1e542ca87a2a4af09640669256a6532f5c9c28abaa64f0d841525325834244f43e25135a26a0c4288fc1a30b9d1ace3db86070eba19fc3598c0b223d4c3e91793f1273d4c1615786070c864522945c1c12515410e865833300523b3a13dc28707e6) (ReplayFast.packedGroup 6 0x4af404583e907ce16cc131882f048a01b43b0823f0f6a1c1c0178579049e096c5f28699100e05e2417c23f0dce432a414c3f1032a0fa2413c2632acd202e11e95668f97345c04592328f2708fc13185c304e919de55f8783091e4a72331c23f02be05840fc93448cab0bcc98446399caa3c4a2ebc23f11fa3a62224c23f04c62f0a21cc23f036e025c74c401f8306007a20dc01b064e3e1a1abc23f0a8a0d5a18bc77107e109d613189ce84e708fc30287270e42190c3318be51bd105f68f591d3268504c67d580a71fe601047ff84c90261029e21c8ea7054e3ef40208fff1f5618e40538ff504e63ff4031c61b00c6012413a85ff0836196c76483ff1196219c33b82d110e647942eb8827089233543ea92d906ea0c5c0be884306b5029e21c8ea70caa18e47d580491f7a01047ff85ff1fc210c411f80a708723a9c23c806b00823ffc16e8f23288a186443888691036231c1c7927f05a20ce438a8ff91f864e9c7e981af2b8213ac09e4273887209ca31cc4391d4e18e432ac2ad1ff918e67d580411ffe18e41688fc28c7308fc2328ff51ff210e4753806b08c6029c0208fff004a18e427582dd1e46012c05b94451eda2f8a31cc23f08723a9c03580a700823ffc0128e3f1b56178c16e8f23258602dca228f91275110e67d58ff908723ff40208fff05a23f0c16e8f23016e43a43538fbd05de0c743a8823f0bd6176c2e586f0887310e47fc44db847e3c9a21cc0411ffe17fc364848d1fc2181c39582a90caa3ef4310805f1fea119c32d88cb2172219c1b98d7682630b7479140a7823a3c8c0208fff05ba3eaa020c23f02623ff47d585fd099e3c8c020843908c6029c7f986c50862232c7f08867059e0ce48f28fc30c164b547e985130db61d944cd80e70c71029e053882f1d4d10e60538ea70872136a35fc0cd1541136e3628fe1047e3fcc7d584cf1e4601040988ffd0bfa009426d84311196219c16791e51f86182c96a86670a2603cc2fa80e70eca18e63088fbd0c4a0ffc7fa83750fa9136e11f8ff3099e3c8c0538ea71f5604c47fe8675004a11947fc8ff500d647a430592d50b960b3c7e193c70cce1d949bb40a7898e04c47fe8ff308d601e40534131898e0ab415481311fe509ce1568ea682633a9c7de813108c6119c35f8ff527ba3fe2098c23f1f56180c753805f0cea009432d88cb2172219c8f286bf1fc232341b9872b0faa4f1c7fa847b0d65029e7d58131014e3ef2098cea71f56196c438881b2ab200942678f23059e3f0c09882ef0cce0084014932f1fc20ce430591c71fa5029e7538baf10e22d541398869118e1f74433920d23ca11ac2fd8675195632bc02f9143189a327c31c87cb09b61ebc37d817505c2038c05390ff0f263c8c26193bb1fee551c7e14793859e20a2053c25d0f5e219c4398ac118e235449f180a711c917a654b8aff07a22a0228ec4f71849122e11f9304866f0d0c19b83451f4d10b604781b088030974acf93a4864b0c948be43f38d765432169c08f012e25fa03bc49100ed08fe20082d3047e0fcc1438d41055d100e71c8bdc880331dc39584028643202c5238a6685a708fc2408c76851706b41fe4289811e025c019423f847e0a24169828b0916320a169c289047e2bac6158bfd051208fc68c82dd1d0d0a261448c31051233bc16982dd1ba50b4e1448aeb180d0a265f88bfd05120b4c0458bf10142317c57b808b0642010c352819307e6586c63b8465035a0b7466d8e3b068e10b4732854508010c8602186a507e6586c63b84650bd233f4647940f19d60d3c19d8321080313d46d543218a76151468383210da620e428e42d3847e0fcc14382d3055d0ffe2fd93b887fb51a4a3642d3847e10041fe8a3f0512031c3c982d307fe51a49be43ff87fe0ff41f383e90ee22752575c23f00f25132169caeb1a5a0b4a603cbfd180d30c6145848b18a52ff60908eea85a72bac33a82d305112fc611f944c85a7031c5f882d295d72bac0638bfd17e234825fec2df05ba33ca575caeb0516122c62c82db191117a62328c7719fa01aca364289a2da0a22201c48d0bd2505211fc23f19de100c20083fd065508fe8c0823f051104ae0958156847f08fc8c082dd17e30b646b08df68807022ca0a424d8db228d211fd18118be0ab4a0a930301fe08fc61e8bf11a8e0fcc02f83ff0806348474894d3049a0b1211fd41501fe4c0c156918118be0fcc1ff8403047e0a2416e82cf1862360416287cb049b118c6e6872b18ed08fe1569181282a03fc9818c5f049a08fc201919505120fcc1678bfd0f96118c2338c771ad24f76310872b2b5548b63958572a303031c8b6c48b051545462a29484a1c3438416d82cd1f9d43867dc82d51f493b96772916c9e5b43847ff8f2d03d2409278bc1e51e2d450e235961aa1c343840f381e31f3d43867c181e52301419626b84f527b940e626b84f327b90216234806101093b9677282db21c13b9681c82d520c90d761ae882c9d8752b48a14ea98c6e19e43d5922c9c5b3a3c7168ec29b5f58243ad8e97295a45440bd426d84da0c2c1f3426d8116294454a8afd029a4fcc1368b5f06fa36bc7f083071d5232f41618ee485db1a3417653fb8cf22dd29f9ca9507ae2bf29e8c5f512a6198c3b94c0b8f3e0b1a17fc34d054903ce3b78c0a805700ac079425184a20bfa123c245048d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b6447f8c85091a181c427872b0ebe1d9c3b885690a1200942a387ea91ff17ec26584b9191631b4adf920d10ce10c45d7846308ca2f9c63391e90a8a23fc2e58568884311947d28420a1271314630804720f712e463684cb1afe322a821c5bd0b76483a81fd5bf1c05243603380651219408646393ee9f8702e405b8fc2a03721cc7a54d7f9afe56fa7ffd5d111053ff616e8d029ff716f42dd94649ff319e40668a149fef19e455c4ff585ba34527f9c2dd1921169605585bd0b7256e42d24fd78a8a138c5d94fd585ba33e27aacfa51ea93f4e2798bb09f873594ae78e029f7b34dc1558c109f5f250461f45a58b7216927d5d5bd1c89310e2328c4328653e9690e94329f2316e42d88bbe9edb1194a194f5f819a2ab27aac5ff08613d2e2de85bb00c2119c22240c1817a0302761d2132b7d0c7e1a78339063d0ca60418329263206721aec35d11c12d1e1628ec30eb6178c2f58183168d3cee045832a9e5331bc7594f27839a0f7c10c4f239d664aba78ec53120353c5e130957a9e270ab46564f0385b60b34a2a4eeb9bb2588c19c89931fb103d6045802f02c2068c22440f184c6022c017824b00ca03d40784eb3811600bc04b808f08913a9e045802f09d601ac2244e998f06056a748d0fb131d3a1e0258e20926f028449b4e658992125272ac1c10ffd32fe0078cbe9c8729a4af58ab093af00cc29189d685430a848494e3b860e2b7271ccf5f14d138463b780250d6518be9a5862f1b49381e63282dd29bd37de17b83109bd3093c95385f512da19ca6e9cf1b05ae0b747d24dc3a0423ca416e8fb29b6f1a7c1884db19d663c5c7504b1f837e0e5234fc69f24d92c5615392f1014527be4f78b1f16024ffc58a4daf829a04c211fc23f2431369611f93d09b1708fc6d74d81847e44220e5c23f03951cb611f872c9aef08fc9eb4555847e15526b4c23f2151177e11f85de9ac308fc7034d51847e3cea35ac23f0d691f6e11f87da8d6708fc3594d47847e4de2696c23f240d34ae11f93bc82b308fc0ac40c1847e030247ec23f11f9348611f8db09a3308fc9ba4d07847e4dda088c23f0221341611f932a99fb08fc8864cf3847e410a677c23f1e3933ae11f919e96cb08fc5b2484f847e213a577c23f15dd336e11f91a499ab08fc9564cc1847e430a5aec23f16b91d8e11f876296b308fc5ac489d847e2272657c23f243d32ae11f91b2832308fc0c84c9f847e490264ec23f1e95323e11f91dc991b08fc8b44c89847e4782641c23f1c85081611f820498ef08fc8b74695847e1a52104c23f0411317e11f90ba887b08fc21e4c59847e38423a6c23f0e99315e11f90de98a708fc6e14c41847e432a61ec23f207d076e11f81da986308fc8a44c2b847e443a09ec23f0279082e11f820a983f08fc6f44c07847e4b525fec23f215d19b611f866c97e308fc84e4a89847e2a225f1c23f19812f8611f8c5697bb08fc781445b847e116a5edc23f1d312f0e11f8d2a975b08fc6db4b63847e32725aac23f17c52cce11f8d04961b08fc6d24aff847e310257bc23f183d2bae11f8be0925708fc4954a97847e2c32073c23f01cd003e11f800e8c4b08fc31247eb847e1faa35bc23f0d6d202611f88088b9708fc2e54807847e201a3d3c23f0f4d1e8e11f87a28f3308fc3cc4791847e1e423adc23f0eb51ae611f86b88cbf08fc32f45ed847e17b22e1c23f0b85170611f85c08b7f08fc2df45b7847e16da2bec23f0af915de11f8576913708fc44d4529847e14a2284c23f0a11130611f84c0892708fc2494433847e10ca180c23f06010b8e11f82e2851f08fc1474249847e09224abc23f12ad090611f8240801308fc004417b847e05ea0adc23f02b529e617894cc94cf08fc9a445838b06135a4eac9d50f3e35cca14411b847e0a942be811b01d5291e80a8dd903364a5a4eac23f04fa1bbc88787270c9616fc1799428885347645998429177d266e5548b63175a282c7c58ad8916308fc9fa85c0908711947d748399a6a45c2405cfc10682431a3ebc339068e3f747ea84651fad074e014936b0de2074c25a47cb847e3d54014918a8e4b145469446f587ae0554098464f93ca033453c43ab89924b2a194c25d264109ee91c907a84a708fc37487b5011600bcb1285670aca094c13d817b04921a543a0873d0be239dc1888e69059238a437a8e07055d09ee194962484a758942b3808b005e094c11f962504f61a5473b829907550ca62b3808b005e094e4d68504828308fc1978a590e82008c0bd896d17b5047e08f8e770f9608fc0a087070dd24af436d808b005e094c3924141a57a1b6c6b7823f257a0ca429f801b0282008c014926f0db6047c73b91db2c72060c68b8707011600bc41c864f1b12363418d8d730592202c5f184490fae46747984839823e39dc3e54329a57a0ca4379894f047e210c303860f0bb6176441c811f1cee06541ea8d17257a1c1c045802f24661eec3278d890af248c42b283a7214236346288e7b13822c3c41d93bd1ff5210e08f8e771a2e022c35d923290734af4194831a905f1dbc0bcc23f1161047e68b92bd023e05e4153926f2c2505e611f811f04d61ef40c18d17257a1c1c1cd8d8b1f26056c12d8579061a35cc27691e0823f060c68b92bd0e0e022c0bc81950652362c1f88d8312d600bc37489ad023e14120bcc1831a2e) (ReplayFast.packedGroup 6 0x1b6c94d940509e6221c2f384bb002e46640c78451062609fc0a487810b7a08b4113877b2baa2c5c28084ad141a22d487a8be516fe2eec1e78f8f2afe1fac42e8161107a29941be834a916b16f458b8785044e1bbc5dc8ecd16fe0dfc59a48878f0a16f411382310ef615842b18bb914ca57548168b1690db16e42dd886c887f10fc15a842b097249bc36d91d104fe05f400b804d110e1c1c44c86f30e821ed46c1866d09ca256c7a9896d1f0212ec65148998c16181c744846b1865221e23186db27664d942d5860b2c02328a0bed26f0db647ac0be934307c60654377443f897249bc8e885b90b7610fc436d3f10dca138c5968bc68dcb16f42dc8bb4887f0ad425c80ad24de1b6c09c827f280a1b9425384af087e08f4171886d23960b5c05283e317fe35bc2358d7c90db474436d929b0e2204e40b3816b01164a3ca66443fa3a21b6c94d818f0dca118c0ad843f02ce06ac22c85e6887f21b402680170dca474436d929b031e056ca02827f0b7a261410193f7087e29945bf8a0d162e020c1be8c0890db37d48f5470d89c62cb22d3c6d92815168e05682b5008611947aa42b5815a0ad42d185a7096e131c386942708c6380435384c510da221c16e8d150b4a340a443ce830b4a394a436c60f08c647d400d886d0a66221c45a86d9252222dc2a2889908d20b74aee48b785ba39e245ac2dd1ccd226616e8e3c910f2fcc6878d0908d21b64948854519fd1c3674482dd1a35169e2d184b7015a1c342d388871bf20b646914887898e168a2d3c70d0b460ad405684631c0213142d382df1bc51c362d182b508c63804056870d098a3ff42d3c5bd0b7231f416e88871922345445c81e50b4e1d3c4278d0e8e1b1b2438685ef934617bc1398dcc8e1b39e43958bc3109d1b4eb0582ae8b4702b43698e0f0b46384c056860b0976380cade88870d8a22e43868879980e52d42e594668e1b16e43a7876f0b4e07a46ed46cd8c161d94340875d1a0d168e2d184cb1c3d168e7ea80ac856b1c3427980ad0b461b343868879113232d43c285bd0b72089c11a877b176a073c45a8a0d0b5e0874a508217076a29941338b7f2afe21843f4810b0336383c15a95d8916b168c366870d0b7a32d4045809f14ca30440cd8db4913332d42de84f3155a078c0f285bd1c26376c3b88bbb099613fc2808ff91c3d21e645a870d8b762e8c38686cd0b4632d45538b9f02aa2c3a386d5cb0d9a16f42dc870d174a2e644cb95e9039e138c22a8aaf09ad1c3636685a3188e02b42de85b9174a2e644cb95e9039e528410b823d0966182c36944b389661a3c2f1870d09e24c8c2b985890b951b362d185bd0b7216ec30786cd10f2166425b8899174a2e645d189972bd2073c259868f042e115481848998b32311c2378481113222d62798bb29133183c2ac959b0e3d21e626280ad1a2a131c16e8e828d9b02b426384c50d9a1fac0f2886d9fea3a0a3f5c5bd154e13cc55646cd898e1a9e7f98cdc8b4702b42d186a70da6168c3538cf905b20b3c6ed8dd11ac91a9e2378e008b4716f42dc85a31bfe355470084b7098a13cc5da8bb325c233949378b671692364c18a8b168b47168c366886d0fd61a9c70f486d9ff6410c7de47eb8b463f52366c5a30d9a1b4e7ea8e1e8d9b168c70c94330d4f1a9c25d8e028d4f21dc44295bc8b47355470084b7090612142908877110a3eaa290d433208630b2056c7eb187202b463084c71c02322c25b846308de120c6368c67190a3ffcadf449d8da604cc62e40ad98f202b42908be6815b31e43f580ad109e321424e8c8b175e1a9c4338c4510e648347a595bf18ce4e1c63645218fd630e4145c121051502b63a78521187e16e4024894120f621b40568c7e8a43127464585b90a4221e43038c85187e168c639853118fe16b43b88b2518b60d0c62a45218b7216ec36686d90db631cc6278531026631fc29084b911323e94636487990f2591c64248798e9e127464585ff0b7a16e42d18c730a6231fc25c85ad0ebe31b44de8bb523e213cc3478ba50b9618cc5e745a38e9e127464585ff0fd630e42dc9405146a16b46338c7f08ca50cc43c88731172219c2d388bb03ba05945f3449d8fd630e4305849d0b461db43ae876f0eca31fc012853118e64d5436c8a350a8e319c6d28509049e321462285fb08ca3fec00184bb18d9168e24e860b0fd630e44278c85099631fc2988c730db2507c51a87151886319a24ec60b093a168c3f58c3926aa1514633884f283e32142b08465173d168e24e84bb0fd630e49aa854518ce16e43a7876d1f2231fc0b285a317ce406c45a449d8c161fac61c85bd0b7216ec6398faf10ce21cc90688950a322f7c28d85d30b9a1b34627800d093a09fc9d9926f089631b4ae986f30e521d043128c668fd71fac63f8c7911fe3214246884f0e561d3c7088c8b116e318425b8c3f18da18048f886a502c522de2dc8537008e17fc45b48ff8fd631fc47f8c67213a318429b8420a13b16f4a138be7098e12dc6388c8b18da424e43b8fa5910a56fa47fcc790fd631fc23a88ff0a6614dc6398c610db21514908932c91ff23fc5f38c7908ea3e9463084b7098e31b461f8c8b2b7e222c40d885118a93e962358b9e91ff31e43f58c7f0b76509c6308537015e219c44a95bb18e615145de47eb8fd6131463047eba12614d40238c7318f2)) (q (ReplayFast.packedGroup 6 0x1060be82b5085607a497184f3094e13dc26b802f0c16301c0ea938b0b1e091458d86d90d1e13c40f682270aa2519c60f87bd282e0fb402042278f0208b42dd8b6b2b9a28445e4936127022b7a0f6c60b0eca1a0431285f483d305f405685bd155a2edc0668a0d011614045328227097612bc0f6867905ae2eecaea81e902ca0ad421595f3029e1da464d8ccb194a33ba113c5bd015a05f455680cd141a022c53281e9056a10ac3c0822d0ef6135c020876f17761ac4aea404182ca0ad421580ad1bc60104af985a51be107a60b280ad03c607a466841ed82ca02b466e81e51d0505f60b2817d09ea07b4265821d044e35344d1422783da0594265821d0ede0ed433a817d09ea1e1c3c085b90ef62f345e887531206233431b41ed82fa13d427982b5085616e42dd81ed0b5e16ccae58bc7179a2f445df82270462213c33c8e892a2211942a28e3c846319e473c422782ca19e466e41ed82fa13dc01784f509e6059415a842b0b721dec62384d709ce138c253834b09522e945e68a1303da1574acd8ce50f422f3c5a886070c6638140d08eb314d907b62dc817d094e13d45e684f3174a0d2c27184e709ca059462387870f0a1dec0f681c9044e556c5e742278e0a1ca43d3855e83db16e40be84f7142613cc5d281650ef6085c57f826714da2e2cad28e4b16a1065e0b282b508563374a8885231cf245444278e3d031b1194744417d8b7a16e45da81cf02ca05f425c821704ce2dfca508a65043a0ed4118877b031a398c58b418d8b7a2ec42dc8bb502ca52845328153162d05f62dc85bd176a073c15a842b0b6216bc194859082cb06340be8149056a10ac3c0822d044e1dec11a86d92536059418d84f309ee00bc1b783cf09ae16640cb83b525a249943fc84e919061ef41198755120a241c400886303da103454d4233845a1dec55e8a19106e2e420cbc17d056a10ac1e784d70b32063411a86d925360c6c27984f7005e0dbc27a8165087e208c22895e7032e2af454a8ab9046629ea228d1d119ca1bbc2b28166887f063411a817d056a10ac36c929b063613cc27b802f06de059421f95e723a2059c08f86ee887f063411a817d056a10ac1e784d70b0a0c6c27586d92536154c0ad84e91906166427984f7005e0dbc27a8165032e2af455c843f082a505a21fc7870f023aa21e7c23502ca34321b7c13b0db216bc0e7825b09ae182c2d38aaf239e472c22a84b28637059411a817d056a10ac2de8bbb06360ca668684d6863716f45d8818d0f0208b4113877b0b5e2ab47c78b1682cb08d436c929b031a05f40a482b5085616f42d8873f10fa16b4121946309ae49bc30585a70eca1a0494f80e7004a1e842fa836f151232ac28495b30d1e05945a4845112422e6212dcaff02c203e211ac17d031a0ad421582351972163c26b86d7063508d60c6817d260e1e1c3c085bd0b3216b42d78197155a2af454a84f515720f1c7544197831a16b42cc8149015a1e042de822d044e1dec0cb81ed100224143aa8bbb09ee033450c4197831a16b41e283dd16e906360c685b90b7a13cc5da418d8b72063453685bd176a05241138231046a2e9427b8329142506362dc85bd176a16ec5e394050f0e1e143bd9615179e06342b18ba509ea556c5e6418d8b7216ec5e3940502fa02b48fd91d11c8a39646ce95bd23ee12720bec4b9029216f42dc834b087e2ed40be8b49032e096c0c68a650aae1c14a34816708ba30640e7937302da1ed409d87a6831b096c21f808b0a0a065c2dc85bd176a2ec41a58781045a089c3bd8b17079e2eec37793731f1e15940c694cb155a162c57f43cfac161edc39f8625223e459212dc197087e16f42dc8bb5095e267c1a580ad08a61404506825b130a3d7a12dc5bd087e065c23a817d1692299458b83731b89065e21f85bd02fa2d242dc8bb5097212b4257899f0696052415a842b032e11441e786d90276162c12d8a650aae1c143208777009a125212dd3910f42181c24a81a905c5065e0cb843f0b7a05f45a485b9176a12ec25684af06962e642ac825b0ae6022c0d691650a09096e2de8592832f10fc2de817d169216e45da84bb095a12bc1a581971732156412d85938e561fe453285931baa36e42d18dce8b2716f41bb8b7f06160c34282425b832e12ec25c834b087e16f42dc8bb5095e12b40be8b49173215642b9808b034a06ac2828a0d0b2654c42c4858b16c624ac07e825b0f6e1bba2c9c5b90b7a2ed41a580ad0f2a151c6438f5e8ab316f44cf82b50ab229949c887a10c0e39e471585a31ce515662de899f0292155c3828e2b0eee119c0268c20832f10fc2de817d169216e45da84b9095a12bc4cf834b02920ad42158451079e1b640cb92c1021a12522abc5bd1772089c3bd871888a316f4113877b0ac615845328719177105f61a5817d242910fe1a585b909c610fc2539405165a2d4221fc43f094e501221fc4e309720d2c0a483cf094e138c25c834b02920ad42dc8227046208d427984f709ea12a45d28a13179a10fc2af8185065229b221fc5b9174a2efc4de842b0e0a32943d08bcf035a181c31995ed29a10f3e2dc82270ef6155cafc85592ca61e541218593179e1c64536434b8b7216ec5d984a7178d05f625c91d124de10fc2dc85bb02fa0d2c9f886e50e1a2e821a5c5bd280a129c5cc417d887e4744937817d10da) (q (ReplayFast.packedGroup 6 0x440348e6100a608b473f853108ea2e7a008c0af045a11d40348053000a01e4020846b0da6003472481d5099e3a0a006c46b007a16f42dc85bb03ae14c4477892710ce21c4434920d112a1f74463851b0a32004400685d30b9a021c252927f070236f20ebce4103aa0ad2057c22d08ea01a40298005008216f42dc85bb1a36342468a846b046214c46488051172e26545cd8b9d08ae138c0eb4069800a01e403482331a1d01a6002807900d208cc6e2406980a60014020806922a239cc23588cb068e0ce41a18ccb1b3a488c6f6406980a6001409d814500d20e3c465881708d621247398cd71b4e246c057819b12e2354a034c34706723282029c00500f201a4029822d1c26089c704823392360aba113c06900a638640028cf90bfa36d40a18cb5044e04e46c78339093a50fcaac422780d2014c65a8db519f2010411383432442376a113c06900a632d402080511c32001467c80792ab220449068fc31ef5050e1a3819b025a14cc69d40af845a11d436c854522a23f5c293802302864b5c758845e80a701040298471265900161138003008216e40028dc5181236e408c822d00d612f40c68dcb28de36f40d78ca7099e02b429b8dd51b7e2d34add4005844e08cc2fd8003000a308460b8bf3045a309c057881910de25048a98537183a09345f640af80820e3c286833906862fb460292231819001611382330bf6000c02080051c56343c23c8119015e222c40d838f0a1a0d0c6658d471bd902be02084bd1c8a56fc0be40058466089c0018041000a02bc3608cba815f08cc0018227000a33fc0208851103221bc0578537046b133471840af844e02bc11940058082123c08c81e3005e012c116806b097a0634a378033032606bc2678125015a00140238235211e340c6bf8d22800b010408c802f009633446488cc50a620012056c48f015908d62fd8851068e204469d920d0a6e3924adf8e828467089c00180411ce638dc6168d1b08ea08b403581190096180c73f946f014600bc0f18cd7032600cc29b8dcf024a318a113c003008201a411387371bfe33e4035823328de222c65a8db51036214470c42278006010460b8227182108c629a924f11dd089e307846f24a50756761842e831b11e4035944482cb181c3109470800b000c02085bd0b7216ec25e894110ce483444a851b0022049424f803300d6388a001c165000a000c73984651eda21cc68788670cb505f62678e7882cb000c034c0691c1d001600180691c1e010425e817d0006001443b88851cf256fc72240058c62000c7a58ffb02c9000e00286d92c8e000c02081d5099e01a40c641d5844e01a40ea8e03212608c20eac003044e11942ff8e4d2b7e222c441881b23fa07546e7850d1a3506360c68e1e800b000c03480050082382423284671cc230740be82ab1cce350c7fd8877110a56fc25e8e408007001403480031c12089c72082b5046a342215ac041099e399a11ad5bf2426196a113c4bd0081000e0348003044e30448218877110a08ce02084cf097a40fc70f4227800601a402084cf097a387c70195bf110647f47fd9433044e34da0f1c0b3016a3582001c0030db2078c2fd86171eda21cc4628d130de1078e0f1887310ce196c60a8d1a83c716f42dd8f4b1ff61114221800100b2171421888711036075411981e31a360aac67142339ff614841548bf883c701040258119091e511401781a7035e170c465850d00660d040a28d84800717dc30380031ff63db42908d1b03c6196c43888d31b9d000e02088730006219c32d84bd1a05065e2478b550ae501a62648040800b01042648005032e01a465a4197832e001409695bb112e47f47fd8d3704620aac0be8c111c3e36d40cd8cf90c02318a118cffb1a6e16f470c8c71054e30420cbc005008201a40cb8533099a384a116c4cd008101a60028e0f0a0e10ec02093c3045a127444f8897103647f47fd8d37046208cc0348c10846716ec8218ac108c648b470c42318b7a16ec0d68c111b6a33e403083390076112c2e28284845b16e42dd8d8f23a249bc59693f1178d089e1558e18832f01042648cb4800b01040028531032e07a62668e6e832f00142988535032e127444f8897103647f40ea419783d23d2c4398867175e01040cb93c31cfe368c303872b2765065e0cb804083d307a40208197035a010408c83fc83d301045f693c3184d065e2668cd0800b0014433887110e6225440d8f4b1ff63db4add81e8800b16e42dd81970a36146400285c70869065e44f8897103647f47a58ffb032e3db40f4c16503ab3db47fd81d5055a078e0208cd71aa601a608c806883ab3d2c0ea8c2d08ca14820eac6070e5605f49d98c3317e6302460280490672547a0cbc89723fa3d2c44f881b032e05f46198c090bfe14345f94197808e108444b91fd113e206c0cb8d1b1b9e180c28641979ff60aac0be88bd1ab105f6267804082cb30846a482ab1ce502b62a28dab09d60d5a020c5b9008205f455b80ad0b7a2ed427b80cd142501060be80ad0b7a01040f18bb0808301042658165015a1a9c0ea80410b5a132c0be85bd0b762ad455687eb15622af40cb84f51fed078e27b873883ab02b42de814f03c6299404581d483c702b40f180410b5a16643c3878109ee13d40668a191d522852020c041061e05f405685bd09ea2ab40eac0cd1419) (ReplayFast.packedGroup 6 0x4004a308f9b252215b40ac94ef227a0e0c6568cdf05b6223a217d3512852405a1fed2a30f3e0abc18885dd0f6e0d841e7c6bb02f505a609c816912460134605423184c64b0c4b98ed0812301d49d940778eda1d943ae876f0c16043c0bd86b7099e087403b86db24de02347699289062101de03a810f00ee1dbc3b684cf043a473c1e783fd046202421fec76f004a182c3ae87650eda1b642b9929b195656cc6d2423180ea1d743b2810f060e05ec35b84f719b502463ae8765021e1dbc35b809104610f3e3b7875d0eca043c0bd86b70c161404118808d0db21b6c04842318a220c42048cd3f0eba1d94087817b0ede182c35b8655276a1db4267821d2396473c03b80750e9e077417b86a1266a248c61d8305147e131c66385a923aa2bea03bc4cf0eba1d94087817b0d6e05f435082f70ede1db401291cb239e08740eb808b24c6024403b82ae82fb022c664410f8daa182c37880758dd201d43ae876f004a043c33f89b90d6d043e3da80750eba043c3b78025026b17cc0bd410f80ea1dbc012875d0eda1b9c37487b5011a26b4664808d0116099406b901727ee473c2109469039e14040be90f0813b0c3c017895a80eb04d408783e3053e027403a92f4821f027409a87710ec21ba411a87b5045a15e41f1810f046208cea1384d684630abca8789b907fa19ca087c09d00ea04d41f180d5a5064bd2068c0170042008c2ef94688197003c230409d80ea04d43b083e307ca0ed437386e90f6a1c54063820d040e07ec06882e1011a032c11a822d0af226e438287030082503418380d500960a3c153802b157e028c6a695750992118c2798479013a27bc6ec8a4916050276775809d2856480480140d5826a1ed43b086e90dce0344046822d046a0b8406589b90f3e08ca068c13503f6081c3b087b501a208b42bc8041161a332408b82ae81a304d41f286e70dd20474017895b062101d609a876107c61b9c37487b50e461cac2e58693011a332403a826501aa0344087811703f631041578f871619023617080cb12d901d609a87610b961c8c395869304a61dc43738cc904ca108403a8945135a35540fb826509ae044c5338cf480eb1cac09a87610b961a4c66480750242543a03ac72b026a1d842e58693199209941e786e70ee236a40e787a504621c8c12984210f6a26b403a80170a02317a03ac7711b5202340e4823100660abc03a855f2485108600c8be8853f0bcca5641358f6a04d42d99368826b04d414f901687fb1e7ca1b429f826a009437386e90f6a083c1fe808b02c20a7c3af817b12da256c664429f804a1f6c976808f0c860a7c15743fd841e04d495187b5004a1ba449193410b663c443b987db23960ff4700850109fe49da1fec9c524da1472107c5b3269504d601286e90f6a0ff4107934b0ee61f6c39e81f50dce1ba42109147054e010486d8ee304a604d2210c20100a2451c02082af04a60a646b4810f19910ff6210811d2546009437482a900820c4414c83fc884310bc95180250842047437386e90f6a0abc39088090622451c4b6873d0cda19ca210c42f022e009437484210b663c4463783031992451c0204421804a1082217c0250dd21454210c5e307fb16cc3ed43cf848a2aac3b8821687234aacb278f288007000c1c8436f80062012093c003024d0d5e00194008697000c9d54237800608da194c0030fa50c6e0018788856b000c45f42ab8006203a11ac7690ec205ea119c4bd0ce508c68078771188d08b612084da844f2d2c7c3421584c6085c62382451e4507a6033939c83af058422441d58d021a0c3108cea82fb022c1878c5f11624aa209ad469009a349c0518135022105667cd942e82772eac5048aa716f21eb4057cd5704561a5a034cbab154e16845cf405387e255c418789c1233a132426691c11dca04c4b248537173d0106020875f0ec20c3c01786e912a649d4373895b00a61b0424781e32752593c6378eb3054e06342f840538dd20c3c017804112a6459414e86e90f761b14187802f0dce256c02087610ebe13243a087951d0a254c8b2862d2472014c951873f09fe03640698e7b00d20804a0281f51256292c4c2962c80d34aac8c38b4480a749d439f86c5061e34ac8ce84ff2a6e0c348c38b0f0bd22ce409890a7173d010636287bb0dd20c3c01786e712b605ec2bc87031372014c25e8673016e03ac9d4804080a71eec187802f12b605ec38186c500a612f471740538d8a1eec05b84cd26d2244a020ce4f22c900460e791a0801b181c2df85f4800b07ec0ac4003801a01040be8003001a00143108607002235dc68782d11ae90046001800508ee1884303943c801b0014001847b0c0e1884395943c8007000c67f8003008208d400180051c561cac303800d0e3e389a006c0031c56001402084c91bfe1cac303915310ce225424e93b31b2500160018041002200142648dfe800b000c0088041046a000c0088db91c6e00142358cff001a32ec29b8bf6801b000c008800d1b7238dc002846b19fe04ec4658003002233fc02083432442377a006c003002238dc002800d19fd0046002804100a601a40088e731a1e07a4006c041097a0032008c06900a6001403c8475045a02bc0088e7f1cc207540eb86d31c99075e02080051b9e383466b80510a6200f403c82831afe369c44c926f23d64d0c10a93b283ab)))) (q (q (ReplayFast.packedGroup 6 0x295221ac7b11e2d10be27f84f50c8e0c3c8b2847f031a36ac2b28d892c5245921cbcea11d1e0b6c74a436380ca13c2197cad71272282217cce7103d24e74032918c854306a42eb42978076548a13fc9a518ee314c3d187470a8e1632118ce7100965114915840f051d083e4e38806832f0d940ad416d852e173a0acc1a50356170c017918f231a01b44c24145853e197c01481c90279044670a8e7b019702dc9d4409f98364a0c41140578d1e3b3a015c14d079a04c2007c11100ae1b6c9af819701964d942d58145001e027c01583e108220c142798cf280571dbc36d935f00ae04440cb80cb26ca16ac0a2800f01224d7401592f4813f1b6c0659365032e044402b8495028a4dac157829506c20fcc11a400f813e1254091811309f6003cb0c815a80571dbc08e802a8197044436d83fd0db61da402b8111032e032c0b6876f281a0e640ac416d8dd2044402b816c81974d7c04f8495024613ec065872e832f04443b78501041d05b636d86f10e0e0ff486d41118ec21dbc3b4805702221ba40a2857902da065c08e92f4832f044437487690ec205142bc816d0ede015c0ac416d8db60e64052802926e105163b780570db64d7c723940d0732056454b92f48223015c3b887690ede1b6c088940d06624c3c1f080290de24dac30794e7011600ac26b92d3121213f4690411180ae1b6c9af876f028a08d41b183612766181c08880910056176c97a839926ba4b0c2088c408223044415741458ede065c107802b028a015c36d935f0ee214ac0b68231066600a448484d684630e6497a41978242065c02b830f17860c2c04586db0de2183c9924197828a13a4a70414580ae1dc43b487610db61c448fd8ce5046a051457a862526d614b497084ef032e0c3c18386a2832f015c8fd876f12ba056601592f480af015c0ac86db26be048c089815b06c608d4280818f01160c3c48a962d0ae103f6374857280af1dbc107802b02b21b6c9af877101fa135c00c801b014a522402b811f032e08d43888361290a05b411881d3a1ce147202bc76f0db603f400d80190ee200ac10784d702b24d7c13f8057091e0a9ca30948502da074c2b740578ede03f404881670056083c02b41978f3a1aec6fb92f082b31b6c19881590246044c09e41598db60cc400d876f01fb083c01586db26be1dc426b80fd0bb6181c3748159281a0cc4987839907c200a496984b509e6139c0cb918715da2df20acc0fd0dd2083c015877109ae1b6c9af81591a8a13cc27194f3072d056607e86070bb6083c015877109ae1b6c9af876902b20c9c150823518ee0d8c1b0816d096a02f40ad887b055d0a863b8802b041e135c07e8159064e0e6437486db26be1d8413f879d05f2123c27f847529aa03dc197816d27163c244eb854905410cbe94790aa82b31dc43b486db066659040ac42f98d76141207ec20f00561dc426b87690ec21b6c13f82f9065e03f49d987070af21cac336896d12b6322468b89b11ce20aba197c20f00561dc426b86db0ed21d8413f832e85f31dc4015820f09ae1b6c3b4876104fe0be4197c331261e00a44848d1885f3083c015877108ea13fc24684f309ae1b6c37886db26be1dc43b4827f0ac20a8c295816d02b25224188420f8db6083c199801b2b161da436d820f065e1d8430782f90af21bc217cc42f05f21b6c107833300360cbc3078769012209fc4b6868f0f9647d437890f512d609ba218ca2914460dfc50f442f8db6083c199801b0c1e47ca17cc6db041e0ccc00d842e841f083c00d82f9085f183c27f91f487070abc18492a685f30e64307876104fe0be411a821f096e19ca17cc6db07c2183c13f9352841f0f8430786db04fe083c9a986db06620e64307827f046a12dc6f2420f8db60cc430787690ec209fc4ad857926d63652015c6db01220be48ce83310ed21d841f0838306221c24919842f2752518401593ad0dd21e74947820e885f0be41f0838306221b6c048919d066248cc1cc842f07fa0aba217d0e70a090ff6329936487070e0c35d8234870702443b082f901d646741fe827f0db60cc41c1834d07321dc438883610e1e219426484bd09fe41fc8b28de5136e01e49d48d471852078c0c987c5085e337c805850d068e205c5948849070a1ec454192ef13e110be5cf8b0f154e055480a43fd8db60cc41cc827f0c0e13041b08e8d1bc90e0e020870710110be636d8091233a0cca0e9c7690ec215e44d6908682b300a425a90870bb6074a07ec68f09523652048c0fd097a02441f180fd0db60ccc01487712c8201d40ac8231a6d612d20acc09107ca0f8c93786db0ee2482411e9641066600a407e890925060cbc11a836106060c4400d802304fe34cc03a84f9240a4ecc30382ae81fb1b6c04883e3065e0ccc0c3802300520f940ac8bfd046208d41b682f705f213d407e423181220f8c36d833300520cbc0c3815917fa072400d802324de0f9403a827f0e2237941188c2501f908c607d83090a0a19dc107d0d521ad072617882c282b3024436d877100ea4d3a048c0750db602440ac8af506660cbc0e485b30bb600a40c382c92696331c75541c98db6056419981c924de098c2d9821882d31d042d98f4282b307343a093510122183c30385db00ea1b6c13f92a3046205a41fe82a7085e0aec0ac8331245e28fc00d920521ae083c2ad41598bb2) (ReplayFast.packedGroup 6 0x581227cca8502ce04c2277c19b14751396585821c89ab1ec43d68bd88987374c78d8fb9059e3f3a260c57d055d12d645482b4895f301c3b285bf03d912b694a954a893f02843f8449d86220aa434d44919f963ed41689024890b1d243c8447fa33a3cf449f447b928624ea13ac0f504e91126224849f1fe1112623d8f21099a11221d3c3a705910c6e419831a88e31194b0d444988923c847d482dd093a3fc2224c449099e11c424882a7090911c62648fe30892118c2678ff11f52196c43588d1023a12bc23882d11f820b6c05b90e91fc20abc3fe847f0f3e12b424a943b123215e2257c4ff0893133c2648fe31fda3fac08e8fa908922354437865b22a63fa42598fef175e11942578ea489671b240b144af9fca06340d780ac88ff3ea408e84c91fc63fc42ff82af05a23f0416d80b721d212bc7f093a30b9511262648fe31fe23fac7d48471023a00bc2ff82db05a23f847e087fd016e43a42e584af055e012c065823108fe464c04784490a0a0bc46eb851c895f0c742568657291e1a9474d44ad816e0c74177948f05863b341884471885611c416d8fe088ff3ea41538fbb06123fbc7d8830f0d4a127c27a847f1e42012c2648fe31d9211947f28feb00d636ac0c681e3035e29544ab80da894b1d940bd449f899e3c847d4849d859e07447e0448588f23f942428fe308c63fc47dd8fef00c63ea223fcff108f70b747d444718d9211ec28b847088f73f043038fe31fd61cac1678f2108f61dbc26a84c3283e1fcc7f68fe71fd20a0c7e8447b85a23fc2238cfeb1fe211c416e8f2088e31cac30387fd091a17b45e184130f8110fe1338f2683930e6428a80b7146217ac0e4833326be310400d8187152e1782021c043007a0124747442f885e10fc5124005a7260012230cb4306e62972210cf9b0f3d0da60bb948681af01d495184610b660da406c80d301ae00bc4a4842108e24d2c5fe800f06ce0bd428e844a88e34a8c06c80d301ae10840488f86884300bc3418dc9246626c21b4d2a308c211c41f183690e2211ec2108dc9005e140409093c488434a8c2d9846108e20f8c1b4871108f61e74007849d062211fc1328420893b0a541b3939b0496311c9e08d29279111fe23092a308e20da41f1871108f60c4416185010ae24bd223dc7950f1a0c3c36483090d0613d427f913d0ae216dc23d82c325e911ee73884779c0e35b21b4c46108e216cc1b484770476108223bc00f06d50da6951846108e20f8c2d9847708f6099418382c306d20a9c15484f708fe0dac24e92090a0237042f5913d0ec64b2a24ec26503ee044c0ad447fa5461184238847708f60da415482a7053a0994a5985b3048614040c78c47129244f42b98bad00aa06821b4c26507c616cc1b689b106d2092c2808c47009a3104b0182ae88f71184951847708e248cc007836888ef11c43db8cef0d060f8c97a953d06d62bd466344718b664a8c08791cf043a0db4963892321e215cc28084ff2465043e087934a88cf1d7c3b3817a88c34a8c51f42b7837e0acc15b445782ee0974041892888a71d2493a44518142194c49b87f124ea2c32222c77f2a95110e31b83d90727496c6d641d584723bfa059c04d0a7a045c3e6922b016614a20e8c1d10d8a199c89493b7017e339c36283110cce0b143dc84432bf50746362866704fa0bbc305868703a20abc0ea80f3254107460e886c50cce182c222868683a30bbc17986c527d60c1430584bb0cce1a1c22893ad1f36028404c809303a240043a093eb19ce1dbc03b80f3253209bc1c944518cce182c3438ce704fa2c6c714802908a20284603876500ee42dc544826f17c1114658d802119ce09f493186cd1045111617984bb19ce09f4931882300d61b320eac2f319ce199c13e8e5f03aa12ec411926288871d043628ce70cce09f4221831105e605ec305821e88870e6420b823b0cce09f430586db01ce446c18293b70052296221fc14f02aa28e2217c14f02a62a020ccc26b26dd01c60d6806500ce3232029c7430a090106020811d061e014c27b866b0a3d014e020811d09ee0c3c33592f5061e17ba020c11d06161874187808b09ee19ac154830723ae2df461a8f3a80472c4c33c8b10802311441868071085e132426684f509fe1b2435d802300821b140088199087e0f541f88f1300a510fe187802f01a6464c221419989fe1112008c4c9061210bc26684f509fe1b2435d80230f7616fc02084bd061e0be473882312752593c87b843f240a566c93a8011279e14bc8ed8bef1e262d12011c7bb0d8a0c3c05b80cb06123b3c41c88c1181e07342bc802303322964b0e445180e24592225c06d14a901c6264830d054e1aec36283090d921b2c21784ff061e00bc02085bf13aa112c93a81a113962bac00b8021004601c403680eb1dba463459b8b451cf5112e3648041054e0c24187802f0e46112c2288159255e46bc9b9811a88a31b2427f872308960104184830f087e03ac9b982a488970c3435d830909fe13d421786cb061e300408f8a550ad610fc596826f19391116187916503c6069c18793a909ea110e18783091d9e3aca21fc6bb0d92034c06c84f5099e132418785730ad63294249842f118210fc8b289b104620c341958e7a887f2304020830f005e292c38b82a7087e2ff498d86e11cf637ac5a291db18a110fe187806d05ea)) (q (ReplayFast.packedGroup 6 0x18940b086c902be098c04582a9055a05f407b8b6311360344519861707c6027c282461782fa28cc0b0808b00a6022c01785d30c2d189612282431d661b241318163037117b61da93cf136903c607895188b4f169c9b540e78eca039a0acc08b02b110b60c0842c89ab0bbc67e4297803217b20b4c3e302d100fe76b803e831b1ecc26a409180ee0242024c049052d046608c818c883700a420d42478472091a306c2450c19180e12286028c3b509c8538a988c2f473c7c2423f8d0208fa13ec27d268107660ec8d7a8397092c0e5460d84722d62301c239113917fe2ff9023200e14c480c45ffa32214dc8db45fb8fae337a2f9d03d2a9510060418ee7045e10022f8ccef16c917be4a58b7d0336130a1cbc30505490b661cb8e2d05ba0b6477d45ed805202dc49f422d8f2a08b22f3c0e31ad64c043f0877925c9178682d8a7706fe29022eec449069244ca053c3470686029a2e9c0d3157e098c0fa93830bbd142e02580cb0a16243427345cd899e13343b945c381c609843d9957f126621643189249129a0aba176c68d0fc21fa492488e50b860bb22e2d3cb20b628f41bf8a748b870a1c15786310d5d16f62de8b3f160a0dd45c945bd95e629322ddca2906fa2a72167cf9f059e4402021c04315d23aec01b8f38826b1ed409a45b98b2a49d20f4c1a303d116a60b581a31d65169e0b380751ae51696051852901ea04dc0b545a38bb2179438190da8b2b190c62b42658116059c1328d688b2346fc76b803f0e6e16422c9c6d91b351646a7880451e8100fe7928f39007e3eb22c7c61707fd0ade924884b056d163601388750b1a4104649458d9f92009a2c5c7cd005e4ea40258abf046116160bd8c3124e9103e38389b08043008400b840f022e48ac14742838506442c4178b7c85072df47a782831e690f0e30588788507182c25d8f6f0d8a132c2638f75180e3dac1668f690ede52d401385cb0fe6507c7b082831ee10e9e33783a6872b1cd418a83c3072915663069045059a0b647ae454582623cdc1a386e289cf009495880b703ea08045a58033192e0bc400444d39bca03121c2c13129ea0d1c19d904a81b709ac06d81d5230a134a13ad07d01e23e8484f40f185b63b1a06dc7bf0116141413584170f1e156406d81b9009a0e141b184d301e209d21c2c26b01b606e402687bf0116141401284e70956023c5ed40db8f7e022c2828025070a1e0c25580da870b15642a284d281b7061412587bf0116141413584170f1e13c41218c3d0346156406d8025070915663df808b0a0a09ac20b878f004a12f42ac919309a515661358553011606e408a83630aae4674019436380d60d8a2abc0d31309154e00c8e868a8b058478240db81b6154c78244d389a6025c04585451e7a133c75545458f7e022c28284d3011e025c13580250ab22f6c25584170f1e15142ab89a11a4a06d22abc30504d623f405f8185175a178c2ab82c48ab726cc28fc1d10a3d15663df808b060a09ac12593b101de23748784545811604345ed44d381b609ac20b878f0f7e022c01291410372491c1828181070a28cc0868e2121e104360868504870b09ac923878f257645040db808b0342015428289a9021b12ac27840db8ab609ac20b878b0f7e39dc18c808b060a04340db91410fe206e491b8181004e25bc83583850762360488883390a3e014406d80b91196459c269859515890e169588385055e13ec60989b2870b162c2be410d860a0434013855b04d6105c3c5878d0f7e0c64202808b0326025c15682a7011e41ac2a2917b216616140ea81b5026205fc1a38851102e21241c2834f22221b6c19a85590762117c065858baad626ca2c2c08b004a068c46e851f0eb625fc8f583ae821b09ac20b878d004a49cc0c29245036a023c08688fd022a147a2afc68d01c62d0498982b88ab31efc045824b04d6105c3c783050f16090c2ac455b84d6105c3c58319004a2a4418285570ab606d40dc8097011e0b4c29483af076202ec5a5455b84d6105c3c7878b0f7e022c121824b0ab30ec4b0489768aaf155c13584170f161e346c692f10ab2090c0bf83af28462eb22acc30504d6105c3c58025036a06e4169942f0a520ec42f1949a8aaf09ac20b878b0f1a00949398185248a157415382d32c664cc22a9c16102be1efc0128553011e068c0eb80ef0065154e182826b082e1e342a28e770632057c3df87f101a2154c8e28d5e8aa725bc19845518116047c8ce8a588a931b6c00786f280b7016c02e834a81e71a1401787650ede13cc25d854901e61a3c278823d082d03ce267876f0dce1b5436c80f32a62147a2a4c4bb24950dee1bd85490f7200bc182864517d61a04006437b8a921814949823d04760c6495187b9005e0aa432986450aa21e74330899124aa1b6436d816729f215b40138bfb06f62ca22a8d2270cca00322a4c02f04e61aca073c5bf01cd12963ae84a48a8b48dc15392f08a5f060c723452d84d606649d88ed0866700a49d68332885f10bc551452b8ae6009a293cb1712f62c9a291c427153514863dc83e11b15015e017896d00ad009e2908b5b0992009c89c4521899e3dcc290905c804f456c08e905d004e0b6c896850b099a11248ab91450392264a290c2cf03a2436228dcefd0c7e4aca28cc4b70929145e0249176808f011c02292e889fb28fc22444fb8bc6) (q (ReplayFast.packedGroup 6 0x1f4115822f01be07ac0a4814b036e1f1c2b291ef177a4f9c20c8290894f283c13083cb25ba217c466885b11862e7c1be80831ec61ce403a841ba1a62f12159c5cf0bbe29a42708a0f0c36059c53487bd17822ac458e814d08920dcc5a7830515ba1a34071841b11c2497414390f70476105c1598b6907c24e145e2441b963a059c5588a69029a11241b98b4f060a2b7407183fb0e0e2ef40bb87bd106208dc0df81c116d22efc20d9231290a4c1c4bc866926e6129c351461b8bbe173c0b38a0f14d213845e08ab1163a05342248373169e16a4a308305173e0a1c56e8083236918161b984488bbf2f043de830521824a8c56e85df16d1173e2e7819516d2173c951830517822b742efcd911789173e55885cf060a2b745e28d2f1782283c7c58b688b9f2f041828add0d1a1e6c50743db82ce0f6a260c5651e92194c26045a98ca622222bfc0b92539155e2df86f28a8702e48f545418c7a02e48f1452992fe0ec21ffc61907fd144e0358aee8a1f54143a083d487b70f6c6d744e1a06a2aca26dc0b904c610b467b8097139d13062b287f92c2a01d47a486d90dd216543479557183224440db44198dfa186c2a140c38176030c278437b8702009a10ac7bd042909ce0d788fd0511032e08b80ca838f02e40db40778d92181c03b81c70c921c843938c1e838f1b24708876f004a09ca03bc4c70d92194c280850f28ce0dec18882ad055201dc01784630c0e071c26089910cc20bcc36d911724d6059ca82819306f2415c76f89c308324492260c6c90ca6519c3b284da838f1b2432994670eca136c36486530a02143ca33837b06220aa403b802f0c0e18c44c8866105e61b6c88b926b2a0a0e140e344bf897a13c2255c5a1019a525a228c149036d01c603895c6888700bc0d381af012e023c3ad897f19662d521b4d5c7035a13821b1d205273a34b49e942cfa79a009a12dc0a306c61412114c08b147d088e2b58026843b191c157421b947e009a10cc411062108564dc872e817b02f4261853719a5083e05c8263043107f6945877d06d107de045823904862374957410f9606043c0fb808b01a1043e08781f70ddd043e0fe80a116f2043c0fb8b8f01724ed415682a716be3a7459e89eb062a4184824863300ee2e34676830905a234d486341fd8172043c045802f235d07e6017820e83ef058408781d78172073e131839103fa46120b6c0b92bc505860ca807507d1043e05c810f076a2c0c0b088b310aa05b40ca8b5f039e2e2c2d794a0839f48d49cb8313257a2cf20b6c0b9042a2e3c0b088ad11f6043c1da85990b662e449408733039d05860b08b910b66057a0b0cb8302be16640b0819516be05b40e7c5af171505b647b857f170e141cb0a416182be16bc5c7810f02be07fc2cc8b83076a2e2c3999281120223b40b08b870df208a20b0cb8f160602e4131808b030a06d494e8563051e425459e8711012e2c520afc0b9042905663458442821f02e480b80b91952073c10e859904c64f649628f050dde1594457853f2579043645487e90a8208bc111810881df00a44e440d181221bba05ec989059e0b4416e8f5a817302f495186ef017a0c340af816104c6022c0178e770172159c12d40b9817a047c73b81f70f7a0c1418680b902be058413185a308a2177c0fc80ef0a5102f60af80bd0172043c0b6826300ea022c0ca81612a6a0fa407b85a9248a1fc4068879f005e26a42d18309021a219424a8e65098a086a086ce690219043e0eb8263017202f40ac85a3032a49bc95e810f011601d46b9802f07d20b14157808f0aae27020ebc263017202f40ac85a3032a49bc95e810f011601d46b9802f055e2734050808f03d2261407781d684b741543cc41f983ee13020acc1a5035a02e405e8075032a098c1f4875b055e05e40ac89c082db02e40d681a502da0aba087c57d21920a9207cc4e309ad02f605e86ee81eb1b1497a40bd82be0584131808b005e02f40d680a1011e07a44c280f50b9e23f407c93510a26023c15380a101162c5474e870b19e502f6045802f017a060c0fc829b021e075a0fcc0b9055d043e045815f02c203dc05e91cd0956043a0dcce5b1316308c669410f82be0584045802f189615a414d89c71982096c9a88c80817b02e40dc84bf055e15a40d2816d287602f40fc81f7039e043ca029530817b50ec0d28263011600bc5b1892b0afa26142ec85e30bca02f499185b1255112fe0dc80b904c61fc40689245004e2bb49018e01034106e605c808b0372069415784ab02db022c017816c895713fc18841b989fe098c0dc91410fe20344a8e80b902c2022c01783110f3e1a7c8c9808b005e4bd44d084bf121502e625580a10ca618148e680b92546144a30bcbc11762379c5c140b98956028430291cd0ca602e4289c379004d02e6255865304c6028430281b902be05843f885df0c9a1b2418285130c2e02e492692f48c2f0584045802f23262682289c2630fe203440af81610bbe02dc2898617042226ca30bc2631da62d1c93d4605891a12aa192c3251efd12ae31286c902be098c045802f09560844282825b0cc630f402980db062112ae31281610d92057c131808b005e12ac8c9905502b512ae30b862502c2565c364815f04c6022c017860509ae141407c84ab1d311816364808b005e181435a8c130a2619944d095b68c2f) (ReplayFast.packedGroup 6 0x79e0f38a82859f267483141a385ba33b40b5c34706723f7a09bc08f034606a402681ad01160a9c1888505026b022c01780fb0bae439a02bc0b91cee015c0d6808b0352068c46e802f059d015e05c804d02d600a40d48577011600bc37386e900ae04dc3ae8134826f022c05c81a90346237408f91d1009a05ac09b81ad1cee4a641dd42cf87aa0c946b989cd20510b0636587c0853f4a9c019804f055d0a4625484f0845b0bcc64f41eb8992131c4d941d383a629fc50f837714f9074e0e98a2306e228820e9c37d06e62a1a0b2d11308620e042dd4077899a0c92004c1c3004e01dc004802521a9053e51b89d31456170c51e407780ee009437740778f7200943648165038601dc0a79293047615743ce822c829f009436487b9060a181c5e184f316b901de3dc81c300ee0f843a081d280ef002401286c9061601dc18281c3004e4a8c0a782ad03d62f0c10c84630906064416793df145a061c2c68a271f1629420e9c5cd0ab5053e303802505520c2c01793b326d6445a012c6c903a6053c148802483a7190c39087270012070c0e98585124643a20e9c0770012070c0c34025805e165401282a9055a194c03b86070a0a1a3c0e986d905660a7c26685ee853f070c52384c90bdd061e0c38eaa852300bc615864b0db2451c15689d50386190c39387210b0a0bcc012865300ee002418890e905660064491959710ea35e468e4221808216520c3c53d25e9053e0128643055a194c03b811d008230c42f7409f935a0922012c6530e4e00243188025076a29bc0a7830b060a27642828a2f030e294486083e1144e027c5394187844236447c58a6d14e64c7c513414f8ca600240128a6f125e0ed432182ad0e42070c303863114ae053c1838041145e09043988453277e29420a7ca6f14ae1ecc49789d90b8655fc517885f042e23343558a72804b190c03b87210e4e070c0128e7b1c2a43ac2c240258c860aa432987210c0e009430f8dfb24aa090c0c38c2b267614fa012c009004a4c6c195402580120094080c30b065500960048a2714de009432186070c62276404f8a730dce451c4a980070b4e003451d8c2b219a0cdc098409f813e3a4452b409f860a4c2c517400da982053c0a98a828013070c16083950d92181c00680090c42070ca1e82ad036e02e404f96151222480a04fc1c30c0e00240068621287a0ab40db9141011600bc36c93550c96491c615849c8013070c160800d01160024364809f020252ba04fc00d00120aa4045802f0c0e08ac67d91d1013d08ae27d873d0481027e00482ad0d92070c3f8800d011600bc8a38bc301b6027a004c2ad03861fc405c800d0d920aa43248d1700120a44115400985521b243248d1723a2190c3908727038645043f880b9011600bc303826b01b600241f78745229e33ba148c79700ee47441f883af053e2702115c6c90c921c9c2df8d6e813f4a64282809f0a39003632986ef001a0c1436487b907fa13cc5f8400d801a0a44329822b0172070c30382eb00ee4ecc94c839507775414192439581720ca69c191c085d708ac05c81c305d5003611580b903860034175c7f1026e1222006c08b045602e414887690ec21424175802f28220f9c17982bd00190bae3298607276608ac14ac0b913310a4632986ee8457070c67042178dce023412441eb9d5634d44d941c3891a12ca0dfd0e10261065628d844882c7011c7d6414b8d1a1ebc3574105804e12343648163004d040601791470b2a1a64282407d861e00bc4df8240800f001c03a8100800f0acc5c18a0f000e2da45e2893510b2212c43087e91e9a04041308b1d00fa098c05c810502962d3c1ca9397037a2efc2d7821682974af40c183130afe4fa403c93f8820b040458e800716d20acc5078b83018e041408f8b4e820b02e449a8859109621843f48261072a23641158bbd020a159403c95f480fb29a458e82b31706001c7a68bc5141e2f0403e84a682032ac45e082b3000e2da41dd8739163a2e0c96f885910962184400885d108206fc5078261005e07ac0a68a6902022f140a58b4f06e2531c2608bbc82974b7c58e8861100206fc13081eb029a047c5344101837e356c1ca8313257a2d3a03ec67912aa3f4a003c2b306222c741598b83079604045e082b317061ecc507807d03262c741be82eb10c2224442c826107ea269c4d58715029605dc003861717621a2c4aa93ff01ca260c30a84df088217e4055803706523124462920d0f86070cada40078202001c07d86a127920aec3298295200210820a5c07d000e2ef40a58561089904061598b8300fa2c741be800702020f2c279814b97820acc5c187b3141e064c175886111221c5430b8bb112aa260c30a85f90b3d040603e8b4f17820acc5c187b303262c741be82eb10be233442d88c310c2200442e8841271a0404558814d079a2ac450782611aae1ce4967410186262c749da841a80fb2f041598a0f14d206545588b830f664bbc5348007141e0acc5e0807d04562e0c130819515622c741e692dd10c220042b38079020211440f5407d97062f04534819515621ecc6ab4007941e001c56e80e317820acc5c187b31aae2ac458e8195094e29a2003cb9f1782283c1598b830f6609844d389ab05c22c741e592dd10ba218445388411002129c53481952b422ac439c8b4f25de355c1b88079000e))))) (q (q (q (ReplayFast.packedGroup 6 0x1aec2e542a1809a0a8216fc6c50d4a334c4c5847108810b2ea42819484db18740984115822a0be2132c02f19e24bac0754115817207a408a93a884bf106c157424b8f763b12115c2ef286d08a639a8958843b08741848ad115b20dfc561421d845245e4576913d0306087435283f701c62de41308d57045601e4047809716821f9c42f840d076a2a9c05c87930ad22afa115c22922f2038c89e8aed03062de46ab857f15520dfc5404229861e27b2110c0e30ef21a445bb8d571541087689e8aed061e087438886cb0d7605ec27a84591c961cfc034813a843b51840c780b9104d0816130898f25b62c1a0f9cf01235211ac8c441e581c6039456a41819a22161c0ad417388fa05ec2a5851282e339449cd416d861250ea0acc2f719a904be2b6802682470e1419b844906920cfc824408b8116578c0918055011605b42bb41238116159c05091408117380409187370aca022c0d881812405022e0ac808b0a0a12dc0b892bd005e208c278878f0f2e070c097932c82e31cdc4ba415985d605640b8936f1da105c60ac808b005e15942b38505096e4cb430786db284e005c347928482b34ec41258737036104be00b801900360a7a091cd41036d04860b881730f9d0476217813082270faca0b813081ff0f2c97940cf82ce0404224401d8a02022c067856b0616087427b801d061e01d40b380ff0202112419584591902518490a8e4b1cfa003c6cb4101801a390a07fc501019e022c00e830b043a01d40b38ca50ad61ed427b817b0d2a1d04287813119025034006832b220a09b458e8315169d033e00e808b06160874067802706561c1c4a882212c59033e0048f48808315c401340238ee6143c098401d8616040400e812101160c3c01180cf01fe0cac86a8b8d131a140427b84590cf22de418381f31946010422640ff86162e42067c023019e0df459580cf04be008c1e9811309ee03fa067c08b00460c2c19584f70a02008c22c830b02020074090808b14e6435408980cf14c224bc33c81f30082328a089c08b061e4a92011c0230226047418583f101162a6c52b83db1721047627b830b02260f5404594d9061e047455c8abd01ff19e407f411d8616022c08994d907aa04742cc84f707e2008c091808b061e13e4537412381161ecc07f867914e6053420541138226047600e8101023a10c426b4113825e048c0898023061616642d7815912d20cf41028131011607945e2815314e50796185808b04ca054c1968a5682b3166427b812f0046022c187816f03ca08a4132822b14de0564532426586160c3c71d8bc1170619e48f3422b82a61122114c30b01160c3c5c88bc517aa29cc0a9802c83cb047408082111c2904be011830b07960f645c840238a020c3c0f2802309ee0c2c080801d024204741418113024608a464c812f05ba0b7c115824312d23d42115c123022613dc280801d0242116c66642299c2a0fa41cf8cbf12f90796185808b16320c3c27b8527160504060bc80090242543c340868509ee08a40048123022604746738501011635442b581e502020a0a114c30b0a02022c10ec57321aa009a020c041090903fe183847a819f022c1878a6f14e6295c52883072ada28ba042c5890b05007600e80550226099200ec0850992131c27b85010242022c07f91bf038615ac29d801d043a0b2a00ec4c9024246fc00e80850a02022c2b98729265a006430790e90aad00760428501011615ac29d85730e523294996801d0032005c0e1860f019e132426384f7024203fc373822904fa1d0468c808d299108a679882cb183208d20f2c459031e428c0ad4085804e002404241d385624bd2042c1210616074c26484c709ee14040458085148a0abc3238476810b048406784c9098e13dc28080ff1c020abc38a8647237e18e4115952b010a39747cc41d3845207940e9422b9f1a0b7484041e58a0239b402084c7098a1c1ca59860904560c2c26481e48453074c383850109ee4f542808e01011658b418584c50992131c0f2c4511365074e18585010992131c18781d30c123874b0184fb0776446c88b823b0496310497a83991365074e280808b09ee116426484c7024211dc89e40cf898e13dc28081210116033c00481d309060c2c114845918ca44f20e9c009019e131426484c709ee1404090808b09060c2c70083ed2a6a49d406b87b51e92360c2db8b4503ca074a241c0cf098a12dc27b8501011615ac08084591bd64b847254101811604021f6c30b07da132426284e488f71bb4256444d97222b4c6c88b5e87db0fb4185808b29b20c3c1838ab907aa1b721f6c30b098a132425b84c71e5a0c1c1f692e10242132426284c71b620c2c067808b08f6557c2268a5688f7131426484c71e5a0ed4280830f08f62e9c98e8ad688f7131426484c71e5a0ed41858009019e13dc280812103ca1164946931d0ed62b6a226c19b20490796a298db1089a0794808422b8c8608ac57b40cf898a132425b84c70a02048470080ff1dda45347bc915f089202ac01b81e5019e1f7c40c80271dda3de401b8e010c1e070c8b090631c2a20742a481a288a313941f8444da37a11a48d54441927611ec49e4431a5ce0a0a210c0b90ae50ace05c80d683670c2c1594133826606ca20dc1170a15106617a82a487fb083469543bb8c12188ca1e43778a864d0a175c0550a85) (ReplayFast.packedGroup 6 0x13342648ef71dde45143148ac9026200c4a728531049a3bca068c4631d721324777862901a207960538ede81a3118c2648eef0c523ae426780e9003a014476f83391d5a3b6c0688f3c81d33ae476f8011003a133c75681e52636133495880e883cb00240e0c01d1c4903a60748ef6837300545d34161862210fc69a40319de2132401840e982620d1c8a284c91ddd028e0db91410146133c052c1d11bdd028e16c82551d5901be26684ff0d9213d4264806f0146191c01f82ae81471b147a183091182005405280e880df1b1435d84c9002a1edc27a8309061e08d43b080a302d2034c10381fb058601bc0b980e880df16dc037855481d31b24362918681471d8418787b701d62ccc008803f061e03ac00a87b706121b240d085690e224a9c15740698d921b1423b401586120c3c5048ad7061e01a41858405043a028c00a83b50372216c4618859249221843f4885d11da35ac5d484f517324b64a8a82d716c21d5c1f18baa802b0c3c034830b080a45e400a8a09015e2a9a00ac30f061601a4202821d01460ed40dc83e70b320fc4007801514121aec24c86f722f213d442c83f502c203a432780cd04422a942bd82aa81d31014074416181460c2c2028161038201a410e830f076a06e427a886111223dbc32793470d7e281a0e0c0a3061610142cc806907ce0fc4007801509ea58241d4936b2c550586063830f00d20c2c202821d01d345e419740a38616101436280a32ae217a40b483cb15f1028e034830b080a08743628e7b02c20ac418780690616101410e81b910b249243648059018e1a940519057055e3b7c2fe803b050e03a44f28ad90f623c5c27a81e481d30b9c17480e301d2184ca2741b99e16101c1308a0a82c31b144e08161061610142f48069043a1b1480e416180d205849b582c482c301a41858405043a1b140b49571203901a60e086c909ea1a941fb86c506120c3c0348161062a00444919469273a4dcc6b98e0108ba0b1c02181b8862b1a941fb830b00d205845cf8b0f14c2054c1be844882c30c3405c826302c205cc4498cf680d30704034411d82ce0472034c30d061e04ec0e0806886170c345bc41c180ea2a9c187830b1412038c1868075062a2e9418f81c1019a1ffc2ce8b9e863f01d42f443158d8a0c2439f85ad0dd23d0c2a4801507cd0c2e1848ad685cb1ef42b282e485bf58244cc42858b42525a12fc009055d07d671c8a6916760dcc580418b81720e4208bc11703c64ea2078d2e125f63a5c9c44059a2620164078825e80b313348bf80590262062c0fa916a84bf460c02c8131031645ac265917f03eb14dc0fa418b8316131c8c1418b89925462055c0ab025a4dec66740598316133c02c8e33230507d620f906e831709d40e8855880b341bc20d8ef9007600740e892b105be460c10081f500b224ac85a906f0c0244c40c5828504be204488a91e503760d3c146831f05c20e3469a425f81e2007405b805116964ac410081f51256097a0c5c0f1016e41bc185805122620ce488a8b4b0c0647440c58a972562463404892c300da103ca47430ba0de04c41a3913085bf014427342a1805e012c79e8528839f00bc0f482a082e705cc050803e82e713fc01a415d834e3aca07ac48f004d02168298f6705ba448a01fc0850146029401a8309007e582418686c502c20fc46a095fe810b0c340e78379010900fe01a80f5035a00fa07ac0a301e900fe36480a5006a025c047830d01460214187802f0d8a1cdc01f815d043a0be4b1386cb02e61d8475f830b16a9057605182a70d92057416f430b8d8a087417c96270d9613ac2df921b0dd50c1e79582dd204d0be697a873727d9092e1358b46839f0a9c01a92f10f1a3a7405281cf0d8a0a9c01a80a318964bd20e7c399110206061cc8144814b028c01a86c50612270418784f5088626ca051c4c9054e00d4052818321ee3a740518111801e1bba051c0a501460a9c01a86c50d920c34042818321ee0874b198c4b19be3c0c65640a5861a021400883788147012c1878f3d016e13d40514085810a012c1878111245600d4047830909ea29540524111806a021418781150d8a073c0884085810a0c2427a8035061e110c013415d806a58a427a8d890aca36aa052cb55004d028e01a80b9061e00bc55f8309088502163628b7c806b0c3c0428115006a1b142b983631365021601a830f054e0c343648e710d8a1a9404282310146060410e8a3f28c202942b8907f007e4bd4b2285e3285e337ca51828505ba204c8d391bb2042465a052c30f061a0c2401a8085030228fc11882a71ce21b148e4857316da057497a40a3861e0a9c01a86c5240a0c3404282310a5628fca30857125ea370c1a3833b014a413a042c30f006a39c490282a7014602120c0c0350a55028e18686c521aa0104a308e7b066217acb224085806a0c3486a830f061239c43628111130e39ea01ac011061e1b243dd871506120c347388085006a589c9cf806b2b9205cc05187510a3a58d471f8dab0c22153401f86c520fe0c3c3528cd31382396c0c08635017a300c4644085861e1b24184830d240a39c436290e3139652fc28e8ecf1a82156c97a960917c6344426b40358ad60c3c36487bb06120a9c9028e71005e1c14a30824b010a292c4a38035048617c436482a705bf1b1416f8e5a810b1b14a9b808505d7)) (q (ReplayFast.packedGroup 6 0xae0d98075040600ac42588590e821d841e6813102ce49bc95e8b83080e11961b88b4e879b001c03780750ec205243af8545156100ae39f87410ec206cc03a802a83670c340d9402b97062efc5b4950515624e5c91a8b4f06264af40b3802b14d10ede1db83cd1525082e5fe820b09ad018e232806287874ec41e143c99a620b3a139cc7b21b108a61e48228813f1ba404f41a7834e09ca25cc00f262112c606c8586895f01d42b4416182c235ca244c26116f103be00d80ee88ab1b147a144418172463a21cc06b0b19109e0c984e082d31b140b441cb8476072a1f2c0f307ca1ee491d43cf8f6a105a1e1c42d08710ade1e282b686d71e5c2c1432d809a15ea17bc6c520c908fe05c85288413118c35080a283db194410441798d960f3a079c1ed0d8a039c0bc82f70f7203cc22a84e9047d0bde25d817901ce1b1428e88230d4212ba0f6c17901ce07b412681d10ad1080e2138202854715ac73b85688407145c29141d189e6039a0d5c1ab0822080c1374159899e074414140e785460bdc3628c070c160934110850f0eca056407342f7849a123ca90824c858b06dc14ac7f105290936417824c85471b14051424d899e147a110c6c5078502fe05f850883ff0fac12692f707ed07b636286e70eba07b40794113891212c41be8373065903c6078830d0b1103c608f837f06e20c34167402fac1203c2011c7230e52159c0b38023005e04040ff8d7326e616d408984f309fe1a8c918402f80461c8c23a848d0ace158411086e9005d08860b384b90b6a040408983f12bc9008e391872908ea12341108023005e1bcc2df82f724c100be373802f011a4d6a011c2210ace059c3948481091e11d4246871505460b1427f80230b96115c93086e702ce1c8c39480230b961dcc127923f1cfa15244cc84d7048603ac1b5857680471d840808022858b1b1418842a382ce1bcc08086d902260764214900d200a3abc72b90228443159c0b387290c161ba42b3810107e20884098421f8dae42920ffc7230dd21b9c27f8467011a0c420a0c73d08e218443da873b0f2e1ba42ac87410e2a1c9402481410366065483b81ff014e3b920a0c0490e7a11c430880750e82031c38a826f0282048c0ff95050aad0506374873b0e821e543da81410546150a0ffd077267e17fa06ac3df04ce0f9433a81730dde35cc0d98715060a1ef415382c50012110472d80d5042207fc2d7859109860a3c10f8d410b4a334c17283ff0e9a0be210fc6751cb61c5423183ff137610dc10f8ec48b4b19d46a08e3519a654dc29a8f3f05ba0b447ab40d587be0f9437783051ae60b1433a81730366057c06a83631a8202f22cfd03305ae3cca06ac67507be0f9415680d5086e1bbc39b90ee81ab135c24780d48b3b16742cf905f068a41b22cfc349068e44ba2ced0051f6a029c224451784c20c3a0b1cf110ab1012628b804902c516565178a6d179629420b0c07526d5007600e81608543007415041cf803a073a132c01d1b6d085e00e8264805f00bc10b414f803a053a14fc02f053d12c600e84b0813f00bc04f4273805e09ca2c6c01d2b91110e00e844280e300740384215805e0852270c01d09c10a260178288800f0074003458b803a47221b1c01d06c503be01780ee86d300741b44219803a086212dc01d04b507e600e81f88b13007450044d3805e134a2c3c02f0ba5161600e858a8aa700bc2a94583805e16e22bdc01d0b49114e01784528a470074291447f803a11fa257c02f095d03ce00e80f280a700740294115803a0452118c01d0461112e00e844a84ff00bc13f4091803a02422bbc02f1bd107a600e81e88277007409d455d803a37da2acc02f0c5d155e00e89ee83c700740f141ed805e07b20a0c02f0281155600e8a788a9b00744cd401f805e007a2a1c01d0f9514a60178b36887300bc21c42d3805e0b4a11fc02f047d149e01792708a3700bc4bf450f805e1cb2285c01d2465142600e8d608a0b00749ce4501803a44aa060c01d018113e600e935689ef00749cf44e7803a4d62272c01d2269137e00e91ec8997007481a44c1805e489217dc01d05f512ce00e919c895b007493c40eb803a03aa151c02f0545129e01790a0893b00bc7834489803a27a2242c01d1bad120e017896286470074191447d803a3252213c01d084d11ee00e891888ef00744034471805e2f9222ec02f13a1116e00e86bc88b300bc4dc4457805e26b2228c01d13b9113600e89fa886300bc34742e3805e0b8a124c02f0491087e017821e885f007479e4421805e2522188c01d062109be00e826e883f00744ed440b803a27c2019c02f00650fde00e89fe87db00bc2fa43eb803a279a1edc01d14190eee00e8a16875300745044391803a28521c2c01d13e50dfe00e89f6867f00744ec4337803a27f2197c01d14390cb600e89f4863f00744ef4315803a278a187c01d13c10c2e00e8a1a85d300744fc42cf803a280a148c01d1409095600e8a18849b0074509402f803a00ba110c3d50a1e1dca10ec3df238a43020b5cced02d60b3a0f2ca5b1702115c5c440d18bc6117c14840a5803a00bc4dc96290521028e00e8504806300c405282d8806303440188d2b014500c62648eef1d72079401840a381a2028c9f240d19dea132406840e98cf206e2068ceef00623ae40f280d101d21082018c0091d72) (q (ReplayFast.packedGroup 6 0x44742868811037609e41a6834f217a046c103857c8183195c32e9474815f1b243628e5a814b09d41d08e5a813f1aec36586c90d8a466c84f92671196016419c83471cb60c1c1d09123027205e41b08486813b06dc24f8185013a125427f87c10172027c64192730b6a1e542cb409f836e02e4079832909ad027623784c5096e03bc682408d8406071c26f408181020ab40184081810200c400ec15920b237cc89f8e6b1d960b6c025841b016e032c89284cd089207740b98207004244ec00e803305e20c0409e9137220e0d043684081a84e00c60188ee10102131c77640819d6e00c477082dd09923a4a018c03101e63bb2018c0811d6e023416d8030811b023433a95a30845023621584490cea3b8475b8e8105b6108c018809d05de34d41cc8ed906824514046409d820a0aba046c4cd1dd1020675b82dd1d2501f6066810880ef313409088208093102c58187b3015d00ae58e8af1164a0204591401b8012029403b86e9013e01f412690f51d9a006c93a821524be0abc18284d52876146470d401b80fa01dc00d873f0dce1ba43da83b70e5d006e04f807d21ea1ed4015932d002e006400d9275060a0a7a015c09d014a012403e824d20fe027c03b8ecd21ea5034202802b0e2a06dc7a482232aea41dc7758a47071501f604f809d014a01dc37480750e46023478a8695049239dc1e7823b047a01f422784f1018258b44a384b71c9648bc09180c318a234040f381f28187027404686950e46027c78a8e770dd2092403e844f018258b472583cf0476251c9178123161d0306279807d813e1c8c04684a500ee1a5473b85cb1e2a027403e80a50182118c2b091df08ea12040a090391381030603e80a2811b01f437486e7086202343da8797013e01dc0738f11014a01d404e872304a6003c157824f247e086476694ad0056003405184050e2a16a4a3d859303b60bfc0738449018205ac06180d186720b447df40c181ce0e1c4248817018603048df84c90091030e240907681832074a8f9026813f027403e80a500ee00ac37386e90f6a03cc04f80c10146030c1da800f0ec206dc2d18f490e5e54d423883b7038255d470d84b70a32291c7759217029d030e06080f300ee1ed40a340c1813e01f403a80238046028a04fc0f3014a01dc37386e90f6a115c06086950b961d0404f80d102c6030c177933c81a32c8412f409f8182029403e8723013e13e413240c188ae03cc03e80a50dd21ed493a817b08b207042548e1a813b01d40b3807d013a1e54129409d814a01d40b3825f00ee03cc48886e70dd21ed43b9800f257a4a9c04683050f3e172c14a407d80ee1b9c37487b50d8a027403e80c101a2051e93a877281a31b9c374809d09fe01f405287b50ec21274068932d002e0e0a068c0c10dce1ba404e807d014a08d424e870522ca05b46ae81a10029030637386e9013a1c8c24c869500ea0c34011806f0d8a03048fa801904fa2702060c6e70dd202742e5873f0d2a01bc362807705ee2702052c07700ea02943918737028e172c25280d1061a01bc27a8023138a030426b40d18dd20294391814704921a540e1848f01a2054c15182a70d39054e052807526da051c2e587410d2a01dc01581530aca477ca82826c82a7034405281470dd21c8c1248695094a070c03b86e70f6a113c153816281a303440524147814a1b9c3748431013a034624780a2814b034400480a4823b05fc0a340a5849a1b9c37490db08b249d403a80a5009635c42178e0a814b509c37386e921b61c1c0528077049a4d2c7a4802b00ea0474050816702a60f841828411032202f20a9c32b004d047637486e721b611641268077014612a411940a580ee093437386e921b64d2c0078075061a01bc18483e709fe00d411982d305bd01de37386e90ee21db43af815300ee01bc04e85cb064901de0a98771005601d405280770ace059c006813081a30024a9a407782a61db43b88076814b054c3af87710dd201d43da84c50146115c0bd85cb04821c140da811d01a2015c9d880a481a3172c12084c502f61c140da811d08b206dc8a0891101a106d61e08cad00d653920a9c1530dce1ba40da809d086252a4051415383fa00ac1e2815300ea059c1938345077e181437386e9036a027421880750ee22a54545827b1cfa446487b4327864e0f1403a81fd0dce1ba40da809d011a10c434483d7084e2a6c53d94f715720df43d982d7a75e4ad416b8f16864f01d40fe83d7061d09ee3af87710dce09ec1d69287064e08e478643c580ea289c1a2c3d703f9095e949925d04724d9a0feca3b00ea2a0c20586e70dd206d404e8b270dd21b9c0da843104ae00ac0468771162e2b1c1e280cd15fa4cdc3f09249111a228c456925d0c2a0ac421d8d970dc209ec5928b2d03fa2c8a0dac75f0b96009c2d687710ebe06d43da80751cee059c0bd87050b9600acaba8345164a00349ed8b22868b0d141a18fb2836b1ba43af87b502f6116438285cb0af21db43b8802b0dce06d41e6827b0ce25794aba84c5111e0b6cb1143cd80ea54120dac07502ce1d7c2e587b50af247443b881b5075e54120dac239048609140da86b90fe10f062318aef195900ae01587b5078206cc2bc8b1d079a11945c143cd80560f042e5802687831b9c374809d000d0ede382944b08b100ae58e8741036601d401583b70781) (ReplayFast.packedGroup 6 0x1bfc592802b0e6612d20f0c00921e9077ea428eea83b7010c97e898b1cb6163c66941c9837e3b9429b881e8383003c74e41bb8e2a1bba0dac51b076503be0bc8dfb024902be5638a2f06e62b2a042c0ef015e0dcc04241a196fa0d1c261419b9a5608046b440e981d22eaa0cbd2690815016e45d88710fba05340f081df0112016c04340df85c203c2064c0c901be3c5a008c0110411064600881c080470044011408b8022022a09bc011026d06360088bc0800f0044003417d802208620bdc01104b505e600885c482e700442de416d80220632029c01100a505a6008817c82c700442ae4159802215320a9c0110a15053e008955c828f004427c41438022139a0a0c01109c904fe0088c888273004470b413380220892092c01126fd04860088e7c8237004459740f180220c42051c011014503be008841e81db004455c40e780222f32061c01116a503060088a6e816300441c840af80220e12055c011164d02960088b8c813f0044185408580220ba203ec01116e101be0088ae080d30044546404580222f4a01fc01117a900ee0088ae6806f10841b3403583ca0a4200ad06720760b54842401385e234e2008c4ff006e1b243628015007e029400881a1099201a2008c03f09ea004417d916480230ac401f8015006a011427a83090d761b2c00986c5002206f411c82430946091c3ad833d22ca0a1c13094f7007604243f087e30fce49243fd885f05ce263c53d8ae507a219ec0f7403ba9ee031c06682d914f62ab4234803a80230ac401f8015006e011401a84f506121aec36586c90d8a01f4008806f23460bac62c406fa9ee098408484351e2e1f843bc87ad24920ae4134802f80362b92008c03f22ca0ac427a8015006e00d4022830900261b24362802f018e01bc00884c9099a50a4191907f1946340475e81f30bb60b6c2f3808515b60814572408588d6050ca0f8eb4805f13d436583090d9200dc00a803f00fa05e48b2802f0476582435d830d010a02ac05783f110fa1dc4007856905ee485404f822a815f15fc2b940ab80361c1c1f8857f06550216365830902f200fc8b2862b002a00dc35d86c9259a131422a80850e021c1c1158d9f075d02162df95ee80fb23041d0875101624b3201bc03709ea13fc3239164806f11e401f403589ea0f6c18483eb061a011401b807d01da0a1c27f803480fb0c3c1e88203249221646a5840d04aa1ec400d83ba806f011427a8309006e05a41fb83db07d60ee4abe9515092e20ac2d8884d03fd00de055817300fa021442c9249061200dc1f540ab89ea0f6a042c255008a1eb415f840908b603c4205407d808a0f4c12a4045861a0b3c04284ff007e0054184830d0d921b140728ad3015e064c08780ab008a080c3f0807c815f137c1e48b410fc2492444692d9261a0ac421d91870992252a055d249111a4b6498682b1087602961d59186810b13d41868b7e808b295c0878a9a80771a449869561057100de076828722c900be17d892b032e4a9a009c4ff09ea004c35281b9005e1b2401f91650c8e3d142648ebc8027004c01ac03f22c9004e32382a7005e1b2484b80c7006a1a940dc802f0d921b1418486cb0d76420c7608ebd083a018401b84b7098a422484d8659014a05e4127803b008a42440098d551f6d004e05585330ba2175400940458b82151c6cd403ba13617242fb8c2f04fe3edc0559090806b00bc36486c5213d00be01d80af008a1b24362802f09ea13fc01a8309088646ea017c0c1005e021436480450d8a0c2401d84ff0d7613140af91bb014a124a060c0850612459427f86bb0036027c16180b180324cb204fc7b70e82126412786d526d62cc2017c0850d9201143628309098a46f40178428810b0c248b2803b0d8a1b240229161013e13d427f8cb680770c3401d808500de0fc2042c6c900b20c3401d806f07a900ee36486c5008a45840b980d301b245941848f19047e00ec02c8343059a440c69a81cd02360804277902680771b2402286c502e63c6401d80c3061203048b280d901a607748b08213041a07ec10391bd204e24ac08d8347033600cc8818125016247e40ab85c70fda483444a84a109a213648dc813f03f10116364860105b6016407382d1008a02140ee817301a6036410681fb040e4594184892b0066049408d80ef21b9046e06c80d3063a178c63a84f5089503be76a8fcd033647e2042c6c905b6016407780458d4a030c32c86c905b6016416e86011eee0c340428f2b0a1a2054468867d0e9e0fc430086c901860b747bb80851e56143440c86c7008a039c05782db00b20c241d0849703ba05cca4a8e9f033631a40958f9729e63d9a042c6a50186196407386c90d8a0b6c02c80af05ba3ddc1868105010a0c241d08601092e046c3a782b30cfa0f9c46788d7071a06ec40d8133071e3e5c2a08f8882370fc410894950b363e72082d35d07320acc1f440ef80de3682073c6c901ce0ce41a382db00b20b7436282d101de43440578fcd061a003c73a40ef81de0c1c4af8f6681df568c0e48fdc81cf0b6c02c82dd1eee0b4486e81c92b464182061c6c90186016416d86c90186016436291b10d8a1b248b182cd2205030e36480c30d8a039c8d840c38186039e8b184bd015d030e30086c922960b741688f9521fa0c34184806f1a6a568c6859429071a0e6480985e3203e)))) (q (q (ReplayFast.packedGroup 6 0x4022064c68d262a4fec7be40b5872a14f49f280aba63643e2054c6a101f612fa048c48f022d021e04883df07c212cc07580870152114c05580b50766078452c40b581962752055c7bd0486146c1cd83051a9e012c953825e815302441ef80a9010e1ef407580b50156090c1d1839b060a353c95381c3055d02ae04880a9015602d624782308157024426483df096602a4a55808707c202ac3cb874b073a1ef400181b30f4616d4214800d032a41dc19c8fda81570244208830504be0f7c04380ab01d60ecc2e58de108ee13b40ad40ab8ffa032c05b825f05fa172a054c08701220f841ef811f04d60c140548567022e07dc12f93730af902a6259855308a611f42178a59076502460488305039a43043c583b128524c6c03d948e812302449b18d3d016a0ec43c5841704d64f92048c3050966002404387bd082e08e411d89170006296487a90f7053a132404894b11182172a048c01b1b2e4cec25384290b39021e377807b87c21d04079925f00f601fe04893b480f71d041f080eb00120a8418292930472245c94394b12852119c15785e3264d01de1ec800280bf10fc26688e880930a140c64039880a03c2018c48f054e32c2016c0a1038d007e131842d01e248a4abc801f014212ba001c02d007200c4595800300f628ec00d837902a6070201cc0311656000c016807b147603c405580f300360de40a98e9d251e4d2c048859900922a0a018c02d08162c0c13080ab0f660f4c33c82bf2a96216c3bf8354805b07bc018802d165602ac205868d01c623e46c8938511b62bf454192490a22073492e878b26cd00c6055802d165619e43d5840b00622bf41ef8a83032e096499c81ee806302ac01681f3165500b60f7840b25462a0c12c8197080a02ac99b93150fc22bf443f802ba4921d0412b40038156102c0168ac70d1a038c0018b030f66098416b4003800600ac87c80ce805700b456380ab00361ef459580cf0a220f7c6c88afc800702ac0168ac70d1a0fec085800301e625d4957961304d606c444d817f006239dc00d808b076a2cac00382cb0f5619e401581010b023d1a018c10b0062000c13581b102de00b40558ac70d1a102cb098af112ea4abc44d8b230dfe0d7402f819301c6112401c8b2900ee021c3ec812f0fde04ac0ab835b025a049c4228103021901de745891c805b0c1420580ab1606009c03d8a3b01ca2ca495c8b0f0ac623d4591400381fe28ec03d8305081603fc51d825d019205240168b03000616a45918077105a1fd4905407788162b1c07180ff147609740558149019200b458180030b522c8c0bb807f0212031c03b407f84ba067a001c40b158e038c08580ff147609740558b290f5e000c176810880ef49741588282800702ac59487af08162b1c071868d07f603fc51d825d029201fc1438077106a052c59188df11b6239ca30884124922bc492e86fb29020dbc158800305560c4c0de827115f901fe0558b290f5e00b4581840b158e038c35680ab032e19e49518b2a80ef18c40859440805b102c56380e301561a34085803101fe28ec03f825d029225844b287b312ce4ebc06e8f1710b202a492488e1005a05d403b40ff81fe02e4541812f860a02ac2058ac70d1a038c7c5938515fa3e4c59540c98816042c0188b0f010628ec0648b2901fe009c0d2826b015618cc05c83050882065c7bb828309f6122a07fc40b01722a0c12c814901562c0c3d9896710c2200407f8197259e355a085cb1d021604bc0134129a8d21412085c0270036042c5958129164504be03c808101ea2c3c0558b290a5618cc0d684490a6e1c6c47988f110ae2334236958108762b1c156805322b9042e07a80f30e0a159451d960f019e042c98d87bd19de08c45be412980f2020407a853b044615a40d684490a6e14d409486c3129e2bc2094c0ab0816229445588c310c6259c5818e77076a36b2064c0c901cb006c20580ab1606259c42d88c3025d032605c8a830156102c00d8b2b060a4c2c563407b881602ac581819301ca0cac4b3885b1186217442087b301922bc40ba80f105c2042c0fc807b00fe259420181291652006c097c8eb165504a69f09481211a186461b40e58216102c072840b04ba2c0c1fa80ab033a259c43080f124522c8c0bb82370f6603240a9834d05c2042c0fc807b00fe064c4b0896501e6100c09487c723de04bc146801b21ca42c20cec10b160602ac3d9840b032606746ab8a8301ae2cac33c83d312aa079a0cec40b01cb03940f3410b960602ac3d9840b04ba064c58792ff01062ca400d8b2b25de19e41e982bf01e22a0c2f9885d10c216643fa87e90216041c11780c70802067419581490e0e311c96341f99606102c0c981e521aa07e43f3885f0036263c59541f98816097458381e789e62c5a0f2c0f5006104060f38a8303fa2bf439a81f916521eac57883f90202214c15a8b1f0dfe0d4c59182e5019d040620581e7150607f457e859903f22ca412c880111523d640f2810105ca2c8a0feca8308164b842cc8637032e48f447241f98cf2079c57886fb15061eac0fc8afd06ae23ec1148b1c83f32a0c20592e10b322c743ac8197108d079e0f385af25c22bf40f9cd9103df0c1456341e78e9e102c1ac8b0303ce19e4ac341e7876a579c1de41e595e21b0c37f8507260e2bf43d5835711b618da015cb2315e2) (ReplayFast.packedGroup 6 0x2c079800525e9005e0d0859f02d5003600580f3000a4bd4003800d0822104c005800501ba005c011804106ee13041cb85d9043e093a020c023000e003420880f3000a037400b80030016013402a8b7d09ae4b442b38565023e36341cb86430085008e003800d082203cc00280dd0826002c011804100aa499426b404181e60ddc0628799242a134c3ca879d048a323c2b4856d086e165c05c84dd09ad005e00b806d0f31008e003800d082216ac07f8397002e1e62006c003000e002c079800501ba03c40a1815305520a9c17a829916fa00340d5879900aa135c6d9804325a2219423a856515d900361548153000e002c006801b24ea474469c400d801603cc0028b7d054e054c0038a3f23a20a52003c00700170bbc078800b001a08ac6cc8041004600f421e8b091b3e105412740418bca17ac3fb4023812a0874488902b14c60a92006c00b000a03cc4d9800d05de002c011803d0db60d841af82a701e2584c079800501ba4d3426b86ef198e16b4a79400d85de002c011803d0db60d8415380f12c2603cc00282a904ea0b6470a80dd00364c6c23d80032bfa135c2da81b31ae600344718131246257941a183d907e616a48398baa80470bbc00580f100824c6c011404181e6001400589b300820bbc14d80f10ae615b402e826702cd0176388818f11fa1d6c113892509e61552020c2ef001603c418c818304d6523c245400b85de0a9c07883a1048e05f420984d5049e15f41ef8399242a002c0118167246e25cc17d84f30ad1008e08f816680170bbc0be80f108260e8412782470afa13541cc9215054e0aa4b09800b0af243d409084f30ad5002e17780f109aa0e6400180f302d60a9c0be84130742093c123857d2c2624ac90a886507c20aa4002948f09160d9409f84f301d215c46b681a329bd001e07989c1000b002c00286270c5608d49b94005801600142088007054e01041fe8b7b010e008c259853f01d60e5c90a805d0ad9018616880511015017600d83ee8047001c153800b000a1044267808709aa0104264800903f6034c06780d9084645547658baf10ce21cc01180d118ea13642758c711301008e00292a326e5001e1828005899e002c07882f501ca0a6417782a70286058c02084c900120374003800507ce377401191872406152c11a83f0804703c405193611046152c11a883b0275001607880051046028a003c00b01e20bd407284c900820ff417781430046084c5fe803303961944001818902d60174003856c80bb41dc0ca805185a20ce41a38fbe804703c4177800b05ea0394264804107fa0a9c14c815302c61334279800307e226640118769046a4abc27e85bf0e26151c521819523fe29a2020c00b09920024020846300a203c415382f505de125421d84f301ca0b1404684cf018e14f402e80c1067e43cc532405d90ea09cc168816b1926232c76540518082002c2648009054e0c1424a943b21ea044402084c900120a9c24a862d060a4b0448f927c8083133c00482a700820bbc0c880871a690106004800b054e010493a801b00a2051c0728d3880a30104004830521ea0172020c00b054e1324004800300a202d40438305036e017414d8dbb053a117c8c381110082021c05a816b01d24a8c259815903be0e0452f405d8016104c04380b500060a9c2648009281a50ec0b5918701d24a8c3b080eb254d0146004800b054e054c0a380e5058a086a005c00b016a00f4043853f015612ca01ec1230005002e264800901e20a9c17784cf001600567568ee508d638cc02c9103059a4942005c4c9054e03c417784cf00a2064c7568e7b001241fc772933302a6058c06380dd011242e445d800b00c2219c438920d1036040400a803d00ba419c8e1903720d2136404e942c80bb0e3c19c80a723a2336201ecead001241fc77288bb10e2206c433920d032642e4030800b011200f43a780e1021201741c740e1801241c498b805d867212e466c401581ba002415380f105de13242678e7b00a23ab40c9907f1dca022485c800b1176219c906882500ba0184070803d05c2031c933801502061d3c0848d1f2116411c32e942d2a8e09dc26c81c5274202341a541099c661f241a88c6b21e609840878202820703c417784c9054e133c756800920fe3b9402881932172018473d9267002a03740a993330112002c45d8867241a040441282e102c6040c3e48c6b2b6a136404ec57527424afc0db809d280a5852081d08b208e197413b838d23b504060638aed0372122400d80e9175614940808a5317ea07b41074101a2ea5124876405181e20bbc00482a72666054c2648e7b1d56133402881c903e90146028819a80670364069803281cb003c0a983f1040e3b4206ec2a7000612ec49684bd05522df425b804309c64e8497a404399a6396c4a58baf10e21f74021898b03b60e04a2840d1855e112c63a40cf81564a8c13380b5010e1bbc0d980ad82c2145437793730442084c0fd80030992033c57a86d90396299c0b58d4f01ba039407f80d109920394110816b03863eb47db8fa31ac602b475140ff80da1062056c1c31f6e123c056884301d1039619d83470a6e413206ec0dd06760d1c82840dd9fb60ce47da40cf82c2145411082130006132483b8347092213241098221019e058428a80dd05a23f1206ec53105a23f1a067d0251e3a)) (q (ReplayFast.packedGroup 6 0x42fc3198027003e03bc74e8172803f04140bc8173272a007c9ae40198032413a008c009004200740058005002e16140088296804300742ad84c9003a0024010855b009600aca09806b001600cc656402b804200742ad802b0096010a019c02100120074005804b0056010c079941300d6337c16d8dfc8043002400e800b0066539407980211b0d00ce0f5801d80120072014c0f31fbe3e9c16e8f1e80430b6c666400b860a002c0038715235a009a005c0a3000e1c548d6800b0c622de400381b90e3a259c1d4400b800a002a00ec0050146002e87380170016007408a81ad060a001c38a80f31c2a09d489e863302f10076178801d001600f41d28b5500190076005805305e2001c38a800525060b242ed85eb004200f400e8b551c6a32c419a402181e60454aeb807109ad007611c800b05e2001c38a8005007a183409e9461034e15ba005c2f100160574006d435000d002e17982f1060a0fc466183e716aa0af411a80fd0a4d001e006800b000e00d400d8828803303cc89082dd1ec90036004800701e200d400580f3000a000c00c82af0462583c00682f3274600742e580271b860cec4c9904e803b001c01a800b272a01d49ae400d800e003200cc035000a0d8c1574007800e007405a8021003203cc0048db305f210e497a40198042007405a80350822002c3de8007000a0024001818100320dac39782af00521c14289402981e6456466f94a306720b7489040198e4633bc12880190f310086700801d804600d4208800b003a022c00380f3055a162c27b823100ce01941828be305f1007601a800b0f7a001c07980090046000c010801d00521cbc97a80370462084c2a840298042007400180230016006c004800701e606cc9b984cd0342130c66982f90a6a50c479f40218006008c00480350822002c3de8007030200dc397805319dd0076011800b0036002401a841101e600840148e35078606cc05e8087096602b400e84490a6e3c3a010c009006a002c3de80f3004258a4397803301f2028a019c23103c60a22010c00b0036002401a800701e60be4010808700660fba01bc7232c5217ec8ac4035801603cc0118035138200dc02990e900aa01340274055807a0e9c2e5404f804603cc01a89c1006e014c002800b009e103c02a83690079015607989c121d210f42e54053817602fa027c023006e03cc01a89c10016001498d80f109b6583c20787290e4608b4145803c806f03cc4d9803580460ab4005804b097a00d401b8e772a6a05ea01bc4bd00960ab4078802b2a6a010c0bd40358046012c08a800b000a02440f184cd007a103c36d818b1c6a0cc2005c00b0047001412f400b8016008c01a83f1001603c402982f105e6008c0278035055a001c13783e72c1e38d41cf828f05c6056c001858b046a153c039803680a7002c006c0f1000a0032027c035001603c40038005012e013c008847e809f002c0788005001a002c04780f105e2013c0d681ce809f350401a8023055a002c0038005062e014c1cc8e9d009d014e0798d28809f03c417882f305a60e6415d8b55051204741f882350136000c01bd1590712337a01ac00b01e200d40478037008a057c05180530b6603ec2d782c109061d32022c09701e2010e05186a101f612fc3288ea6806f010c01140358046002c01a804f006e010e1f186ee806f08c4b0780f101e600dc0218b7d05e20b2494180270bc64e4c105404381ae0fa201bc005008500d601182312c1e0ab40058079000e0014a09806b1a5a00d401b80f3000628fc040842b084a068c6744035a826008c118800b01e6011401a8399147e2df201ac06b004608c4b078e35076a002c0038005066a0504a0d85eb0dbe41d41648035050604cc226880d06410116a0980670046002c0788e3501ee01ac002836d0f3a0c0c1cc80438282028a015c115007a1b6c02580051ae212cc075847f2c1e1e743cb92f1121d008e01180f30056075c06580911d5500ae00580f1004630a403580a90145008e00180f30016385401184db148626cc0028cb08047002c07880f313820bc401189b306d200ac37a8b84805703cc4e08e1506d200f437a860316aa29aa011c00b0046509c07880f313820bc470a82ad000e00140b28a9d06e22a3ca3087d11d3a32b43018b5480470f2c1eb8a9c80170c141dd800b008a2b8c34680e32652002c5718045095a2aec12c8f8b266e2dcc3f083e10055002e02292a30016011495180b900be2b8c5eb8d9116e5002e5718007077629c4041825d27322f5a003c0091752001c0058005055e03c403a80e901e600140019571004605ac02193950019010e838913300830d1c098402381e600140f48115017243dc1b18b451c29002e3de90c1263601d407480f3000a002c12f800306c638d429f816a8017000c079811f017250340b540079752006c5d580e90082002c1828ad7000e028a005c1b90406008a003cbab0372002c47c8007072501065d583dd154d008e5bc844522e5005e00282ae801b439c051400b837236445b040078b324b22002c00d000e002c079800501ba000c01180f102c6054c17a829916fa130c19d80170db6003c7978e4707e219cc105860f07d9008e01180070006003400580f3000a03745be84c303420cec00b86db001e0024afe84d719a649940d982a70a6a010c48d8f3e8047) (q (ReplayFast.packedGroup 6 0x3e6c9d682bb0f3a1e5c08894b68093003c84c4047801e40ba022c00f20f1010e00790968083003c83540298f3e00aa011c01f0069003e007802280330c14008400f801e0284001800f00f2079400c804100864f9415986ef0006003c03c81e500320104021841b054e0d0c19c81d100523362021c00f00f2079400180190686123c0e8832480530ab424795350126013424d8b4b0db64c6c19980f0803300a40598003001e01e40f28339091e006402683768053003c03c81e5000600a41a38339091e04447ec4029801e194c2478029016654d400d836b000601e40f28339054e004c87a91d10031004e049804d01e20fc41f493ad1f362d2c00984328053003c050800f0ca6123ca9a801b000601e40f2834303a20a9c04c8029007a021c87a8305090a5034028816a807b031c00180f1052e103c26f8113024a041c3f187e70fd2230c42f88e525ba434c2304029801e006c001807903ca0d1c19c81d1034200a49ca83990f7a10440a2400f801e045415380f3000601e41568043008200f422480810bba1b6c1a48059215a018c89381192c66028c275852f14b23acc2594043801e045407980030462010c2c280b7006a14b4030816a8087010c007809121f208c40228090801f003c02682a703d2003409481a9011e011c06d80f1026a028a023c049001e04a40d481e9001a03cc09b830525ea23f40234049801e0a9c0f4800d06d643dc094801b23a202e402b83ef105201340478305065a06d46b9949a801f35040798003001e010470a400f80860ab407980030092003c9d881d5006a09ac209852d113605ac00581a10346092c1d08f9317ba03a43eb954e801f012402180f3000649940d7800f060a06840298046801f03c404b815f07ce0fc495b82d3001e56b2024c0f30086000cb078035060a0684023c4110826060416382c3048e57eca47404186860102018c7af0d1a556a00ac015004500be182802e802b00c400a804900f2011c00f80f304b20c1401581d30abd00c6024804700f200e4043804b009e00c45ba404f819a041c3f488e5000a09640ee93990c6e00ac344847e809301e406681070fc61fec0238039002a00fc1ee8305009200ba023c079007207741ea80cd020e1f8c3f387e91186217c47280471ace263c01f40479722433c052403b81e20b8401c8015003e118c066800501e609640278a3f25de518408387e5114e2e4456680a50a4a111c33c90c48073006c0048015000a0abc07a80390142435201cc015000a0024157803b01e600e43b88ecd008e4a0c11940478006001400482af03ba02841828011029a059c261403b80721d840078771076a006c0048015000a077425980eb055e01e4025845d019603d410b81b500760c140088003029a0e045b7925680771d8402580eb001e032c0da83e68073077401c8009002a007c00280f3055e032c755403981e6005400f89b2806300c4019c305005500c6066825901c64cdc15b87e0802b0334079825903ba002c01a800700561c540718033266e1f943f087f524920adc01c8319002a2704158925d037203041408083018626cc01882d8802b00d418c8009001600ac1fd81dd00f634d405a80eb037e30a426684c9008e3ab400a881f20fe3b9402d80028073002401a800507c2003c1578003007202d425980eb0462024428081850992077c5b44039806a000c0058005055e10441f080070e2a03cc05185210506396c1ba92f502363a740184033800e04e4005802b01c6033412c933700721f943f087e911420adc47280332b0200fc01d81d9031a141c29c8002807700fc1ee80cd03ba053c72a80e68073002c01581b901d24ce2019c0e3019201f2008c02d005e03040198a2700360042019c33f01e60f942d980031d9a1652017c02d005e06ec538402f805600b4060868d067e038c3de8653003e1cbc37b8a730f5619e40198a512182371c513402d8142008a015c03915a600ac016803b005e2b945718319145e01fc02f8a7a807701dc016803915a600ac1f5806f01e619e40438f83019a29ec00e917c805b2b7401c8ad300560fac03783b507be0f8453d8ae5000603342d0815503e2200c6d6402b805600b451783190076015600281c0807700b4567802b145e00ec1f58ae3254629ec066825900062b2c3ba8adc8077001438a8066805b00ac01d801d145e02e40168199000e1c5441f403b805628bc002803b000e24dc571403b959e00ec57283eb00de29ec12c80cd0cf2015497c402b80ca00ac5724065a54629ec015802f00be2b8a015cacf078e01bc39a819300561c5400386530b52007c87a8adf159624c44808841000602bca63402b87d601bc33c806514f600ac56e4065803a0194571406b9206233448088ed0d51019e49b800680bf000c0a6838100bd01961bd800280bf009c006844880bb007c013403b8f5e1ea401d40558b422b72027c13902da2e3a006c00d000a06b412f400d803e0032021c715000d00de2468035801603c2019c68d07f61eac39a831b271d00ae1ee8759100612aa008ca2f0022030453887af067e033426585251f164cdc99c8a7314a21f8404383e1249249741588f30803b002400e8005055e123c010c1bb000d007600f801d00ea05a42b9401f800a4982008c4f314c9002e010801d060a001c38a800b01e60014008800925ea) (ReplayFast.packedGroup 5 0x4003801f000a0024001809e80130014003801f000200b40078085004d000e0018026800b001c00880088007001c00280028013001c00f8027000e00b40048007003e0004001833f06e600cc0148679001a4a8c00583d7029a0024079804100960f8465e804d030d003e0f08008801b0024003801f00020cbc0f0833680170024003801f00020c7c0f08314800f000405880070016004c013400b8002095400386790051001e004800d000e1c540058001001e09540098015067e09ac18c8f93009e015400b8975195e0dfc1fb85030005005e00e80f301222df200ac01d0002001c02f830e80270024003800100060e041ba833f063201541bf400f8e9e0082002c38100090006000800f0023000c002838100b9001600c800880030024007801f000600cc008802300120054000800517ae4a8c55d40058012003c000801f004a43d400d8b5680031d3c00780130002005c00f802e80031d3c00780170026003c002825f0182007c0028003055a03d41b98463008e010c31d8619118a479414987d5000200f41ff84730089004e33c800f003e00a2007c009001e001c00180150056004c01880db007e4a8c02a802706ea01a2018c013001e001c017c02f0005004e004800f0026036c0158015000e000c013837500624a8c02a8a8a8063002455e8b5701720662009c0090056001c005801325462eac3678a7280570024015800f0062036c00a80f3000a012412f80ed09620352018c00f000e000c015802f86f60302015c679001e00a60798048802700540058013144d003e004801d00160054009800f00522af47c980ed002a0074003800b154e2a540a895808053007400a80ed0006001c3d483d9002a00740058679154e01ac018877d1261008e1b98026802f064c0178008802700540038aa70d9e03b2007c33f002a289a004c009006a003c0508016801f000c0078037006a194c013824d08a205e402486790055003e0018023049a003c01a8013000a0abc07a845102f200a4015c02b01ae00e40b2402b8bc22e52007c0030046093406f801b2a6a0dac01a801300a2003c092802b005319e41ec803a801f03d400780290bda2a7a028c0df02a637ec87b825f0db6014404c8420805700ac1be9258805729741b88a4e8017002c015401185c20042028c3330055013e170824a809b0b84161400f801e415a025c00f1f6500f600790808077003c8384013876a005c03c80f5091e028415380990076006c1b59535002600f4025939525e9012e00780f5091e26bc001403b802e028407a8451147e0a9c07880790076059406b83e902e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35927 : (runProg 6 (evenMask 217) (s35927,get4 s35927 0) p35927).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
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
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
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
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6653 := (m.poolC false [40, 43] [30] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [30] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h22 h44 h48 h82 h84 h86 h88 h90 h92 h102 h104 h106 h112 h122
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35927 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,Z7128,(R u1 Z3 1)⟩,⟨Z708,Z4849,Z708,Z708⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5972,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2548 49),Z6536,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z154,Z3661,(R (R Z7260 u44 44) u82 82),Z154⟩,⟨(R u22 Z881 22),(R Z5105 u90 90),(R u22 Z881 22),(R u22 Z881 22)⟩,⟨(R u104 Z1855 104),Z6088,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u102 Z2787 102),Z6692,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z354,Z3876,Z7484,Z354⟩,⟨Z1174,(R (R Z5535 u90 90) u106 106),Z1174,Z1174⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z6200 u82 82),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u127 Z3045 127),Z6844,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4498 u48 48) u112 112),Z7728,(R u79 Z543 79)⟩,⟨Z1410,Z5730,Z1410,Z1410⟩,⟨Z2326,Z6342,Z2326,Z2326⟩,⟨(R u63 Z3239 63),Z6989,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3505,(R Z7165 u44 44),(R u65 Z24 65)⟩,⟨(R u15 Z726 15),Z4908,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6011 u44 44),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2623 113),Z6564,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3710,Z7296,(R u84 Z187 84)⟩,⟨Z960,Z5149,Z960,Z960⟩,⟨(R Z1894 u38 38),Z6119,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2852 127),Z6729,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4012,(R Z7625 u44 44),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1259,(R Z5572 u90 90),Z1259,Z1259⟩,⟨Z2109,(R Z6226 u82 82),Z2109,Z2109⟩,⟨(R u122 Z3099 122),(R Z6889 u92 92),(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4636 u48 48) u112 112),Z7785,(R Z590 u44 44)⟩,⟨Z1482,Z5774,Z1482,Z1482⟩,⟨Z2367,Z6434,Z2367,Z2367⟩,⟨(R u127 Z3259 127),Z7034,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R (R Z7197 u44 44) u82 82),(R u1 Z41 1)⟩,⟨(R u79 Z746 79),(R Z4978 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1783,(R Z6036 u82 82),Z1783,Z1783⟩,⟨Z2681,Z6607,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z238 65),Z3773,(R Z7388 u44 44),(R u65 Z238 65)⟩,⟨Z1069,(R Z5420 u90 90),Z1069,Z1069⟩,⟨(R u102 Z1957 102),Z6140,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u104 Z2899 104),(R Z6761 u82 82),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4174 u48 48) u112 112),(R Z7654 u92 92),(R u65 Z449 65)⟩,⟨Z1296,Z5606,Z1296,Z1296⟩,⟨(R Z2212 u44 44),Z6270,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3154 127),(R (R Z6912 u44 44) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4700,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1506,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6472 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3316 u112 112),(R Z7070 u92 92),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3618,(R (R Z7235 u82 82) u92 92),(R u1 Z92 1)⟩,⟨(R u15 Z766 15),(R (R Z5017 u48 48) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1817,Z6063,Z1817,Z1817⟩,⟨(R u113 Z2727 113),Z6663,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3829,Z7434,(R u15 Z305 15)⟩,⟨Z1129,(R (R Z5503 u48 48) u112 112),Z1129,Z1129⟩,⟨(R Z2002 u40 40),(R Z6170 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2955 113),(R Z6819 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z496,(R (R (R Z4405 u48 48) u90 90) u112 112),(R Z7685 u92 92),Z496⟩,⟨Z1382,(R (R Z5668 u48 48) u112 112),Z1382,Z1382⟩,⟨Z2276,Z6306,Z2276,Z2276⟩,⟨(R u122 Z3210 122),(R Z6959 u92 92),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨Z684,(R (R Z4764 u48 48) u112 112),Z684,Z684⟩,⟨Z1530,Z5918,Z1530,Z1530⟩,⟨(R u113 Z2529 113),Z6500,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3392,(R Z7107 u92 92),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3463,Z7135,(R u1 Z7 1)⟩,⟨Z712,(R (R Z4864 u48 48) u112 112),Z712,Z712⟩,⟨(R Z1628 u24 24),(R Z5983 u92 92),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2570 113),Z6547,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3668,(R Z7269 u82 82),(R Z167 u20 20)⟩,⟨Z934,(R Z5120 u106 106),Z934,Z934⟩,⟨Z1859,Z6094,Z1859,Z1859⟩,⟨Z2806,Z6703,Z2806,Z2806⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3880,(R (R Z7573 u44 44) u92 92),(R (R Z377 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5544 u90 90) u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2084,(R Z6211 u82 82),Z2084,Z2084⟩,⟨(R u127 Z3056 127),Z6854,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4522,Z7737,(R u79 Z551 79)⟩,⟨(R Z1418 u20 20),Z5741,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2338,Z6406,Z2338,Z2338⟩,⟨(R u63 Z3247 63),Z6998,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3536,(R Z7173 u82 82),(R u65 Z28 65)⟩,⟨(R u15 Z731 15),Z4919,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6016,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),Z6580,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3722,Z7305,(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5155,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u102 Z1900 102),(R Z6124 u92 92),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2880 u40 40),Z6738,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4036 u48 48) u112 112),(R Z7635 u92 92),(R u1 Z411 1)⟩,⟨Z1274,(R (R (R Z5582 u48 48) u90 90) u112 112),Z1274,Z1274⟩,⟨(R Z2131 u106 106),Z6242,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u122 Z3109 122),(R Z6896 u44 44),(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨Z602,(R (R (R Z4658 u48 48) u106 106) u112 112),Z7791,Z602⟩,⟨Z1493,(R (R Z5784 u48 48) u112 112),Z1493,Z1493⟩,⟨(R Z2373 u38 38),Z6440,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3265 63),(R (R Z7041 u82 82) u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3585,(R (R Z7215 u82 82) u92 92),(R u1 Z45 1)⟩,⟨(R u79 Z750 79),(R (R Z4987 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1789,Z6042,Z1789,Z1789⟩,⟨Z2687,Z6615,Z2687,Z2687⟩⟩,⟨⟨(R u22 Z250 22),Z3799,Z7412,(R u22 Z250 22)⟩,⟨(R Z1074 u86 86),(R Z5436 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6150 u44 44),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6780,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z459,Z4186,(R (R Z7662 u44 44) u92 92),Z459⟩,⟨Z1305,(R (R Z5628 u48 48) u112 112),Z1305,Z1305⟩,⟨Z2219,(R Z6275 u44 44),Z2219,Z2219⟩,⟨(R u127 Z3165 127),Z6917,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4714 u48 48) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,(R (R Z5857 u48 48) u112 112),Z1510,Z1510⟩,⟨(R u49 Z2513 49),(R Z6478 u92 92),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3320,(R Z7077 u44 44),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R Z7240 u82 82),(R u65 Z117 65)⟩,⟨(R u79 Z789 79),(R (R (R Z5038 u48 48) u106 106) u112 112),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1828,Z6068,Z1828,Z1828⟩,⟨(R u113 Z2738 113),Z6668,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3854,Z7440,(R u15 Z317 15)⟩,⟨(R Z1151 u24 24),(R Z5509 u90 90),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u104 Z2009 104),(R Z6176 u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u122 Z3002 122),(R Z6825 u92 92),(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4418 u90 90),Z7693,(R (R Z509 u90 90) u106 106)⟩,⟨(R Z1389 u92 92),(R (R (R Z5689 u48 48) u106 106) u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2289 u106 106) u112 112),Z6314,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u122 Z3216 122),(R Z6971 u92 92),(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨Z691,(R Z4813 u90 90),Z691,Z691⟩,⟨(R (R Z1548 u86 86) u90 90),Z5956,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2533 113),Z6512,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3397,(R Z7112 u92 92),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3488,Z7143,(R u1 Z12 1)⟩,⟨Z716,(R (R Z4890 u48 48) u112 112),Z716,Z716⟩,⟨(R u88 Z1646 88),Z5991,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2594,(R Z6552 u44 44),Z2594,Z2594⟩⟩,⟨⟨Z176,Z3686,(R Z7280 u82 82),Z176⟩,⟨(R Z940 u20 20),Z5128,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z1863 104),(R Z6103 u82 82),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2826 63),Z6716,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u104 Z386 104),Z3886,(R Z7583 u44 44),(R u104 Z386 104)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5548 u90 90),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2090,(R (R Z6216 u44 44) u82 82),Z2090,Z2090⟩,⟨(R u127 Z3063 127),(R Z6875 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z562,Z4542,Z7756,Z562⟩,⟨Z1464,(R (R Z5749 u48 48) u112 112),Z1464,Z1464⟩,⟨Z2343,Z6412,Z2343,Z2343⟩,⟨(R u127 Z3251 127),Z7007,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3542,(R Z7186 u82 82),(R u65 Z32 65)⟩,⟨(R u15 Z737 15),Z4964,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1735 u38 38),Z6022,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2647,Z6587,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z213 1),Z3739,(R Z7341 u92 92),(R u1 Z213 1)⟩,⟨Z1023,(R (R (R Z5174 u48 48) u106 106) u112 112),Z1023,Z1023⟩,⟨(R u102 Z1907 102),Z6128,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6745,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4108 u48 48) u112 112),(R Z7640 u92 92),(R u1 Z424 1)⟩,⟨(R Z1285 u90 90),(R Z5591 u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2141,Z6250,Z2141,Z2141⟩,⟨Z3124,(R Z6902 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R Z612 u92 92),(R Z4664 u106 106),Z7815,(R Z612 u92 92)⟩,⟨Z1497,(R (R (R Z5819 u48 48) u106 106) u112 112),Z1497,Z1497⟩,⟨Z2384,(R Z6452 u92 92),Z2384,Z2384⟩,⟨(R u63 Z3271 63),(R Z7047 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3594,(R Z7223 u82 82),(R u65 Z66 65)⟩,⟨(R u79 Z754 79),(R (R Z4998 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1799,Z6052,Z1799,Z1799⟩,⟨(R u84 Z2691 84),Z6622,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨Z275,Z3813,Z7420,Z275⟩,⟨(R u22 Z1083 22),Z5454,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u102 Z1967 102),Z6155,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2929 49),Z6784,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z473,(R (R Z4354 u48 48) u112 112),(R Z7674 u92 92),Z473⟩,⟨Z1344,(R (R Z5643 u48 48) u112 112),Z1344,Z1344⟩,⟨Z2229,Z6282,Z2229,Z2229⟩,⟨Z3191,Z6935,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z656 79),Z4730,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u22 Z1514 22),(R (R Z5865 u48 48) u112 112),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2517 49),(R Z6484 u92 92),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3326,(R Z7095 u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R Z7246 u82 82),(R u65 Z128 65)⟩,⟨Z811,(R (R Z5052 u48 48) u112 112),Z811,Z811⟩,⟨Z1846,Z6078,Z1846,Z1846⟩,⟨(R u113 Z2745 113),(R Z6676 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3862,(R Z7448 u44 44),(R u79 Z331 79)⟩,⟨(R u88 Z1158 88),(R (R (R Z5517 u48 48) u90 90) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2029,(R (R Z6188 u82 82) u92 92),Z2029,Z2029⟩,⟨(R u122 (R (R Z3015 u90 90) u106 106) 122),Z6830,(R u122 (R (R Z3015 u90 90) u106 106) 122),(R u122 (R (R Z3015 u90 90) u106 106) 122)⟩⟩,⟨⟨(R u15 Z513 15),Z4452,Z7702,(R u15 Z513 15)⟩,⟨Z1395,(R (R Z5702 u48 48) u112 112),Z1395,Z1395⟩,⟨(R Z2293 u112 112),Z6328,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u122 Z3222 122),(R Z6976 u92 92),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨Z696,(R (R (R Z4822 u48 48) u90 90) u112 112),Z696,Z696⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5962 u82 82),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2537 113),Z6519,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3418,(R Z7116 u92 92),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,Z7160,(R u65 Z20 65)⟩,⟨Z720,(R (R Z4900 u48 48) u112 112),Z720,Z720⟩,⟨Z1659,Z5996,Z1659,Z1659⟩,⟨(R u49 Z2598 49),Z6559,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3701,(R (R Z7285 u44 44) u82 82),(R u84 Z183 84)⟩,⟨(R u84 Z950 84),(R Z5141 u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1885,Z6110,Z1885,Z1885⟩,⟨(R u127 Z2846 127),Z6722,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u104 Z392 104),Z4000,(R Z7592 u44 44),(R u104 Z392 104)⟩,⟨Z1241,(R (R Z5566 u90 90) u106 106),Z1241,Z1241⟩,⟨Z2104,(R Z6222 u82 82),Z2104,Z2104⟩,⟨(R (R Z3094 u44 44) u58 58),Z6881,(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨Z577,(R (R Z4576 u48 48) u112 112),Z7763,Z577⟩,⟨Z1478,(R (R Z5764 u48 48) u112 112),Z1478,Z1478⟩,⟨Z2348,Z6420,Z2348,Z2348⟩,⟨(R u127 Z3255 127),(R Z7028 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3560,(R Z7192 u82 82),(R u1 Z37 1)⟩,⟨(R u79 Z742 79),(R Z4969 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1762 u106 106),Z6031,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2671 u20 20),Z6592,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u65 Z227 65),Z3746,(R Z7357 u44 44),(R u65 Z227 65)⟩,⟨Z1049,(R (R Z5187 u48 48) u112 112),Z1049,Z1049⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6134,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u88 Z2892 88),(R Z6753 u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z440 65),Z4142,(R (R Z7647 u44 44) u92 92),(R u65 Z440 65)⟩,⟨Z1290,Z5600,Z1290,Z1290⟩,⟨(R (R Z2159 u44 44) u58 58),Z6256,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u63 Z3140 63),(R Z6907 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4680 u48 48) u112 112),Z7840,(R Z616 u92 92)⟩,⟨(R u22 Z1502 22),(R (R Z5833 u48 48) u112 112),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6459 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3294 127),(R Z7051 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z88,Z3614,(R (R Z7228 u82 82) u92 92),Z88⟩,⟨(R u15 Z760 15),Z5009,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1812,Z6058,Z1812,Z1812⟩,⟨(R u49 Z2706 49),(R Z6655 u44 44),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3823,(R (R Z7429 u44 44) u92 92),(R u102 Z291 102)⟩,⟨(R u22 Z1093 22),Z5471,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z1977,Z6160,Z1977,Z1977⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6806 u92 92),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z481,(R Z4376 u90 90),(R (R Z7679 u44 44) u92 92),Z481⟩,⟨Z1361,Z5650,Z1361,Z1361⟩,⟨Z2237,Z6287,Z2237,Z2237⟩,⟨(R Z3202 u58 58),(R Z6941 u44 44),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4747 u48 48) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u22 Z1518 22),Z5872,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2525 113),Z6494,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3355,(R Z7102 u44 44),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z141,Z3647,(R (R Z7252 u44 44) u82 82),Z141⟩,⟨(R u49 (R u1 Z831 1) 49),Z5092,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1851 104),(R Z6083 u44 44),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u22 Z2768 22),(R Z6683 u44 44),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u79 Z344 79),Z3868,Z7458,(R u79 Z344 79)⟩,⟨(R u88 Z1165 88),(R Z5522 u90 90),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u104 Z2062 104),(R Z6195 u82 82),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u63 Z3024 63),Z6836,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4466,(R Z7723 u44 44),(R u15 Z525 15)⟩,⟨Z1401,(R (R Z5713 u48 48) u112 112),Z1401,Z1401⟩,⟨Z2301,Z6336,Z2301,Z2301⟩,⟨(R u63 Z3234 63),(R Z6980 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z704,Z4835,Z704,Z704⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5967,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2542 49),Z6527,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3445,(R Z7123 u44 44),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,(R Z7132 u44 44),(R u1 Z4 1)⟩,⟨Z709,(R (R Z4855 u48 48) u112 112),Z709,Z709⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5978,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2551 49),Z6539,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z159,Z3663,(R Z7262 u82 82),Z159⟩,⟨(R u22 Z882 22),(R (R (R Z5111 u48 48) u90 90) u112 112),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R u104 Z1856 104),Z6090,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u102 Z2793 102),Z6695,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z364,Z3877,Z7486,Z364⟩,⟨Z1181,(R (R (R Z5538 u48 48) u90 90) u112 112),Z1181,Z1181⟩,⟨(R u104 Z2075 104),(R Z6203 u82 82),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u127 Z3049 127),Z6846,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4500 u48 48) u112 112),Z7730,(R u79 Z544 79)⟩,⟨Z1413,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1413,Z1413⟩,⟨Z2327,Z6344,Z2327,Z2327⟩,⟨(R u63 Z3241 63),Z6990,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3506,Z7167,(R u65 Z25 65)⟩,⟨(R u15 Z727 15),Z4910,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6012 u44 44),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2624 113),Z6571,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z189,Z3716,Z7297,Z189⟩,⟨Z961,(R Z5150 u106 106),Z961,Z961⟩,⟨(R Z1896 u38 38),Z6120,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2855,(R Z6731 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4022 u106 106),Z7630,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1260,(R (R (R Z5573 u48 48) u90 90) u112 112),Z1260,Z1260⟩,⟨Z2122,(R Z6227 u82 82),Z2122,Z2122⟩,⟨(R u122 Z3100 122),Z6890,(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨Z593,(R Z4650 u106 106),(R Z7787 u44 44),Z593⟩,⟨Z1483,(R (R Z5775 u48 48) u112 112),Z1483,Z1483⟩,⟨(R (R Z2369 u38 38) u48 48),Z6435,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u127 Z3260 127),(R Z7037 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3577,(R Z7198 u82 82),(R u1 Z42 1)⟩,⟨(R u79 Z747 79),Z4980,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1786,Z6038,Z1786,Z1786⟩,⟨(R u84 Z2682 84),Z6608,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u65 Z239 65),Z3774,(R Z7389 u44 44),(R u65 Z239 65)⟩,⟨(R Z1070 u86 86),(R Z5421 u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u102 Z1960 102),Z6146,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u88 Z2900 88),(R Z6762 u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4176 u48 48) u112 112),(R (R Z7655 u44 44) u92 92),(R u65 Z450 65)⟩,⟨Z1299,Z5607,Z1299,Z1299⟩,⟨(R Z2214 u44 44),Z6271,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3162 127),(R Z6913 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4706,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1507,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6474 u44 44) u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,Z7071,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R (R Z7236 u82 82) u92 92),(R u1 Z104 1)⟩,⟨(R u79 Z785 79),Z5019,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1818,Z6064,Z1818,Z1818⟩,⟨(R u113 Z2731 113),Z6664,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3830,Z7435,(R u15 Z308 15)⟩,⟨Z1141,(R (R Z5504 u48 48) u112 112),Z1141,Z1141⟩,⟨(R u104 Z2004 104),(R Z6171 u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2956 113),(R Z6820 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z506 u90 90),(R (R (R Z4406 u48 48) u90 90) u112 112),Z7688,(R Z506 u90 90)⟩,⟨Z1383,Z5670,Z1383,Z1383⟩,⟨Z2277,Z6310,Z2277,Z2277⟩,⟨Z3212,Z6960,Z3212,Z3212⟩⟩,⟨⟨Z688,Z4766,Z688,Z688⟩,⟨Z1536,Z5938,Z1536,Z1536⟩,⟨(R u113 Z2530 113),Z6503,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3393,(R Z7108 u92 92),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3464,(R Z7140 u44 44),(R u1 Z8 1)⟩,⟨Z713,Z4866,Z713,Z713⟩,⟨Z1629,(R Z5984 u92 92),Z1629,Z1629⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6548,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩⟩,⟨⟨Z172,Z3670,(R Z7270 u82 82),Z172⟩,⟨Z935,(R (R Z5123 u48 48) u112 112),Z935,Z935⟩,⟨Z1860,Z6095,Z1860,Z1860⟩,⟨(R u63 Z2814 63),Z6704,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3881,(R Z7574 u92 92),(R (R Z378 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5545 u90 90),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2086,(R Z6212 u82 82),Z2086,Z2086⟩,⟨(R u127 Z3057 127),(R Z6858 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4534,Z7739,(R u79 Z555 79)⟩,⟨(R Z1420 u20 20),(R (R Z5743 u48 48) u112 112),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2339,Z6408,Z2339,Z2339⟩,⟨(R u127 Z3248 127),Z6999,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3538,(R Z7177 u82 82),(R u65 Z29 65)⟩,⟨(R u15 Z732 15),(R Z4952 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1712,Z6018,Z1712,Z1712⟩,⟨(R u113 Z2635 113),(R Z6583 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3724,(R Z7327 u44 44),(R u1 Z201 1)⟩,⟨(R u84 Z1006 84),Z5156,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u102 Z1901 102),Z6125,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6739,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z414 1),Z4046,(R Z7637 u92 92),(R u1 Z414 1)⟩,⟨Z1277,(R (R (R Z5583 u48 48) u90 90) u112 112),Z1277,Z1277⟩,⟨(R Z2133 u106 106),Z6244,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u122 Z3111 122),Z6898,(R u122 Z3111 122),(R u122 Z3111 122)⟩⟩,⟨⟨Z604,(R (R (R Z4659 u48 48) u106 106) u112 112),Z7792,Z604⟩,⟨Z1494,(R (R Z5785 u48 48) u112 112),Z1494,Z1494⟩,⟨(R (R Z2374 u38 38) u48 48),Z6442,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨(R u63 Z3266 63),(R Z7042 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R Z7216 u82 82),(R u65 Z62 65)⟩,⟨(R u79 Z751 79),Z4988,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1791,Z6044,Z1791,Z1791⟩,⟨(R u84 Z2688 84),Z6616,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u22 Z259 22),Z3800,Z7413,(R u22 Z259 22)⟩,⟨Z1075,(R (R Z5439 u48 48) u112 112),Z1075,Z1075⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z6151 u44 44),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6781 u92 92),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z465,(R Z4316 u90 90),(R Z7664 u92 92),Z465⟩,⟨(R Z1311 u58 58),Z5630,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2223,(R Z6276 u44 44),Z2223,Z2223⟩,⟨(R u127 Z3166 127),Z6921,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4716 u48 48) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u22 Z1511 22),(R (R Z5859 u48 48) u112 112),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2514 49),(R Z6479 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3321,Z7078,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,(R (R Z7243 u44 44) u82 82),(R u65 Z118 65)⟩,⟨(R u79 Z790 79),(R Z5040 u106 106),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1834,Z6070,Z1834,Z1834⟩,⟨(R u113 Z2739 113),(R Z6673 u44 44),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3858,Z7441,(R u15 Z318 15)⟩,⟨(R Z1153 u24 24),(R Z5510 u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2010 104),(R Z6182 u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u122 (R Z3012 u106 106) 122),(R Z6826 u92 92),(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4424,Z7694,(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1390 u92 92),(R (R Z5694 u48 48) u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6316,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3218,(R Z6972 u92 92),Z3218,Z3218⟩⟩,⟨⟨Z692,(R Z4815 u90 90),Z692,Z692⟩,⟨(R Z1549 u90 90),Z5958,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2534 113),(R Z6514 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3399,(R (R Z7113 u44 44) u92 92),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3489,Z7149,(R u1 Z15 1)⟩,⟨Z717,(R (R Z4894 u48 48) u112 112),Z717,Z717⟩,⟨(R u88 Z1647 88),Z5992,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2595 49),Z6555,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3688,(R Z7281 u82 82),(R u84 Z177 84)⟩,⟨(R Z941 u20 20),(R Z5131 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1864,(R Z6104 u82 82),Z1864,Z1864⟩,⟨(R u127 Z2834 127),(R Z6719 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z3959 u48 48) u112 112),Z7584,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1235,(R Z5550 u90 90),Z1235,Z1235⟩,⟨Z2095,(R Z6218 u82 82),Z2095,Z2095⟩,⟨Z3068,(R Z6876 u44 44),Z3068,Z3068⟩⟩,⟨⟨Z565,Z4550,(R Z7759 u44 44),Z565⟩,⟨Z1465,Z5750,Z1465,Z1465⟩,⟨Z2344,Z6415,Z2344,Z2344⟩,⟨(R u127 Z3252 127),(R Z7011 u44 44),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3543,(R Z7189 u82 82),(R u65 Z34 65)⟩,⟨(R u15 Z738 15),(R Z4966 u90 90),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1736,Z6023,Z1736,Z1736⟩,⟨Z2664,Z6588,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z221 65),Z3741,(R Z7348 u44 44),(R u65 Z221 65)⟩,⟨(R u22 Z1025 22),(R Z5175 u106 106),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1911,Z6130,Z1911,Z1911⟩,⟨Z2886,Z6746,Z2886,Z2886⟩⟩,⟨⟨(R u1 Z426 1),Z4118,(R Z7641 u92 92),(R u1 Z426 1)⟩,⟨(R Z1286 u90 90),Z5595,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2143,Z6252,Z2143,Z2143⟩,⟨(R u63 Z3127 63),(R Z6904 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z613,(R Z4670 u106 106),(R Z7833 u44 44),Z613⟩,⟨Z1499,(R (R Z5824 u48 48) u112 112),Z1499,Z1499⟩,⟨(R u102 Z2394 102),(R Z6454 u92 92),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3273 63),(R (R Z7048 u44 44) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3595,(R Z7224 u82 82),(R u65 Z68 65)⟩,⟨(R u79 Z755 79),Z5002,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1800,(R Z6054 u92 92),Z1800,Z1800⟩,⟨(R u84 Z2693 84),Z6623,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u102 Z282 102),Z3814,(R Z7423 u92 92),(R u102 Z282 102)⟩,⟨(R u22 Z1084 22),(R (R Z5460 u48 48) u112 112),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u102 Z1968 102),Z6156,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2932 49),(R Z6788 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z475,(R (R Z4356 u48 48) u112 112),(R Z7675 u92 92),Z475⟩,⟨Z1345,(R (R Z5647 u48 48) u112 112),Z1345,Z1345⟩,⟨Z2230,Z6283,Z2230,Z2230⟩,⟨(R Z3199 u58 58),Z6936,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4737 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u22 Z1515 22),(R (R Z5869 u48 48) u112 112),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2518 49),(R Z6486 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3327,Z7096,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3642,(R Z7248 u82 82),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5053 u48 48) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1848,Z6079,Z1848,Z1848⟩,⟨Z2750,(R Z6679 u44 44),Z2750,Z2750⟩⟩,⟨⟨(R u79 Z340 79),Z3863,Z7450,(R u79 Z340 79)⟩,⟨(R u88 Z1159 88),(R Z5518 u90 90),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z6190 u82 82),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u122 (R (R Z3016 u90 90) u106 106) 122),Z6833,(R u122 (R (R Z3016 u90 90) u106 106) 122),(R u122 (R (R Z3016 u90 90) u106 106) 122)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4454 u48 48) u112 112),Z7703,(R u15 Z517 15)⟩,⟨Z1397,(R (R Z5703 u48 48) u112 112),Z1397,Z1397⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z6330 u44 44),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨Z3227,(R (R Z6977 u44 44) u92 92),Z3227,Z3227⟩⟩,⟨⟨Z697,(R Z4823 u90 90),Z697,Z697⟩,⟨Z1553,(R Z5963 u82 82),Z1553,Z1553⟩,⟨(R u113 Z2538 113),Z6520,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3420,Z7118,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,Z7161,(R u65 Z21 65)⟩,⟨Z721,Z4901,Z721,Z721⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6000,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),Z6560,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3703,(R Z7287 u82 82),(R u84 Z184 84)⟩,⟨(R u84 Z951 84),(R (R Z5144 u48 48) u112 112),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1886,Z6111,Z1886,Z1886⟩,⟨(R u127 Z2847 127),(R Z6726 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4004,(R Z7600 u44 44),(R u88 Z393 88)⟩,⟨Z1248,(R (R Z5567 u90 90) u106 106),Z1248,Z1248⟩,⟨Z2105,(R Z6223 u82 82),Z2105,Z2105⟩,⟨(R (R Z3095 u44 44) u58 58),(R Z6884 u82 82),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z579,Z4578,Z7766,Z579⟩,⟨Z1479,(R Z5768 u106 106),Z1479,Z1479⟩,⟨Z2354,Z6428,Z2354,Z2354⟩,⟨(R u127 Z3256 127),(R Z7029 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3561,(R Z7193 u82 82),(R u1 Z38 1)⟩,⟨(R u79 Z743 79),(R (R (R Z4975 u48 48) u90 90) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,Z6032,Z1765,Z1765⟩,⟨(R Z2672 u20 20),Z6594,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u65 Z232 65),Z3756,(R Z7365 u44 44),(R u65 Z232 65)⟩,⟨Z1063,(R (R Z5188 u48 48) u112 112),Z1063,Z1063⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6135,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6754 u82 82),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z441 65),Z4144,(R Z7648 u92 92),(R u65 Z441 65)⟩,⟨Z1291,(R Z5601 u106 106),Z1291,Z1291⟩,⟨Z2189,Z6258,Z2189,Z2189⟩,⟨(R u127 Z3151 127),(R Z6908 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z617 u92 92),Z4684,(R Z7846 u44 44),(R Z617 u92 92)⟩,⟨Z1503,(R (R Z5834 u48 48) u112 112),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6460 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3295 127),(R Z7056 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,(R (R Z7229 u82 82) u92 92),(R u1 Z89 1)⟩,⟨(R u15 Z761 15),Z5010,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1813,Z6059,Z1813,Z1813⟩,⟨(R u49 Z2707 49),(R Z6656 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3826,(R Z7430 u92 92),(R Z294 u86 86)⟩,⟨(R u22 Z1094 22),(R (R Z5484 u48 48) u112 112),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z1989,Z6162,Z1989,Z1989⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6807,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z483,(R Z4378 u90 90),(R (R Z7680 u44 44) u92 92),Z483⟩,⟨Z1364,Z5653,Z1364,Z1364⟩,⟨Z2238,Z6288,Z2238,Z2238⟩,⟨(R Z3203 u58 58),Z6942,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z669,Z4748,Z669,Z669⟩,⟨Z1519,Z5890,Z1519,Z1519⟩,⟨(R u113 Z2526 113),Z6495,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3357,Z7103,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z146,Z3649,(R Z7253 u82 82),Z146⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5098 u48 48) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1852,(R Z6084 u44 44),Z1852,Z1852⟩,⟨(R u22 Z2771 22),(R Z6684 u44 44),(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u79 Z346 79),Z3873,Z7459,(R u79 Z346 79)⟩,⟨Z1167,(R (R Z5525 u90 90) u106 106),Z1167,Z1167⟩,⟨(R u104 Z2063 104),(R Z6196 u82 82),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u63 Z3025 63),Z6837,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z530 15),Z4468,(R Z7724 u44 44),(R u15 Z530 15)⟩,⟨Z1404,Z5715,Z1404,Z1404⟩,⟨Z2303,Z6338,Z2303,Z2303⟩,⟨(R u63 Z3235 63),Z6982,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z705,Z4836,Z705,Z705⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5968,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2544 49),Z6528,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3452,Z7124,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3460,Z7133,(R u1 Z5 1)⟩,⟨Z710,Z4857,Z710,Z710⟩,⟨Z1606,Z5979,Z1606,Z1606⟩,⟨(R u113 Z2568 113),Z6540,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3665,(R Z7263 u82 82),(R Z164 u20 20)⟩,⟨(R Z888 u20 20),(R Z5112 u90 90),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 Z1857 104),Z6091,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u102 Z2796 102),Z6696,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z374 u24 24),Z3878,(R Z7567 u92 92),(R Z374 u24 24)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5539 u90 90),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R (R u104 Z2081 104) u112 112),(R Z6204 u82 82),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u127 Z3050 127),(R Z6851 u44 44),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4510,Z7735,(R u79 Z545 79)⟩,⟨(R Z1415 u20 20),(R Z5736 u106 106),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2328,(R Z6403 u92 92),Z2328,Z2328⟩,⟨(R u63 Z3242 63),Z6992,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3517,Z7168,(R u65 Z26 65)⟩,⟨(R u15 Z728 15),Z4911,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6014,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),Z6572,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z194,Z3718,Z7298,Z194⟩,⟨Z969,Z5152,Z969,Z969⟩,⟨Z1897,(R Z6122 u92 92),Z1897,Z1897⟩,⟨Z2859,(R Z6736 u92 92),Z2859,Z2859⟩⟩,⟨⟨Z406,Z4030,(R Z7633 u92 92),Z406⟩,⟨Z1261,(R (R (R Z5577 u48 48) u90 90) u112 112),Z1261,Z1261⟩,⟨Z2128,(R Z6228 u82 82),Z2128,Z2128⟩,⟨Z3105,Z6891,Z3105,Z3105⟩⟩,⟨⟨Z595,(R Z4652 u106 106),(R Z7788 u44 44),Z595⟩,⟨Z1490,(R (R Z5779 u48 48) u112 112),Z1490,Z1490⟩,⟨(R (R Z2370 u38 38) u48 48),Z6436,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u127 Z3261 127),(R Z7038 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3578,(R Z7199 u82 82),(R u1 Z43 1)⟩,⟨(R u79 Z748 79),Z4981,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1787,Z6039,Z1787,Z1787⟩,⟨(R u84 Z2683 84),(R Z6611 u44 44),(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨Z244,Z3793,(R Z7390 u44 44),Z244⟩,⟨(R Z1071 u86 86),(R (R Z5424 u90 90) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6147,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6764,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u65 Z452 65),Z4178,(R Z7657 u92 92),(R u65 Z452 65)⟩,⟨Z1300,(R (R Z5613 u48 48) u112 112),Z1300,Z1300⟩,⟨Z2217,Z6272,Z2217,Z2217⟩,⟨(R u127 Z3163 127),(R Z6914 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4710 u48 48) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u22 Z1508 22),(R (R (R Z5849 u48 48) u106 106) u112 112),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2509 49),(R (R Z6475 u44 44) u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,Z7072,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R Z7238 u82 82),(R u65 Z115 65)⟩,⟨(R u79 Z786 79),(R (R Z5032 u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1821,Z6066,Z1821,Z1821⟩,⟨(R u113 Z2732 113),Z6666,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3831,Z7438,(R u15 Z309 15)⟩,⟨Z1142,(R (R Z5505 u48 48) u112 112),Z1142,Z1142⟩,⟨(R u104 Z2006 104),(R Z6172 u82 82),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2958 113),(R Z6823 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z507 u106 106),(R (R (R Z4407 u48 48) u90 90) u112 112),Z7691,(R Z507 u106 106)⟩,⟨Z1387,Z5671,Z1387,Z1387⟩,⟨Z2278,Z6311,Z2278,Z2278⟩,⟨(R u122 Z3214 122),(R Z6966 u44 44),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨Z689,Z4803,Z689,Z689⟩,⟨Z1542,Z5954,Z1542,Z1542⟩,⟨(R u113 Z2531 113),Z6504,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3394,(R Z7109 u92 92),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3465,Z7141,(R u1 Z9 1)⟩,⟨Z714,(R (R Z4879 u48 48) u112 112),Z714,Z714⟩,⟨(R Z1630 u24 24),Z5987,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2573 113),(R Z6550 u44 44),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3680,(R (R Z7278 u44 44) u82 82),(R u84 Z173 84)⟩,⟨(R Z938 u20 20),Z5124,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z1861 104),Z6096,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u63 Z2815 63),Z6713,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3882,(R Z7575 u92 92),(R (R Z379 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5546 u90 90),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2087,(R (R Z6214 u44 44) u82 82),Z2087,Z2087⟩,⟨(R u127 Z3061 127),(R Z6869 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4538 u48 48) u112 112),(R Z7743 u44 44),(R u79 Z556 79)⟩,⟨Z1447,(R (R Z5747 u48 48) u112 112),Z1447,Z1447⟩,⟨Z2340,Z6410,Z2340,Z2340⟩,⟨(R u127 Z3249 127),(R Z7004 u44 44),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3539,(R Z7178 u82 82),(R u65 Z30 65)⟩,⟨(R u15 Z734 15),Z4953,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1733 u38 38),Z6019,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2636 113),(R Z6584 u44 44),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3733,(R Z7332 u92 92),(R u1 Z207 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z5168 u48 48) u112 112),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u102 Z1905 102),Z6126,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6743 u44 44),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z415 1),Z4052,(R (R Z7638 u44 44) u92 92),(R u1 Z415 1)⟩,⟨(R Z1282 u90 90),Z5587,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2134 u106 106),(R Z6246 u92 92),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3114,Z6899,Z3114,Z3114⟩⟩,⟨⟨Z606,(R (R (R Z4660 u48 48) u106 106) u112 112),Z7794,Z606⟩,⟨Z1495,Z5786,Z1495,Z1495⟩,⟨(R u102 Z2382 102),Z6444,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3268 63),(R Z7043 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R Z7217 u82 82),(R u65 Z63 65)⟩,⟨(R u79 Z752 79),Z4989,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1796,Z6050,Z1796,Z1796⟩,⟨(R u84 Z2689 84),Z6619,(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R u22 Z261 22),Z3808,Z7414,(R u22 Z261 22)⟩,⟨(R u22 Z1081 22),Z5441,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6152 u44 44),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2912,Z6782,Z2912,Z2912⟩⟩,⟨⟨Z471,Z4320,(R Z7665 u92 92),Z471⟩,⟨Z1341,(R Z5633 u106 106),Z1341,Z1341⟩,⟨Z2224,Z6278,Z2224,Z2224⟩,⟨Z3175,Z6930,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4718 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1512,(R (R Z5863 u48 48) u112 112),Z1512,Z1512⟩,⟨(R u49 Z2515 49),(R Z6480 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,Z7079,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R Z7244 u82 82),(R u65 Z126 65)⟩,⟨(R u79 Z792 79),(R (R Z5047 u48 48) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1843 u40 40) u44 44),Z6071,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2743 113),(R Z6674 u44 44),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3860,Z7442,(R u15 Z320 15)⟩,⟨(R Z1154 u24 24),(R Z5511 u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2013 104),(R Z6184 u82 82),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u122 (R Z3013 u90 90) 122),(R Z6827 u92 92),(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4426,Z7695,(R (R Z511 u90 90) u106 106)⟩,⟨(R Z1392 u92 92),(R (R Z5698 u48 48) u112 112),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2291 u106 106) u112 112),Z6320,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u122 Z3220 122),(R Z6973 u92 92),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨Z694,(R Z4816 u90 90),Z694,Z694⟩,⟨(R Z1550 u86 86),Z5959,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2535 113),(R Z6515 u44 44),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3412,(R Z7114 u92 92),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3491,(R Z7158 u44 44),(R u1 Z18 1)⟩,⟨Z718,(R (R Z4898 u48 48) u112 112),Z718,Z718⟩,⟨(R u88 Z1652 88),Z5994,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2596 49),Z6556,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3697,(R (R Z7283 u44 44) u82 82),(R u84 Z179 84)⟩,⟨(R u84 Z948 84),(R (R Z5134 u48 48) u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1868,Z6106,Z1868,Z1868⟩,⟨(R u127 Z2837 127),Z6720,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z390,Z3978,Z7585,Z390⟩,⟨Z1236,(R (R Z5559 u90 90) u106 106),Z1236,Z1236⟩,⟨Z2096,(R Z6219 u82 82),Z2096,Z2096⟩,⟨Z3071,Z6878,Z3071,Z3071⟩⟩,⟨⟨Z567,(R Z4562 u106 106),(R Z7760 u44 44),Z567⟩,⟨Z1470,Z5752,Z1470,Z1470⟩,⟨Z2345,Z6416,Z2345,Z2345⟩,⟨(R u127 Z3253 127),Z7013,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z35,Z3553,(R (R Z7190 u82 82) u92 92),Z35⟩,⟨(R u15 Z739 15),(R Z4967 u90 90),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1737 u38 38),Z6024,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2669 u20 20),Z6590,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u65 Z225 65),Z3742,Z7350,(R u65 Z225 65)⟩,⟨Z1037,(R (R Z5179 u48 48) u112 112),Z1037,Z1037⟩,⟨Z1923,Z6131,Z1923,Z1923⟩,⟨(R u104 Z2888 104),(R Z6749 u82 82),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4134 u90 90),(R Z7643 u92 92),(R u65 Z434 65)⟩,⟨Z1287,Z5597,Z1287,Z1287⟩,⟨Z2145,Z6254,Z2145,Z2145⟩,⟨(R u63 Z3128 63),(R (R Z6905 u82 82) u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z614 u92 92),Z4676,(R Z7835 u44 44),(R Z614 u92 92)⟩,⟨Z1500,(R (R Z5828 u48 48) u112 112),Z1500,Z1500⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6455 u92 92),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3291 127),(R Z7049 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3596,(R Z7225 u82 82),(R u65 Z70 65)⟩,⟨(R u79 Z757 79),Z5004,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1808,(R Z6055 u92 92),Z1808,Z1808⟩,⟨Z2694,Z6624,Z2694,Z2694⟩⟩,⟨⟨Z284,Z3816,(R Z7424 u92 92),Z284⟩,⟨(R u22 Z1085 22),Z5465,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u102 Z1970 102),Z6158,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6790,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨Z478,(R Z4372 u90 90),(R Z7676 u92 92),Z478⟩,⟨Z1355,(R (R Z5648 u48 48) u112 112),Z1355,Z1355⟩,⟨Z2235,Z6284,Z2235,Z2235⟩,⟨(R Z3200 u58 58),Z6937,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 Z658 79),Z4738,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1516,(R (R Z5870 u48 48) u112 112),Z1516,Z1516⟩,⟨(R u49 Z2522 49),(R Z6487 u92 92),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3328,Z7097,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,(R Z7249 u82 82),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5054,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z1849 104),Z6080,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2753,(R Z6680 u44 44),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z341 79),Z3864,Z7451,(R u79 Z341 79)⟩,⟨(R u88 Z1161 88),(R Z5519 u90 90),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6192 u82 82),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u122 (R (R Z3017 u90 90) u106 106) 122),(R Z6834 u44 44),(R u122 (R (R Z3017 u90 90) u106 106) 122),(R u122 (R (R Z3017 u90 90) u106 106) 122)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4456 u48 48) u112 112),Z7710,(R u15 Z518 15)⟩,⟨Z1398,(R (R Z5704 u48 48) u112 112),Z1398,Z1398⟩,⟨Z2295,(R Z6331 u44 44),Z2295,Z2295⟩,⟨(R u63 Z3232 63),(R Z6978 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z702,Z4827,Z702,Z702⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5964 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2540 113),Z6524,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3434,Z7119,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,(R Z7163 u44 44),(R u65 Z22 65)⟩,⟨Z722,Z4903,Z722,Z722⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6007,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2621 113),Z6562,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z185,Z3704,(R Z7288 u82 82),Z185⟩,⟨(R u84 Z952 84),Z5146,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1892 u38 38),Z6112,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2849 127),Z6727,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4006,Z7609,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1256,(R (R (R (R Z5568 u48 48) u90 90) u106 106) u112 112),Z1256,Z1256⟩,⟨Z2107,(R Z6224 u82 82),Z2107,Z2107⟩,⟨(R Z3096 u44 44),Z6886,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z587 u44 44),Z4580,(R Z7771 u44 44),(R Z587 u44 44)⟩,⟨Z1480,(R Z5769 u106 106),Z1480,Z1480⟩,⟨Z2355,(R Z6431 u44 44),Z2355,Z2355⟩,⟨(R u127 Z3257 127),Z7031,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3566,(R Z7194 u82 82),(R u1 Z39 1)⟩,⟨(R u79 Z744 79),(R Z4976 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1770,(R Z6034 u82 82),Z1770,Z1770⟩,⟨(R Z2673 u20 20),Z6595,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u65 Z233 65),Z3763,Z7374,(R u65 Z233 65)⟩,⟨Z1064,(R (R Z5189 u48 48) u112 112),Z1064,Z1064⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6136,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u104 Z2897 104),(R Z6755 u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z446 65),Z4146,(R Z7649 u92 92),(R u65 Z446 65)⟩,⟨Z1293,(R (R Z5604 u48 48) u112 112),Z1293,Z1293⟩,⟨Z2203,Z6260,Z2203,Z2203⟩,⟨(R u127 Z3152 127),(R Z6909 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z618,(R (R Z4694 u48 48) u112 112),Z7849,Z618⟩,⟨Z1504,(R (R (R Z5839 u48 48) u106 106) u112 112),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6463 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3297 127),Z7057,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3616,(R (R (R Z7233 u44 44) u82 82) u92 92),(R u1 Z90 1)⟩,⟨(R u15 Z763 15),Z5011,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1814,Z6060,Z1814,Z1814⟩,⟨(R u49 Z2719 49),Z6658,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z300,Z3827,(R Z7431 u92 92),Z300⟩,⟨(R u22 Z1095 22),(R (R (R Z5490 u48 48) u106 106) u112 112),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z1990,Z6163,Z1990,Z1990⟩,⟨(R u113 Z2952 113),(R Z6813 u44 44),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z484,(R Z4384 u90 90),(R Z7682 u92 92),Z484⟩,⟨Z1366,(R Z5656 u106 106),Z1366,Z1366⟩,⟨Z2240,Z6298,Z2240,Z2240⟩,⟨(R u122 Z3208 122),Z6943,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨Z671,Z4749,Z671,Z671⟩,⟨(R u22 Z1520 22),Z5891,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2527 113),Z6496,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3359,Z7104,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z148,Z3651,(R Z7254 u82 82),Z148⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5102 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1853,Z6086,Z1853,Z1853⟩,⟨(R Z2774 u38 38),Z6690,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z349,Z3874,Z7465,Z349⟩,⟨Z1168,(R (R (R Z5528 u48 48) u90 90) u112 112),Z1168,Z1168⟩,⟨(R u104 Z2066 104),(R Z6198 u82 82),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z3035 63),Z6842,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4470,(R Z7725 u44 44),(R u15 Z531 15)⟩,⟨Z1406,Z5716,Z1406,Z1406⟩,⟨Z2304,Z6339,Z2304,Z2304⟩,⟨(R u63 Z3237 63),Z6986,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z706,Z4837,Z706,Z706⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5970,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2545 49),Z6534,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3454,Z7125,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3462,Z7134,(R u1 Z6 1)⟩,⟨Z711,Z4860,Z711,Z711⟩,⟨(R Z1627 u24 24),(R Z5982 u92 92),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u122 (R u113 Z2569 113) 122),Z6546,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩⟩,⟨⟨(R Z165 u20 20),Z3666,(R (R Z7267 u44 44) u82 82),(R Z165 u20 20)⟩,⟨Z917,Z5116,Z917,Z917⟩,⟨Z1858,Z6092,Z1858,Z1858⟩,⟨(R Z2801 u86 86),Z6702,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3879,(R Z7568 u92 92),(R (R Z376 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5540 u90 90),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2083,(R Z6210 u82 82),Z2083,Z2083⟩,⟨(R u127 Z3051 127),Z6852,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4514,(R Z7736 u44 44),(R u79 Z550 79)⟩,⟨(R Z1416 u20 20),(R (R Z5739 u48 48) u112 112),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2331,(R Z6404 u92 92),Z2331,Z2331⟩,⟨(R u63 Z3244 63),(R Z6996 u44 44),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3524,Z7170,(R u65 Z27 65)⟩,⟨(R u15 Z730 15),(R (R Z4917 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6015,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),Z6579,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3719,(R Z7302 u44 44),(R u1 Z199 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5153 u48 48) u112 112),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u102 Z1899 102),(R Z6123 u92 92),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2870,Z6737,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4034 u48 48) u112 112),(R Z7634 u92 92),(R u1 Z408 1)⟩,⟨Z1273,(R (R (R Z5581 u48 48) u90 90) u112 112),Z1273,Z1273⟩,⟨(R Z2130 u106 106),Z6236,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u122 Z3108 122),Z6895,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨Z600,(R (R (R Z4657 u48 48) u106 106) u112 112),(R Z7789 u44 44),Z600⟩,⟨Z1491,(R (R Z5783 u48 48) u112 112),Z1491,Z1491⟩,⟨(R (R Z2372 u38 38) u48 48),Z6439,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u127 Z3263 127),(R Z7040 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3582,(R Z7200 u82 82),(R u1 Z44 1)⟩,⟨(R u79 Z749 79),Z4983,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1788,Z6040,Z1788,Z1788⟩,⟨Z2684,(R Z6612 u44 44),Z2684,Z2684⟩⟩,⟨⟨Z247,Z3794,(R Z7411 u92 92),Z247⟩,⟨(R Z1072 u86 86),(R (R (R Z5427 u48 48) u90 90) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6148,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u88 Z2903 88),(R Z6774 u44 44),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z455,Z4184,(R Z7658 u92 92),Z455⟩,⟨Z1302,Z5615,Z1302,Z1302⟩,⟨Z2218,(R Z6274 u44 44),Z2218,Z2218⟩,⟨(R u127 Z3164 127),(R Z6915 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z643,(R (R Z4712 u48 48) u112 112),Z643,Z643⟩,⟨(R u22 Z1509 22),(R (R Z5853 u48 48) u112 112),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2511 49),(R (R Z6476 u44 44) u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3319,Z7076,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R Z7239 u82 82),(R u65 Z116 65)⟩,⟨(R u79 Z787 79),Z5034,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1822,Z6067,Z1822,Z1822⟩,⟨(R u113 Z2733 113),Z6667,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3832,(R Z7439 u44 44),(R u15 Z315 15)⟩,⟨(R Z1150 u24 24),Z5507,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 Z2007 104),(R Z6174 u82 82),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u122 Z2992 122),(R (R Z6824 u44 44) u92 92),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R (R Z4408 u48 48) u90 90) u112 112),(R Z7692 u44 44),(R (R Z508 u90 90) u106 106)⟩,⟨(R Z1388 u92 92),(R (R Z5683 u48 48) u112 112),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2288,Z6312,Z2288,Z2288⟩,⟨(R u122 Z3215 122),Z6968,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨Z690,(R (R Z4809 u48 48) u112 112),Z690,Z690⟩,⟨(R (R Z1547 u86 86) u90 90),Z5955,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2532 113),Z6510,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3395,(R Z7110 u92 92),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3467,Z7142,(R u1 Z10 1)⟩,⟨Z715,(R (R (R Z4885 u48 48) u106 106) u112 112),Z715,Z715⟩,⟨(R Z1631 u24 24),Z5990,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u122 (R u113 Z2575 113) 122),(R Z6551 u44 44),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩⟩,⟨⟨(R u84 Z175 84),Z3683,(R Z7279 u82 82),(R u84 Z175 84)⟩,⟨(R Z939 u20 20),Z5125,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u104 Z1862 104),(R Z6102 u82 82),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u63 Z2820 63),(R Z6714 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u88 Z382 88),Z3885,(R Z7576 u92 92),(R u88 Z382 88)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R (R Z5547 u48 48) u90 90) u112 112),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2089,(R (R Z6215 u44 44) u82 82),Z2089,Z2089⟩,⟨(R u127 Z3062 127),(R Z6874 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4540 u48 48) u112 112),(R Z7754 u44 44),(R u79 Z557 79)⟩,⟨Z1452,(R (R Z5748 u48 48) u112 112),Z1452,Z1452⟩,⟨Z2342,Z6411,Z2342,Z2342⟩,⟨(R u127 Z3250 127),Z7006,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3540,(R (R Z7183 u44 44) u82 82),(R u65 Z31 65)⟩,⟨(R u15 Z735 15),(R (R Z4962 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1734 u38 38),Z6020,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2645,Z6586,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z212 1),Z3735,(R (R Z7338 u44 44) u92 92),(R u1 Z212 1)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R Z5173 u106 106),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R u102 Z1906 102),Z6127,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6744,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4106 u48 48) u112 112),(R Z7639 u92 92),(R u1 Z421 1)⟩,⟨(R Z1283 u90 90),Z5588,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2135,(R Z6248 u92 92),Z2135,Z2135⟩,⟨(R Z3122 u92 92),(R Z6901 u82 82),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z609,(R Z4662 u106 106),(R Z7810 u44 44),Z609⟩,⟨Z1496,(R Z5817 u106 106),Z1496,Z1496⟩,⟨(R u102 Z2383 102),(R Z6450 u92 92),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3269 63),(R Z7044 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3593,(R (R Z7222 u44 44) u82 82),(R u65 Z65 65)⟩,⟨(R u79 Z753 79),Z4990,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1797,Z6051,Z1797,Z1797⟩,⟨Z2690,Z6620,Z2690,Z2690⟩⟩,⟨⟨(R Z269 u38 38),Z3810,(R Z7418 u44 44),(R Z269 u38 38)⟩,⟨(R u22 Z1082 22),(R (R Z5450 u48 48) u112 112),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6154,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u49 Z2927 49),Z6783,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z472,Z4340,(R (R Z7673 u44 44) u92 92),Z472⟩,⟨Z1343,(R (R (R Z5634 u48 48) u106 106) u112 112),Z1343,Z1343⟩,⟨Z2225,Z6280,Z2225,Z2225⟩,⟨Z3177,(R Z6934 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4720 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1513,(R (R Z5864 u48 48) u112 112),Z1513,Z1513⟩,⟨(R u49 Z2516 49),(R Z6483 u92 92),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3325,Z7080,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R Z7245 u82 82),(R u65 Z127 65)⟩,⟨(R Z810 u112 112),(R (R Z5051 u48 48) u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u104 Z1845 104),Z6072,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2744 113),(R Z6675 u44 44),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3861,Z7444,(R u79 Z328 79)⟩,⟨(R u88 Z1156 88),(R (R Z5514 u90 90) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2015,(R (R Z6186 u82 82) u92 92),Z2015,Z2015⟩,⟨(R u122 (R (R Z3014 u90 90) u106 106) 122),Z6829,(R u122 (R (R Z3014 u90 90) u106 106) 122),(R u122 (R (R Z3014 u90 90) u106 106) 122)⟩⟩,⟨⟨Z512,Z4432,(R Z7700 u44 44),Z512⟩,⟨Z1393,Z5700,Z1393,Z1393⟩,⟨(R Z2292 u106 106),Z6326,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u122 Z3221 122),(R Z6974 u92 92),(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨Z695,(R (R Z4819 u90 90) u106 106),Z695,Z695⟩,⟨(R (R Z1551 u86 86) u90 90),Z5960,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2536 113),Z6518,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3417,(R Z7115 u92 92),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3493,Z7159,(R u65 Z19 65)⟩,⟨Z719,(R (R Z4899 u48 48) u112 112),Z719,Z719⟩,⟨(R Z1655 u92 92),Z5995,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2597 49),Z6558,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3699,(R (R Z7284 u44 44) u82 82),(R u84 Z181 84)⟩,⟨(R u84 Z949 84),Z5138,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1871,Z6108,Z1871,Z1871⟩,⟨(R u127 Z2840 127),Z6721,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u88 Z391 88),Z3992,Z7586,(R u88 Z391 88)⟩,⟨Z1239,(R (R (R Z5562 u48 48) u90 90) u112 112),Z1239,Z1239⟩,⟨Z2102,(R Z6220 u82 82),Z2102,Z2102⟩,⟨(R (R Z3092 u44 44) u58 58),Z6879,(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨Z568,(R (R Z4574 u48 48) u112 112),(R Z7761 u44 44),Z568⟩,⟨Z1471,(R Z5761 u106 106),Z1471,Z1471⟩,⟨Z2347,Z6418,Z2347,Z2347⟩,⟨(R u127 Z3254 127),Z7024,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3555,(R Z7191 u82 82),(R u1 Z36 1)⟩,⟨(R u15 Z741 15),(R Z4968 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1750 102),Z6030,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2670 u20 20),Z6591,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u65 Z226 65),Z3745,Z7351,(R u65 Z226 65)⟩,⟨Z1038,(R (R Z5183 u48 48) u112 112),Z1038,Z1038⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6132,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u88 Z2889 88),(R (R Z6752 u82 82) u92 92),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z437 65),Z4140,(R Z7646 u92 92),(R u65 Z437 65)⟩,⟨Z1289,Z5598,Z1289,Z1289⟩,⟨Z2154,Z6255,Z2154,Z2154⟩,⟨(R u63 Z3137 63),(R Z6906 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4678 u48 48) u112 112),Z7837,(R Z615 u92 92)⟩,⟨Z1501,(R (R Z5832 u48 48) u112 112),Z1501,Z1501⟩,⟨Z2401,(R Z6456 u92 92),Z2401,Z2401⟩,⟨(R u127 Z3292 127),(R Z7050 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3613,(R (R Z7227 u82 82) u92 92),(R Z87 u82 82)⟩,⟨(R u15 Z759 15),(R (R Z5008 u48 48) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1809,(R Z6056 u92 92),Z1809,Z1809⟩,⟨Z2700,(R Z6653 u44 44),Z2700,Z2700⟩⟩,⟨⟨(R u102 Z288 102),Z3817,(R Z7425 u92 92),(R u102 Z288 102)⟩,⟨(R u22 Z1086 22),(R (R Z5469 u48 48) u112 112),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u102 Z1975 102),Z6159,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6791,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨Z480,(R Z4374 u90 90),(R (R Z7678 u44 44) u92 92),Z480⟩,⟨Z1356,(R (R Z5649 u48 48) u112 112),Z1356,Z1356⟩,⟨Z2236,Z6286,Z2236,Z2236⟩,⟨Z3201,Z6940,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z659 79),Z4740,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u22 Z1517 22),(R (R Z5871 u48 48) u112 112),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2524 49),(R Z6488 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3352,Z7098,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z139,Z3645,(R Z7251 u82 82),Z139⟩,⟨(R u49 (R u1 Z830 1) 49),Z5056,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1850 104),(R Z6082 u44 44),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u22 Z2757 22),(R Z6682 u44 44),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u79 Z343 79),Z3866,(R Z7456 u44 44),(R u79 Z343 79)⟩,⟨(R u88 Z1162 88),(R Z5521 u90 90),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6194 u82 82),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z3018,Z6835,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z519 15),Z4460,Z7719,(R u15 Z519 15)⟩,⟨Z1400,Z5709,Z1400,Z1400⟩,⟨Z2300,Z6334,Z2300,Z2300⟩,⟨(R u63 Z3233 63),(R Z6979 u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z703,(R (R Z4834 u48 48) u112 112),Z703,Z703⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5966,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2541,Z6526,Z2541,Z2541⟩,⟨Z3437,Z7120,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R Z7164 u44 44),(R u65 Z23 65)⟩,⟨Z723,(R Z4907 u90 90),Z723,Z723⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6008,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2622 113),Z6563,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3706,(R Z7290 u82 82),(R u84 Z186 84)⟩,⟨(R u84 Z953 84),Z5147,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R Z1893 u38 38),Z6118,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2850 127),Z6728,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u104 Z397 104),Z4010,(R Z7624 u44 44),(R u104 Z397 104)⟩,⟨Z1257,(R (R Z5569 u90 90) u106 106),Z1257,Z1257⟩,⟨Z2108,(R Z6225 u82 82),Z2108,Z2108⟩,⟨(R (R Z3097 u44 44) u58 58),Z6888,(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4634 u48 48) u112 112),(R Z7782 u44 44),(R Z588 u44 44)⟩,⟨Z1481,(R (R (R Z5770 u48 48) u106 106) u112 112),Z1481,Z1481⟩,⟨Z2358,(R Z6432 u44 44),Z2358,Z2358⟩,⟨(R u127 Z3258 127),Z7032,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R Z7196 u82 82),(R u1 Z40 1)⟩,⟨(R u79 Z745 79),(R Z4977 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1782,(R Z6035 u82 82),Z1782,Z1782⟩,⟨Z2678,Z6596,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z237 65),Z3765,(R Z7383 u44 44),(R u65 Z237 65)⟩,⟨Z1065,(R Z5418 u90 90),Z1065,Z1065⟩,⟨(R u102 Z1956 102),Z6138,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u88 Z2898 88),(R (R Z6759 u44 44) u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4162 u106 106),(R Z7650 u92 92),(R u65 Z447 65)⟩,⟨Z1294,Z5605,Z1294,Z1294⟩,⟨Z2204,Z6264,Z2204,Z2204⟩,⟨(R u127 Z3153 127),(R Z6911 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4696 u48 48) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u22 Z1505 22),(R (R (R Z5843 u48 48) u106 106) u112 112),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6471 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3299 127),Z7069,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3617,(R (R Z7234 u82 82) u92 92),(R u1 Z91 1)⟩,⟨(R u15 Z764 15),(R Z5014 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1815,Z6062,Z1815,Z1815⟩,⟨Z2724,Z6660,Z2724,Z2724⟩⟩,⟨⟨(R u15 Z302 15),Z3828,(R Z7432 u92 92),(R u15 Z302 15)⟩,⟨(R u22 Z1096 22),(R (R Z5495 u48 48) u112 112),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2001 u40 40),Z6164,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2953 113),(R Z6818 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z486,(R Z4401 u90 90),(R Z7683 u92 92),Z486⟩,⟨Z1381,(R (R Z5659 u48 48) u112 112),Z1381,Z1381⟩,⟨Z2241,(R Z6304 u92 92),Z2241,Z2241⟩,⟨(R u122 Z3209 122),Z6944,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨Z678,Z4755,Z678,Z678⟩,⟨Z1529,Z5915,Z1529,Z1529⟩,⟨(R u113 Z2528 113),Z6499,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3378,Z7105,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z152,Z3658,(R Z7255 u82 82),Z152⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5104 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1854,Z6087,Z1854,Z1854⟩,⟨Z2781,Z6691,Z2781,Z2781⟩⟩,⟨⟨Z353,Z3875,(R Z7481 u44 44),Z353⟩,⟨Z1171,(R Z5532 u90 90),Z1171,Z1171⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z6199 u82 82),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u63 Z3037 63),(R Z6843 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4486 u106 106),Z7727,(R u79 Z539 79)⟩,⟨Z1407,(R (R Z5728 u48 48) u112 112),Z1407,Z1407⟩,⟨Z2318,Z6340,Z2318,Z2318⟩,⟨(R u63 Z3238 63),(R Z6987 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z707,(R (R Z4845 u48 48) u112 112),Z707,Z707⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5971,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2547 49),Z6535,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3455,Z7126,Z3455,Z3455⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35927 ok35927)
