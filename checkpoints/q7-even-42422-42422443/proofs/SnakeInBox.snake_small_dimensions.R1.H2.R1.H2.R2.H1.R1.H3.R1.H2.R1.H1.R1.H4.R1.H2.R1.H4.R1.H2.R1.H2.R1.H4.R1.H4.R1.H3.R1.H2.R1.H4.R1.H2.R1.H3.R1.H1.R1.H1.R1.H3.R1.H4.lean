import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s17867 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918820096091717656) (lf 57349) (lf 57349)) (node (lf 129205167022219) (lf 111059801817096) (lf 129205167022219) (lf 129205167022219)) (lf 999919527894007962) (lf 3473695)) (node (node (lf 5033271307) (lf 112162669559884) (lf 5033271307) (lf 5033271307)) (node (lf 9076653869361651925158) (lf 107758314094628) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15503777959) (lf 3318163)) (node (node (lf 86321931657363) (lf 9150503894947532996662) (lf 86321931657363) (lf 86321931657363)) (node (lf 8486466157489772093634) (lf 13154091076) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16577880275) (lf 12483584156)) (node (node (lf 87971467526284) (lf 9396019212) (lf 87971467526284) (lf 87971467526284)) (lf 16174932173) (lf 16846119099) (lf 981894683016511560))) (node (node (node (lf 1204363) (lf 138550545940504) (lf 1204363) (lf 1204363)) (node (lf 1351139264657915916) (lf 6272640659568023879692) (lf 1351139264657915916) (lf 1351139264657915916)) (lf 1843297) (lf 3162419)) (node (node (lf 86321394720901) (lf 963883580424634446) (lf 86321394720901) (lf 86321394720901)) (node (lf 16711622837) (lf 7248511012) (lf 16711622837) (lf 16711622837)) (lf 16175145161) (lf 3482023)) (node (node (lf 6641530511650192507012) (lf 7896125307828606435400) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15638012041) (lf 884828) (lf 15638012041) (lf 15638012041)) (lf 16712114405) (lf 878301994572759086)) (node (node (lf 8191210140627507527822) (lf 14966161444) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 16174882961) (lf 2105591) (lf 1080981571400237142))) (node (node (node (lf 4630814725) (lf 1135017067461279768) (lf 4630814725) (lf 4630814725)) (node (lf 11289920813158002606098) (lf 9395994636) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1990887) (lf 3293509)) (node (node (lf 13892706443) (lf 8265069182209072152622) (lf 13892706443) (lf 13892706443)) (node (lf 565315) (lf 8560181056392919564330) (lf 565315) (lf 565315)) (lf 7584211047) (lf 3506559)) (node (node (lf 13745439023113) (lf 8043744298613848326220) (lf 13745439023113) (lf 13745439023113)) (lf 8634004080183119200394) (lf 16577880247) (lf 117660831875158)) (node (node (lf 352291) (lf 115455097012306) (lf 352291) (lf 352291)) (lf 16309215443) (lf 17249050849) (lf 918820095554846736))) (node (node (node (lf 1122313) (lf 1135043455740739608) (lf 1122313) (lf 1122313)) (node (lf 134702591025301) (lf 882796790993436708) (lf 134702591025301) (lf 134702591025301)) (lf 6778560549) (lf 3440975)) (node (node (lf 1204243) (lf 138552156782668) (lf 1204243) (lf 1204243)) (node (lf 15369609413) (lf 1044932977333436466) (lf 15369609413) (lf 15369609413)) (lf 70926084186217) (lf 138551552507920)) (node (node (lf 828750302635262088) (lf 8265123247394833252438) (lf 828750302635262088) (lf 828750302635262088)) (lf 12249124504285601103884) (lf 136905641238713) (lf 138551552819254)) (node (node (lf 8486322024707295297670) (lf 882780298319003656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 103367511432038389123694614) (lf 3293449) (lf 138550948528144)))) (node (node (node (node (lf 548869) (lf 810743600639229976) (lf 548869) (lf 548869)) (node (lf 1053944578863022218) (lf 1044909887589253128) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 53332555817037) (lf 3260709)) (node (node (lf 10403029131) (lf 963880281889751112) (lf 10403029131) (lf 10403029131)) (node (lf 1515577) (lf 13288128548) (lf 1515577) (lf 1515577)) (lf 66528037642341) (lf 3473761)) (node (node (lf 10537312403) (lf 9150666024534118629430) (lf 10537312403) (lf 10537312403)) (node (lf 8486466157489704943750) (lf 107759388033092) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16309182643) (lf 112161126056012)) (node (node (lf 188431) (lf 909808494965243924) (lf 188431) (lf 188431)) (lf 13893181585) (lf 140754468946164) (lf 138551887462467))) (node (node (node (lf 1597587) (lf 8264961083723387158552) (lf 1597587) (lf 1597587)) (node (lf 1360147563759845390) (lf 7231952416195958210572) (lf 1360147563759845390) (lf 1360147563759845390)) (lf 1585337444088922144) (lf 3350935)) (node (node (lf 7526974222789667537028) (lf 138553498763360) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 138001260109995) (lf 765703203366191142) (lf 138001260109995) (lf 138001260109995)) (lf 7181262891) (lf 3309941)) (node (node (lf 5838921751) (lf 9150503904843137646664) (lf 5838921751) (lf 5838921751)) (lf 99740291233317385855918146) (lf 16980549813) (lf 918841538044854318)) (node (node (lf 270353) (lf 93464864456746) (lf 270353) (lf 270353)) (lf 1080977173958426768) (lf 2056431) (lf 1117024662070427760))) (node (node (node (lf 10000375941) (lf 9150503878454858579992) (lf 10000375941) (lf 10000375941)) (node (lf 133602945179827) (lf 1044912086612508684) (lf 133602945179827) (lf 133602945179827)) (lf 1925315) (lf 3227975)) (node (node (lf 1187857) (lf 918834391621926966) (lf 1187857) (lf 1187857)) (node (lf 1614019) (lf 11409260586) (lf 1614019) (lf 1614019)) (lf 16175194347) (lf 107212853870608)) (node (node (lf 10330428900450345598984) (lf 1135024767532449868) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 51132458688581) (lf 2039929) (lf 136351522422819)) (node (node (lf 1466531) (lf 1564780) (lf 1466531) (lf 1466531)) (lf 16443400389) (lf 1157563659344281824) (lf 7527055287578597376016))) (node (node (node (lf 40133852274697) (lf 12483723420) (lf 40133852274697) (lf 40133852274697)) (node (lf 134152566751380) (lf 909820588183601188) (lf 134152566751380) (lf 134152566751380)) (lf 134155989721284) (lf 3162451)) (node (node (lf 5570207763) (lf 138552827871318) (lf 5570207763) (lf 5570207763)) (node (lf 98531217821735768226848834) (lf 108863999754296) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 1657395039200723048) (lf 900827138058944536)) (node (node (lf 10537361547) (lf 1135043461646319728) (lf 10537361547) (lf 10537361547)) (lf 112713499443340) (lf 1121531563521933496) (lf 113262181245006)) (node (node (lf 12416508041) (lf 74774038741000) (lf 12416508041) (lf 12416508041)) (lf 999917328870719638) (lf 3457297) (lf 7600977371862391160848)))) (node (node (node (node (lf 1138821) (lf 1135002773809905688) (lf 1138821) (lf 1138821)) (node (lf 7315218469) (lf 882782497342259212) (lf 7315218469) (lf 7315218469)) (lf 794719) (lf 3211559)) (node (node (lf 11476885643) (lf 1117002669220626504) (lf 11476885643) (lf 11476885643)) (node (lf 8120639513) (lf 111057922768932) (lf 8120639513) (lf 8120639513)) (lf 136904835915977) (lf 3162467)) (node (node (lf 10537345173) (lf 138551888396360) (lf 10537345173) (lf 10537345173)) (node (lf 57729259986953) (lf 13288308806) (lf 57729259986953) (lf 57729259986953)) (lf 139104933028083) (lf 117660831678550)) (node (node (lf 1319067) (lf 107764957872164) (lf 1319067) (lf 1319067)) (lf 15101173961) (lf 1056887) (lf 1008918479804039244))) (node (node (node (lf 1409359877) (lf 1080966175351767064) (lf 1409359877) (lf 1409359877)) (node (lf 131403384971431) (lf 882782498953134092) (lf 131403384971431) (lf 131403384971431)) (lf 942183) (lf 3473729)) (node (node (lf 1171471) (lf 138550546120750) (lf 1171471) (lf 1171471)) (node (lf 1126004372998078618) (lf 115459861659686) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16846250155) (lf 3449251)) (node (node (lf 14429659287) (lf 1135024767264014408) (lf 14429659287) (lf 14429659287)) (lf 99740291233317385788735498) (lf 8121147479) (lf 138550143377454)) (node (node (lf 10805813393) (lf 107758515617860) (lf 10805813393) (lf 10805813393)) (lf 1728595) (lf 8658034801) (lf 6715299469142098378768))) (node (node (node (lf 4765048839) (lf 9150548914451132366872) (lf 4765048839) (lf 4765048839)) (node (lf 6863008549520194945170) (lf 1044916484390027284) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 7315726437) (lf 3162443)) (node (node (lf 1224996691971784716) (lf 123157786034272) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1613893) (lf 1044928579286925354) (lf 1613893) (lf 1613893)) (lf 16040943823) (lf 102265521307664)) (node (node (lf 88520954912905) (lf 1135030265090670668) (lf 88520954912905) (lf 88520954912905)) (lf 51132458688525) (lf 13872528070710259515448) (lf 16913031348)) (node (node (lf 10847144907794593103878) (lf 7248535644) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 16376283332) (lf 3219847) (lf 900818891184865296))) (node (node (node (lf 110511187370119) (lf 123157383184480) (lf 110511187370119) (lf 110511187370119)) (node (lf 65424633258023) (lf 93465736462372) (lf 65424633258023) (lf 65424633258023)) (lf 6912794663) (lf 3342675)) (node (node (lf 10403094675) (lf 138553498959968) (lf 10403094675) (lf 10403094675)) (node (lf 98531217821735768159698950) (lf 127555697705016) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2105585) (lf 963853888912646168)) (node (node (lf 14698373275) (lf 891787499385962504) (lf 14698373275) (lf 14698373275)) (lf 12322920488879339913230) (lf 16980599027) (lf 119859251011674)) (node (node (lf 1908873) (lf 8560054936911655288840) (lf 1908873) (lf 1908873)) (lf 51133398278219) (lf 3277077) (lf 1135019265947697168)))) (node (node (node (node (lf 1138823) (lf 927840489486008344) (lf 1138823) (lf 1138823)) (node (lf 303117) (lf 76971988254732) (lf 303117) (lf 303117)) (lf 1843423) (lf 3326251)) (node (node (lf 5167521805) (lf 1008918477186793548) (lf 5167521805) (lf 5167521805)) (node (lf 12416639129) (lf 15570108452) (lf 12416639129) (lf 12416639129)) (lf 16712016101) (lf 3211625)) (node (node (lf 99516339626117) (lf 138552291049550) (lf 99516339626117) (lf 99516339626117)) (node (lf 13490512009) (lf 13556744266) (lf 13490512009) (lf 13490512009)) (lf 16443662517) (lf 136352529350776)) (node (node (lf 1269903) (lf 1564708) (lf 1269903) (lf 1269903)) (lf 15101173905) (lf 974959) (lf 1080977173353726030))) (node (node (node (lf 2483134469) (lf 7600959361861928157208) (lf 2483134469) (lf 2483134469)) (node (lf 16174669969) (lf 111060070252556) (lf 16174669969) (lf 16174669969)) (lf 1990885) (lf 3178821)) (node (node (lf 5301739535) (lf 8265042160611307880494) (lf 5301739535) (lf 5301739535)) (node (lf 1564855) (lf 7305793452179133595690) (lf 1564855) (lf 1564855)) (lf 7584194661) (lf 3219847)) (node (node (lf 14429642887) (lf 1135043458961965128) (lf 14429642887) (lf 14429642887)) (lf 120410282221707) (lf 16712130791) (lf 13087752372)) (node (node (lf 15100813457) (lf 13556768842) (lf 15100813457) (lf 15100813457)) (lf 12470404365078690807826) (lf 1056881) (lf 1134990678644949008))) (node (node (node (lf 13355835527) (lf 1135026963066077208) (lf 13355835527) (lf 13355835527)) (node (lf 8929061901273685835922) (lf 127553281785876) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 7852630117) (lf 3293515)) (node (node (lf 9731940489) (lf 1117002670831239240) (lf 9731940489) (lf 9731940489)) (node (lf 11953940559313576148996) (lf 115460666966066) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16040714415) (lf 963877532305375248)) (node (node (lf 720660063086346376) (lf 8265123242996786741326) (lf 720660063086346376) (lf 720660063086346376)) (lf 59928551661581) (lf 136905775554793) (lf 963877534855512118)) (node (node (lf 12282290311) (lf 666607514057605128) (lf 12282290311) (lf 12282290311)) (lf 16376168596) (lf 3318163) (lf 9150404794865009737744))) (node (node (node (lf 10268844169) (lf 900819991501799478) (lf 10268844169) (lf 10268844169)) (node (lf 101717107957911) (lf 12348489764) (lf 101717107957911) (lf 101717107957911)) (lf 16040911047) (lf 3391835)) (node (node (lf 12013756563) (lf 1116994974384062518) (lf 12013756563) (lf 12013756563)) (node (lf 118210990497927) (lf 111063828348996) (lf 118210990497927) (lf 118210990497927)) (lf 16577896691) (lf 138551552573464)) (node (node (lf 720662262378037388) (lf 1044909887320743944) (lf 720662262378037388) (lf 720662262378037388)) (lf 13893165199) (lf 16846315739) (lf 136351925428344)) (node (node (lf 10994736874783047434250) (lf 107761266884616) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 67626072629275) (lf 3490073) (lf 1135030261064138768))))) (node (node (node (node (node (lf 90117) (lf 1008892088639291416) (lf 90117) (lf 90117)) (node (lf 837765199679471754) (lf 9127559176) (lf 837765199679471754) (lf 837765199679471754)) (lf 1126021967331868826) (lf 3490079)) (node (node (lf 2885902347) (lf 16912957596) (lf 2885902347) (lf 2885902347)) (node (lf 9076653869361651925142) (lf 1044942872669356068) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 9076870068535266164902) (lf 3375457)) (node (node (lf 99516071190675) (lf 8265123229802647207990) (lf 99516071190675) (lf 99516071190675)) (node (lf 7896134315035445444742) (lf 127556503011396) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16577880243) (lf 13087752348)) (node (node (lf 270351) (lf 76972190040076) (lf 270351) (lf 270351)) (lf 13893214353) (lf 9298289549712696230074) (lf 1008916280780783688))) (node (node (node (lf 1335435) (lf 837769596450029592) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 93467883945996) (lf 1433647) (lf 1433647)) (lf 1585337444088922204) (lf 3195187)) (node (node (lf 112710479126669) (lf 981902376980660310) (lf 112710479126669) (lf 112710479126669)) (node (lf 136901614280857) (lf 127550597431332) (lf 136901614280857) (lf 136901614280857)) (lf 16712016073) (lf 3506545)) (node (node (lf 1237015) (lf 8043699260418551283784) (lf 1237015) (lf 1237015)) (node (lf 1044945627757707400) (lf 15570141288) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 136905641205941) (lf 102266259660846)) (node (node (lf 2214797329) (lf 11140849702) (lf 2214797329) (lf 2214797329)) (lf 16175079569) (lf 2105583) (lf 1080987068958376032))) (node (node (node (lf 9463472261) (lf 7896125281440327368728) (lf 9463472261) (lf 9463472261)) (node (lf 1378164161560985618) (lf 127552744914956) (lf 1378164161560985618) (lf 1378164161560985618)) (lf 1892547) (lf 3342661)) (node (node (lf 11745222791) (lf 1135030263077404718) (lf 11745222791) (lf 11745222791)) (node (lf 581699) (lf 111062083518506) (lf 581699) (lf 581699)) (lf 7584211023) (lf 3539327)) (node (node (lf 31338296188949) (lf 8265105227498765598796) (lf 31338296188949) (lf 31338296188949)) (lf 8634058123378647646346) (lf 16577781975) (lf 119859855130714)) (node (node (lf 417827) (lf 1044950569250971730) (lf 417827) (lf 417827)) (lf 14430134419) (lf 17249018097) (lf 927827294809604112))) (node (node (node (lf 13745036271623) (lf 900815593455288366) (lf 13745036271623) (lf 13745036271623)) (node (lf 101167217918100) (lf 11140382756) (lf 101167217918100) (lf 101167217918100)) (lf 16443580645) (lf 3457359)) (node (node (lf 1543675923) (lf 1117005969366122574) (lf 1543675923) (lf 1543675923)) (node (lf 8412634141899923931268) (lf 107764488110136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13577380161132323242088) (lf 107214464548888)) (node (node (lf 1269787) (lf 8855446081551400173658) (lf 1269787) (lf 1269787)) (lf 13758980293) (lf 1153058410315284712) (lf 109963646361672)) (node (node (lf 1515687) (lf 891787497707962376) (lf 1515687) (lf 1515687)) (lf 135804116164807) (lf 3326217) (lf 7527172381168909221904)))) (node (node (node (node (lf 155659) (lf 6715398552731947221016) (lf 155659) (lf 155659)) (node (lf 8633913991695749628042) (lf 666609713080860684) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1567305453124927564) (lf 3309861)) (node (node (lf 11476770955) (lf 981894680399265864) (lf 11476770955) (lf 11476770955)) (node (lf 3825655833) (lf 1044943972181000228) (lf 3825655833) (lf 3825655833)) (lf 66528037642313) (lf 3490145)) (node (node (lf 12147925139) (lf 1135043457754005558) (lf 12147925139) (lf 12147925139)) (node (lf 1646665) (lf 1044942872938086468) (lf 1646665) (lf 1646665)) (lf 2007157) (lf 112160655638595)) (node (node (lf 778263) (lf 9932890132) (lf 778263) (lf 778263)) (lf 16175079631) (lf 17181942010) (lf 138551888470088))) (node (node (node (lf 7158066364012550996100) (lf 1135007171856482328) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452199) (lf 101164465455116) (lf 11745452199) (lf 11745452199)) (lf 140752589668512) (lf 3375425)) (node (node (lf 918813498284261508) (lf 138555109376120) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 138001260109979) (lf 107763280150566) (lf 138001260109979) (lf 138001260109979)) (lf 16040943819) (lf 3342709)) (node (node (lf 10268893331) (lf 1135019269705793608) (lf 10268893331) (lf 10268893331)) (lf 99739700883462732043010058) (lf 16443547829) (lf 927848737299611694)) (node (node (lf 6509830161) (lf 11946156082) (lf 6509830161) (lf 6509830161)) (lf 1080987069697327248) (lf 2023663) (lf 138554572562544))) (node (node (node (lf 13221601413) (lf 1135019266484568088) (lf 13221601413) (lf 13221601413)) (node (lf 133603213615283) (lf 765693303332306964) (lf 133603213615283) (lf 133603213615283)) (lf 1990851) (lf 3260743)) (node (node (lf 9346855575561) (lf 1116992775226589238) (lf 9346855575561) (lf 9346855575561)) (node (lf 1630403) (lf 11409391658) (lf 1630403) (lf 1630403)) (lf 16175194343) (lf 878297594512916496)) (node (node (lf 84122774184073) (lf 8265123241897275113548) (lf 84122774184073) (lf 84122774184073)) (lf 59928551710789) (lf 66528306077753) (lf 136351522775160)) (node (node (lf 1315106069256880132) (lf 884831) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 14161584277) (lf 3162371) (lf 1135002773273034768))) (node (node (node (lf 9740205138888510980100) (lf 109963243651144) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 134152768102548) (lf 11408850980) (lf 134152768102548) (lf 134152768102548)) (lf 1892455) (lf 3195219)) (node (node (lf 5570256915) (lf 1117012566435889242) (lf 5570256915) (lf 5570256915)) (node (lf 98530627489893313900199942) (lf 111063023042616) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1657395039200706664) (lf 918823944382414872)) (node (node (lf 12550643867) (lf 630578720997998600) (lf 12550643867) (lf 12550643867)) (lf 1695823) (lf 1153058410315186360) (lf 113262785413198)) (node (node (lf 15637733513) (lf 91268592222216) (lf 15637733513) (lf 15637733513)) (lf 1108007568553951382) (lf 3490065) (lf 7896125277042280857616)))) (node (node (node (node (lf 1204357) (lf 819754098428919832) (lf 1204357) (lf 1204357)) (node (lf 352269) (lf 909804095509135372) (lf 352269) (lf 352269)) (lf 778331) (lf 3309863)) (node (node (lf 13624500363) (lf 138551888150600) (lf 13624500363) (lf 13624500363)) (node (lf 12416639157) (lf 14093533220) (lf 12416639157) (lf 12416639157)) (lf 16712016103) (lf 3195235)) (node (node (lf 99516071190661) (lf 138552156831820) (lf 99516071190661) (lf 99516071190661)) (node (lf 57729259970569) (lf 127556637229126) (lf 57729259970569) (lf 57729259970569)) (lf 16712114419) (lf 123158389817440)) (node (node (lf 1319063) (lf 107758515421220) (lf 1319063) (lf 1319063)) (lf 16174915785) (lf 1056879) (lf 1080976073842098252))) (node (node (node (lf 2483101701) (lf 1116994972370796568) (lf 2483101701) (lf 2483101701)) (node (lf 8781505959233624260750) (lf 882782500026875916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 106994141370981130044981282) (lf 3506497)) (node (node (lf 1140973579) (lf 9150404811357684154414) (lf 1140973579) (lf 1140973579)) (node (lf 1126004372998013082) (lf 11140825126) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 15772246187) (lf 3506553)) (node (node (lf 12282159251) (lf 9150593976835685220424) (lf 12282159251) (lf 12282159251)) (lf 120410416455883) (lf 8121147447) (lf 138551552753710)) (node (node (lf 15100813469) (lf 107759388057668) (lf 15100813469) (lf 15100813469)) (lf 63228026216531) (lf 8658034785) (lf 7379382255796850196496))) (node (node (node (lf 9597689991) (lf 1135024764042788888) (lf 9597689991) (lf 9597689991)) (node (lf 8929061901273753084066) (lf 81371108507668) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 7852597349) (lf 3195211)) (node (node (lf 1224996691971784712) (lf 136351925567608) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 11953940561512800755778) (lf 107764085456946) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 16040943791) (lf 107214867136528)) (node (node (lf 101715631349909) (lf 1135043459230400588) (lf 101715631349909) (lf 101715631349909)) (lf 59928551710733) (lf 13872496543863466164280) (lf 102266796531766)) (node (node (lf 10847144912192639614982) (lf 5460866824533992112136) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 14094467220) (lf 3227907) (lf 1008905282241953808))) (node (node (node (lf 13490004103) (lf 131953476206704) (lf 13490004103) (lf 13490004103)) (node (lf 11437512781245968695318) (lf 882803388063301668) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 16040927463) (lf 3359063)) (node (node (lf 12013707411) (lf 1117024661063794800) (lf 12013707411) (lf 12013707411)) (node (lf 118211393167559) (lf 12348915768) (lf 118211393167559) (lf 118211393167559)) (lf 7852679251) (lf 981891931351760920)) (node (node (lf 86322065875085) (lf 945830694914506760) (lf 86322065875085) (lf 86322065875085)) (lf 13893198023) (lf 16980599019) (lf 123157785895008)) (node (node (lf 15637880969) (lf 765686710691774472) (lf 15637880969) (lf 15637880969)) (lf 67626206978123) (lf 3293461) (lf 8043708236831480463376)))) (node (node (node (node (lf 1204359) (lf 1008905282778824728) (lf 1204359) (lf 1204359)) (node (lf 892965) (lf 1044912086343516172) (lf 892965) (lf 892965)) (lf 1827035) (lf 3391789)) (node (node (lf 86321394720907) (lf 1080976071224852556) (lf 86321394720907) (lf 86321394720907)) (node (lf 16711622839) (lf 884772) (lf 16711622839) (lf 16711622839)) (lf 15638241481) (lf 3285391)) (node (node (lf 10537312389) (lf 138553499009120) (lf 10537312389) (lf 10537312389)) (node (lf 128106595147913) (lf 13556875338) (lf 128106595147913) (lf 128106595147913)) (lf 139104933028069) (lf 16912769180)) (node (node (lf 1564827) (lf 778276) (lf 1564827) (lf 1564827)) (lf 16174915729) (lf 909407) (lf 138552291123278))) (node (node (node (lf 4630618117) (lf 7896107267041817853976) (lf 4630618117) (lf 4630618117)) (node (lf 1974417) (lf 909804096717406220) (lf 1974417) (lf 1974417)) (lf 1876163) (lf 3195205)) (node (node (lf 5301985295) (lf 9150485876150976970798) (lf 5301985295) (lf 5301985295)) (node (lf 1564847) (lf 107763548586026) (lf 1564847) (lf 1564847)) (lf 7584194637) (lf 3416479)) (node (node (lf 14429905047) (lf 7896134317226884448332) (lf 14429905047) (lf 14429905047)) (lf 129207314800843) (lf 16712130775) (lf 109964250480712)) (node (node (lf 1008894837687255184) (lf 111057050501194) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 12470512451469747699730) (lf 1056865) (lf 783712106733486096))) (node (node (node (lf 13355901063) (lf 9150593950447406153752) (lf 13355901063) (lf 13355901063)) (node (lf 101716973740181) (lf 9932996628) (lf 101716973740181) (lf 101716973740181)) (lf 7315693637) (lf 3342667)) (node (node (lf 9731940489) (lf 138551888347208) (lf 9731940489) (lf 9731940489)) (node (lf 11953940561512599404548) (lf 11946131506) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 8855513644349823500462) (lf 1008913528579162128)) (node (node (lf 828750302635278484) (lf 8855419053356566134862) (lf 828750302635278484) (lf 828750302635278484)) (lf 59929625468941) (lf 136905775554745) (lf 981891933365026870)) (node (node (lf 15503646887) (lf 81372987424776) (lf 15503646887) (lf 15503646887)) (lf 1761367) (lf 3350935) (lf 1135007171319611408))) (node (node (node (lf 110511187435657) (lf 918834390011314230) (lf 110511187435657) (lf 110511187435657)) (node (lf 135802102669491) (lf 891820483057057828) (lf 135802102669491) (lf 135802102669491)) (lf 16040911015) (lf 3178845)) (node (node (lf 14161436819) (lf 9150485880549023481910) (lf 14161436819) (lf 14161436819)) (node (lf 127008023109831) (lf 909834883042984004) (lf 127008023109831) (lf 127008023109831)) (lf 16846332147) (lf 107214061928494)) (node (node (lf 87971467575444) (lf 76972189581324) (lf 87971467575444) (lf 87971467575444)) (lf 8781650092016033906830) (lf 16846315707) (lf 16912957603)) (node (node (lf 102816082649227) (lf 882780301003620360) (lf 102816082649227) (lf 102816082649227)) (lf 104576584825608357357961242) (lf 3244315) (lf 1135043455203868688))))) (node (node (node (node (node (lf 155653) (lf 1080949682677350424) (lf 155653) (lf 155653)) (node (lf 1053944579064422562) (lf 127552476479496) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1126021967331803290) (lf 3178789)) (node (node (lf 5033517067) (lf 918844285615964232) (lf 5033517067) (lf 5033517067)) (node (lf 9076653869361651826838) (lf 107759387836452) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1908841) (lf 3408225)) (node (node (lf 10268876947) (lf 9150593966940080570422) (lf 10268876947) (lf 10268876947)) (node (lf 8486430125394151096454) (lf 13154222148) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16846315731) (lf 109964250284104)) (node (node (lf 778273) (lf 76973062479884) (lf 778273) (lf 778273)) (lf 15101190345) (lf 140754468946164) (lf 1117002671837872200))) (node (node (node (lf 1597579) (lf 7379517368183718068248) (lf 1597579) (lf 1597579)) (node (lf 1360112928808026126) (lf 8560054939110678544396) (lf 1360112928808026126) (lf 1360112928808026126)) (lf 12987084341976450695200) (lf 3326259)) (node (node (lf 112710479093893) (lf 1008926173768187994) (lf 112710479093893) (lf 112710479093893)) (node (lf 16711622809) (lf 1099005860212703268) (lf 16711622809) (lf 16711622809)) (lf 9150666052579048063176) (lf 3539313)) (node (node (lf 3691192343) (lf 8265060189303468556360) (lf 3691192343) (lf 3691192343)) (node (lf 1663051) (lf 16375513196) (lf 1663051) (lf 1663051)) (lf 16712114357) (lf 107214867382318)) (node (node (lf 270361) (lf 12819185706) (lf 270361) (lf 270361)) (lf 1080987069697327304) (lf 2105535) (lf 1117015865977405536))) (node (node (node (lf 10000343173) (lf 8043699234030272217112) (lf 10000343173) (lf 10000343173)) (node (lf 102816619602099) (lf 9396125708) (lf 102816619602099) (lf 102816619602099)) (lf 1892515) (lf 3162439)) (node (node (lf 13892968591) (lf 1135043457217134638) (lf 13892968591) (lf 13892968591)) (node (lf 614467) (lf 909820590465564714) (lf 614467) (lf 614467)) (lf 7584210991) (lf 878285499884830736)) (node (node (lf 10330320810210796666888) (lf 8855401037858544992332) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 8634058124478159274122) (lf 16577781943) (lf 123158390014048)) (node (node (lf 1368227) (lf 778332) (lf 1368227) (lf 1368227)) (lf 16309248211) (lf 17249018081) (lf 1008892088102420496))) (node (node (node (lf 13745036271621) (lf 918829991964803118) (lf 13745036271621) (lf 13745036271621)) (node (lf 134152768102578) (lf 91266713174052) (lf 134152768102578) (lf 134152768102578)) (lf 15638241477) (lf 3490127)) (node (node (lf 1812111379) (lf 138552291000398) (lf 1812111379) (lf 1812111379)) (node (lf 1630279) (lf 882806688208945208) (lf 1630279) (lf 1630279)) (lf 1657386792662171752) (lf 102265521373208)) (node (node (lf 1270064574753816586) (lf 9150593986731289870426) (lf 1270064574753816586) (lf 1270064574753816586)) (lf 13758980237) (lf 9445854497302812360888) (lf 109964250529864)) (node (node (lf 1368201) (lf 9127100424) (lf 1368201) (lf 1368201)) (lf 135804116066455) (lf 3375377) (lf 9150485859658302554128)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7379481339386699038744) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 352293) (lf 747674506507878412) (lf 352293) (lf 352293)) (lf 1567305453124927564) (lf 3326245)) (node (node (lf 13624254603) (lf 1008916278163537992) (lf 13624254603) (lf 13624254603)) (node (lf 8120639543) (lf 13556596772) (lf 8120639543) (lf 8120639543)) (lf 13282160193960349040712) (lf 3514795)) (node (node (lf 86321931657349) (lf 1080973874214862920) (lf 86321931657349) (lf 86321931657349)) (node (lf 57729259987013) (lf 111063962566726) (lf 57729259987013) (lf 57729259987013)) (lf 1675405039932162148) (lf 112163273539660)) (node (node (lf 778255) (lf 81370236551188) (lf 778255) (lf 778255)) (lf 15101190289) (lf 16980590836) (lf 927853686511222860))) (node (node (node (lf 1089541) (lf 900822190256619544) (lf 1089541) (lf 1089541)) (node (lf 11745452175) (lf 7453367388276404027404) (lf 11745452175) (lf 11745452175)) (lf 843877) (lf 3408193)) (node (node (lf 918820095555379338) (lf 900818893198131246) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 855786745484361882) (lf 882796793678037030) (lf 855786745484361882) (lf 855786745484361882)) (lf 16040943787) (lf 3252619)) (node (node (lf 10268893319) (lf 8043708267617806041160) (lf 10268893319) (lf 10268893319)) (lf 99740291179273090748661770) (lf 9298276040563618513076) (lf 1008913530592428078)) (node (node (lf 794657) (lf 909834883244310596) (lf 794657) (lf 794657)) (lf 1080987069697294480) (lf 2023615) (lf 702645114417381392))) (node (node (node (lf 2617319431) (lf 8043708241229526974488) (lf 2617319431) (lf 2617319431)) (node (lf 102816619585683) (lf 882786895388770324) (lf 102816619585683) (lf 102816619585683)) (lf 1990819) (lf 3293511)) (node (node (lf 18143082815497) (lf 138550680387638) (lf 18143082815497) (lf 18143082815497)) (node (lf 1663171) (lf 1044928579018391594) (lf 1663171) (lf 1663171)) (lf 16175194319) (lf 107214464483344)) (node (node (lf 101715094462613) (lf 8855419052257054507084) (lf 101715094462613) (lf 101715094462613)) (lf 42336231399437) (lf 13872528070710259515496) (lf 136351522422851)) (node (node (lf 1368103) (lf 1826924) (lf 1368103) (lf 1368103)) (lf 16443400341) (lf 3187075) (lf 819754097892048912))) (node (node (node (lf 9740205143286557491204) (lf 112162266906700) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1499191) (lf 93464662720548) (lf 1499191) (lf 1499191)) (lf 7047274567) (lf 3227987)) (node (node (lf 5570453523) (lf 138553096306778) (lf 5570453523) (lf 5570453523)) (node (lf 98531217785703672605851654) (lf 115461069619256) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1974511) (lf 918841536568459288)) (node (node (lf 14698127515) (lf 666607518017028104) (lf 14698127515) (lf 14698127515)) (lf 61028197556295) (lf 1153058410180968632) (lf 117660227756118)) (node (node (lf 1515657) (lf 7231889363602151653384) (lf 1515657) (lf 1515657)) (lf 1108007568553853078) (lf 3522833) (lf 8043699229632225706000)))) (node (node (node (node (lf 1335429) (lf 900818891721736216) (lf 1335429) (lf 1335429)) (node (lf 892971) (lf 945832893064970252) (lf 892971) (lf 892971)) (lf 778327) (lf 3326247)) (node (node (lf 1155085) (lf 927853683893977164) (lf 1155085) (lf 1155085)) (node (lf 101717107974297) (lf 115455969345572) (lf 101717107974297) (lf 101717107974297)) (lf 15638257865) (lf 3309923)) (node (node (lf 10268876933) (lf 963883582437900366) (lf 10268876933) (lf 10268876933)) (node (lf 13490512069) (lf 13288439878) (lf 13490512069) (lf 13490512069)) (lf 136905641320629) (lf 131952335356016)) (node (node (lf 1319055) (lf 122608700391460) (lf 1319055) (lf 1319055)) (lf 13758963857) (lf 1056863) (lf 138552156643404))) (node (node (node (lf 4630585349) (lf 138550948593688) (lf 4630585349) (lf 4630585349)) (node (lf 1433745) (lf 108861046964236) (lf 1433745) (lf 1433745)) (lf 1892581) (lf 3522881)) (node (node (lf 1140973575) (lf 1135007173332877358) (lf 1140973575) (lf 1140973575)) (node (lf 9224227823600260169882) (lf 127554489745446) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1126030764498567338) (lf 3539321)) (node (node (lf 14429642899) (lf 1135030264822235208) (lf 14429642899) (lf 14429642899)) (lf 113813212455051) (lf 7986667575) (lf 107214598996022)) (node (node (lf 10805780625) (lf 13288333382) (lf 10805780625) (lf 10805780625)) (lf 63228026183699) (lf 1056889) (lf 8264825971336519286800))) (node (node (node (lf 10134560903) (lf 8265123213309972791320) (lf 10134560903) (lf 10134560903)) (node (lf 8929043885775664726162) (lf 107762072190996) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 7047258181) (lf 3244363)) (node (node (lf 1224996691971768328) (lf 16912957620) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 11953832472922519257092) (lf 108863597101106) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 16040911055) (lf 900827137522073616)) (node (node (lf 101715094446217) (lf 8043744299713359953998) (lf 101715094446217) (lf 101715094446217)) (lf 59929625468997) (lf 13872528070710259417144) (lf 900827140072210486)) (node (node (lf 12282355879) (lf 630578717038575624) (lf 12282355879) (lf 12282355879)) (lf 16376283284) (lf 3285391) (lf 1116991673299042320))) (node (node (node (lf 10268778629) (lf 136351522717816) (lf 10268778629) (lf 10268778629)) (node (lf 11437512781245968597014) (lf 11945787428) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 16577798375) (lf 3424599)) (node (node (lf 14161191059) (lf 138554572701808) (lf 14161191059) (lf 14161191059)) (node (lf 127007486189767) (lf 108864805060676) (lf 127007486189767) (lf 127007486189767)) (lf 7852679219) (lf 1008913529116033048)) (node (node (lf 88521223348365) (lf 9127583752) (lf 88521223348365) (lf 88521223348365)) (lf 16040714443) (lf 16980599003) (lf 131953878917232)) (node (node (lf 127555698213000) (lf 101164197019656) (lf 127555698213000) (lf 127555698213000)) (lf 51133398212635) (lf 3326229) (lf 1135020365459341328)))) (node (node (node (node (lf 1335431) (lf 1080962876816883736) (lf 1335431) (lf 1335431)) (node (lf 7315169293) (lf 76973061996556) (lf 7315169293) (lf 7315169293)) (lf 1827031) (lf 3359023)) (node (node (lf 112709673787531) (lf 1117004868243882060) (lf 112709673787531) (lf 112709673787531)) (node (lf 136901614297241) (lf 16375513124) (lf 136901614297241) (lf 136901614297241)) (lf 136905372803273) (lf 3375473)) (node (node (lf 12147990677) (lf 138555109621880) (lf 12147990677) (lf 12147990677)) (node (lf 15638012101) (lf 111057922916426) (lf 15638012101) (lf 15638012101)) (lf 16980582645) (lf 16913031324)) (node (node (lf 1826971) (lf 1826852) (lf 1826971) (lf 1826971)) (lf 16175079625) (lf 14093889000144529899614) (lf 981902379597906006))) (node (node (node (lf 2483200005) (lf 8265042148516679974936) (lf 2483200005) (lf 2483200005)) (node (lf 16107552912) (lf 909804097791148044) (lf 16107552912) (lf 16107552912)) (lf 1876131) (lf 3227973)) (node (node (lf 13892722831) (lf 1135017068937674798) (lf 13892722831) (lf 13892722831)) (node (lf 175930450837536) (lf 8560172049193664806954) (lf 175930450837536) (lf 175930450837536)) (lf 1957999) (lf 3359103)) (node (node (lf 7896026202252887867526) (lf 8043708269816829296716) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 120410416439435) (lf 16712130743) (lf 112163273736268)) (node (node (lf 303139) (lf 111057922941002) (lf 303139) (lf 303139)) (lf 12470512453668770955282) (lf 17249050873) (lf 98966516662288))) (node (node (node (lf 13356032135) (lf 1135030261601009688) (lf 13356032135) (lf 13356032135)) (node (lf 134702591025331) (lf 1044916484659019796) (lf 134702591025331) (lf 134702591025331)) (lf 7315693605) (lf 3391821)) (node (node (lf 1187981) (lf 1008918478797406284) (lf 1187981) (lf 1187981)) (node (lf 13758963909) (lf 127555295051826) (lf 13758963909) (lf 13758963909)) (lf 1974385) (lf 1080971122617221136)) (node (node (lf 828746454143238280) (lf 9150566958536455831630) (lf 828746454143238280) (lf 828746454143238280)) (lf 12249124496039062568972) (lf 141303956283625) (lf 1008913531129298998)) (node (node (lf 15503515783) (lf 765686706262540296) (lf 15503515783) (lf 15503515783)) (lf 12618104422856248672278) (lf 3178761) (lf 900822189719748624))) (node (node (node (lf 13490135177) (lf 1116992773615976502) (lf 13490135177) (lf 13490135177)) (node (lf 135802102669479) (lf 909834881834975268) (lf 135802102669479) (lf 135802102669479)) (lf 16577781959) (lf 3244381)) (node (node (lf 1220629) (lf 1135017069474545718) (lf 1220629) (lf 1220629)) (node (lf 127007486173319) (lf 909834884116725828) (lf 127007486173319) (lf 127007486173319)) (lf 16443662547) (lf 13087703196)) (node (node (lf 87971467575436) (lf 882782499154460684) (lf 87971467575436) (lf 87971467575436)) (lf 13893214409) (lf 16846250203) (lf 16913031354)) (node (node (lf 129205167055019) (lf 108860778528776) (lf 129205167055019) (lf 129205167055019)) (lf 104576584825608357357895706) (lf 3359007) (lf 98966516727832))))) (node (node (node (node (node (lf 286725) (lf 1116978479696379928) (lf 286725) (lf 286725)) (node (lf 1053937981793255562) (lf 9127690248) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 9224371956382669815962) (lf 3195173)) (node (node (lf 9597722763) (lf 927851484870721608) (lf 9597722763) (lf 9597722763)) (node (lf 9076653868811560468630) (lf 1098986069003108388) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 66528037642343) (lf 3440993)) (node (node (lf 99516339626131) (lf 1135030263614275638) (lf 99516339626131) (lf 99516339626131)) (node (lf 8486466154191170060422) (lf 134153572876356) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16846315699) (lf 112160655638563)) (node (node (lf 221199) (lf 81370236092436) (lf 221199) (lf 221199)) (lf 16174932169) (lf 140754468946164) (lf 138551887462435))) (node (node (node (lf 1335443) (lf 7527091320773662916632) (lf 1335443) (lf 1335443)) (node (lf 1360147563759878158) (lf 765688909715030028) (lf 1360147563759878158) (lf 1360147563759878158)) (lf 12987084341976450695200) (lf 3424567)) (node (node (lf 702640716170477700) (lf 138553096110170) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1116994424628740248) (lf 134148204101668) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 7315742795) (lf 3178869)) (node (node (lf 5838675991) (lf 8855355999663247949896) (lf 5838675991) (lf 5838675991)) (node (lf 50033081294923) (lf 127550597431388) (lf 50033081294923) (lf 50033081294923)) (lf 16980549861) (lf 900827139535339566)) (node (node (lf 6509830169) (lf 11409285162) (lf 6509830169) (lf 6509830169)) (lf 1008919579920498832) (lf 2056439) (lf 138553499082848))) (node (node (node (lf 13221568645) (lf 8265060162915189489688) (lf 13221568645) (lf 13221568645)) (node (lf 100617462112403) (lf 76973062455308) (lf 100617462112403) (lf 100617462112403)) (lf 1990891) (lf 3211591)) (node (node (lf 7600842263877932630150) (lf 900819993112412214) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 680003) (lf 115460130095146) (lf 680003) (lf 680003)) (lf 7449731119) (lf 89620667826192)) (node (node (lf 10330428900450345598996) (lf 9150548943038434689100) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1679437) (lf 16577650871) (lf 131954483036272)) (node (node (lf 1400995) (lf 15570108511) (lf 1400995) (lf 1400995)) (lf 8929206034056095482002) (lf 17248952545) (lf 138548935262224))) (node (node (node (lf 40133315338245) (lf 100067639001142) (lf 40133315338245) (lf 40133315338245)) (node (lf 1098979476296319124) (lf 882798990016725028) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 16443547845) (lf 3539279)) (node (node (lf 3422724115) (lf 1117010367412633686) (lf 3422724115) (lf 3422724115)) (node (lf 47834058006599) (lf 882806689282687032) (lf 47834058006599) (lf 47834058006599)) (lf 1657395039200723052) (lf 107214867202072)) (node (node (lf 10537361555) (lf 1135043460572577888) (lf 10537361555) (lf 10537361555)) (lf 13758931085) (lf 1153058410315284664) (lf 112162669617228)) (node (node (lf 1908903) (lf 1044909887320260616) (lf 1908903) (lf 1908903)) (lf 1108007568553951430) (lf 3440913) (lf 1135017066924408848)))) (node (node (node (node (lf 1106053) (lf 9150368770466037219352) (lf 1106053) (lf 1106053)) (node (lf 2885984269) (lf 801717702841630732) (lf 2885984269) (lf 2885984269)) (lf 191321466445900) (lf 3162407)) (node (node (lf 11476787339) (lf 1080973872201597000) (lf 11476787339) (lf 11476787339)) (node (lf 66524279136281) (lf 111056849027108) (lf 66524279136281) (lf 66524279136281)) (lf 13282196222757368004680) (lf 3539297)) (node (node (lf 99516339658901) (lf 1117002671233892424) (lf 99516339658901) (lf 99516339658901)) (node (lf 40136939708425) (lf 115462009143366) (lf 40136939708425) (lf 40136939708425)) (lf 204517015437412) (lf 113262785167438)) (node (node (lf 10551960966120767406094) (lf 93464864047140) (lf 10551960966120767406094) (lf 10551960966120767406094)) (lf 16174932113) (lf 17181942004) (lf 981896882039767116))) (node (node (node (lf 872488965) (lf 1008908581313708056) (lf 872488965) (lf 872488965)) (node (lf 16040452267) (lf 107761535320076) (lf 16040452267) (lf 16040452267)) (lf 942181) (lf 3440961)) (node (node (lf 918820095555379332) (lf 1116991675312308270) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1126004372998078634) (lf 108862791794726) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 16846250187) (lf 3424633)) (node (node (lf 12282175639) (lf 9150512912042392404040) (lf 12282175639) (lf 12282175639)) (lf 99740291233316286277107722) (lf 2023543) (lf 1080971124630487086)) (node (node (lf 10805813401) (lf 13154115652) (lf 10805813401) (lf 10805813401)) (lf 1080987069563076752) (lf 9445859000902036996286) (lf 810731505474273296))) (node (node (node (lf 4764803079) (lf 8043744270026546003992) (lf 4764803079) (lf 4764803079)) (node (lf 133603213631667) (lf 9932406804) (lf 133603213631667) (lf 133603213631667)) (lf 8929278100447367282850) (lf 3342663)) (node (node (lf 1224988445433233416) (lf 109963646500936) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1728707) (lf 93465736871978) (lf 1728707) (lf 1728707)) (lf 16175194287) (lf 878301992559493136)) (node (node (lf 101715094462601) (lf 9150593979034708475980) (lf 101715094462601) (lf 101715094462601)) (lf 59929625469003) (lf 113643749955258445950943288) (lf 136352529547384)) (node (node (lf 10846928735012479320070) (lf 16375513183) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 16443285653) (lf 3195139) (lf 102266662158352))) (node (node (node (lf 10268778631) (lf 113261778534478) (lf 10268778631) (lf 10268778631)) (node (lf 31339772796967) (lf 1044928579017981988) (lf 31339772796967) (lf 31339772796967)) (lf 7047274535) (lf 3277139)) (node (node (lf 10134659219) (lf 1117015864970772576) (lf 10134659219) (lf 10134659219)) (node (lf 98531217821732469624815622) (lf 12348784696) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1974505) (lf 927848735823216664)) (node (node (lf 12550627467) (lf 882780300131205128) (lf 12550627467) (lf 12550627467)) (lf 12322920488879339945998) (lf 8255332443) (lf 117660831924310)) (node (node (lf 1908921) (lf 7305676339897124077576) (lf 1908921) (lf 1908921)) (lf 9076798001593970114710) (lf 3178773) (lf 8265060158517142978576)))) (node (node (node (node (lf 1597573) (lf 918833290231250968) (lf 1597573) (lf 1597573)) (node (lf 7315218445) (lf 9395535884) (lf 7315218445) (lf 7315218445)) (lf 778319) (lf 3162411)) (node (node (lf 1140957195) (lf 963882480913006668) (lf 1140957195) (lf 1140957195)) (node (lf 136901614297269) (lf 753700) (lf 136901614297269) (lf 136901614297269)) (lf 136904835899593) (lf 3178857)) (node (node (lf 12147957909) (lf 1008919578711687246) (lf 12147957909) (lf 12147957909)) (node (lf 15638012103) (lf 1044943972449714246) (lf 15638012103) (lf 15638012103)) (lf 16980549875) (lf 131954482839664)) (node (node (lf 1269911) (lf 111057050353700) (lf 1269911) (lf 1269911)) (lf 16175079629) (lf 1007727) (lf 1008919579315667022))) (node (node (node (lf 1409392645) (lf 7527172385566955733016) (lf 1409392645) (lf 1409392645)) (node (lf 1974447) (lf 891789699281633292) (lf 1974447) (lf 1974447)) (lf 1925349) (lf 3547567)) (node (node (lf 3154255887) (lf 7600959373956556062766) (lf 3154255887) (lf 3154255887)) (node (lf 1564859) (lf 101166478721066) (lf 1564859) (lf 1564859)) (lf 7584194667) (lf 3187075)) (node (node (lf 12282159239) (lf 1135039060915388488) (lf 12282159239) (lf 12282159239)) (lf 129207314784459) (lf 16712130803) (lf 12483723427)) (node (node (lf 15100813465) (lf 945866978798223434) (lf 15100813465) (lf 15100813465)) (lf 12470512453668972421186) (lf 8657969249) (lf 9150269686876188377104))) (node (node (node (lf 13355786375) (lf 9150566928849641881624) (lf 13355786375) (lf 13355786375)) (node (lf 8929061900174174208146) (lf 108861583835156) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 7047258149) (lf 3260747)) (node (node (lf 88520417976457) (lf 1008916279774150728) (lf 88520417976457) (lf 88520417976457)) (node (lf 97926681079912863791333380) (lf 111062620389426) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040911023) (lf 927848735286345744)) (node (node (lf 6789122479188201341064) (lf 8265105228598277226574) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 51132458639373) (lf 13872528070710125199416) (lf 927848737836482614)) (node (node (lf 15503581351) (lf 76974940848136) (lf 15503581351) (lf 15503581351)) (lf 134154513055892) (lf 3293443) (lf 138550545874960))) (node (node (node (lf 13490004101) (lf 16912908444) (lf 13490004101) (lf 13490004101)) (node (lf 101717107957927) (lf 882806686598234148) (lf 101717107957927) (lf 101717107957927)) (lf 15638257863) (lf 3359067)) (node (node (lf 12013723795) (lf 138555109572728) (lf 12013723795) (lf 12013723795)) (node (lf 127008023060679) (lf 891820485607211076) (lf 127008023060679) (lf 127008023060679)) (lf 7718199347) (lf 1080971123154092056)) (node (node (lf 720662262378037388) (lf 74773166784520) (lf 720662262378037388) (lf 720662262378037388)) (lf 16040714439) (lf 16980598971) (lf 131954483085424)) (node (node (lf 1400875) (lf 828737105475076104) (lf 1400875) (lf 1400875)) (lf 67626072694811) (lf 3424537) (lf 8265123208911926280208)))) (node (node (node (node (lf 1597575) (lf 1116991673835913240) (lf 1597575) (lf 1597575)) (node (lf 892941) (lf 1098955282677268492) (lf 892941) (lf 892941)) (lf 1827023) (lf 3506479)) (node (node (lf 112710479093899) (lf 138552156586060) (lf 112710479093899) (lf 112710479093899)) (node (lf 12416622745) (lf 127550328897572) (lf 12416622745) (lf 12416622745)) (lf 16712081641) (lf 3457393)) (node (node (lf 12147925125) (lf 7600977402648716738632) (lf 12147925125) (lf 12147925125)) (node (lf 13490495625) (lf 14093746258) (lf 13490495625) (lf 13490495625)) (lf 139104933028021) (lf 107214464729134)) (node (node (lf 1237135) (lf 6376095780) (lf 1237135) (lf 1237135)) (lf 15101141137) (lf 2105595) (lf 1008923977362178134))) (node (node (node (lf 4630683653) (lf 9150485864056349065240) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 115458116829196) (lf 1466419) (lf 1466419)) (lf 1925351) (lf 3260741)) (node (node (lf 11745222795) (lf 1135019267960963118) (lf 11745222795) (lf 11745222795)) (node (lf 1597507) (lf 882798992701292586) (lf 1597507) (lf 1597507)) (lf 7584211051) (lf 3383707)) (node (node (lf 1253401) (lf 8265069198701746569292) (lf 1253401) (lf 1253401)) (lf 8043708269824413548682) (lf 16577880279) (lf 113262785364046)) (node (node (lf 319523) (lf 14093639762) (lf 319523) (lf 319523)) (lf 14698602707) (lf 17249050865) (lf 900805697045331984))) (node (node (node (lf 7305658333200028598407) (lf 1135039057694162968) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702322573461) (lf 765703198936973348) (lf 134702322573461) (lf 134702322573461)) (lf 7852564549) (lf 3359055)) (node (node (lf 1187977) (lf 1117004869854494796) (lf 1187977) (lf 1187977)) (node (lf 15369576645) (lf 11946262578) (lf 15369576645) (lf 15369576645)) (lf 62129856946281) (lf 138549405024272)) (node (node (lf 828750302635278472) (lf 1135030265224888398) (lf 828750302635278472) (lf 828750302635278472)) (lf 12249124504285601153036) (lf 141303956283577) (lf 1080971125167358006)) (node (node (lf 127005875364007) (lf 828737101985251336) (lf 127005875364007) (lf 127005875364007)) (lf 12618104422856248573974) (lf 3211529) (lf 1008908580776837136))) (node (node (node (lf 7379382255801213173892) (lf 109963646304328) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7010591510958326464662) (lf 13153894436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16577781927) (lf 3277149)) (node (node (lf 151734014066692) (lf 8043699250522946633782) (lf 151734014066692) (lf 151734014066692)) (node (lf 127008023044231) (lf 115461874925636) (lf 127008023044231) (lf 127008023044231)) (lf 16443662515) (lf 107214598799414)) (node (node (lf 86321998758028) (lf 12818939916) (lf 86321998758028) (lf 86321998758028)) (lf 15101190349) (lf 16846250171) (lf 927851487487967304)) (node (node (lf 129204361715851) (lf 891787500258377736) (lf 129204361715851) (lf 129204361715851)) (lf 1126021967331868874) (lf 3440927) (lf 819740904289386520))))))
set_option maxRecDepth 524288 in
private def p17867 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d4e2848b52956f0b3455b4b878366299a529c2c314a5173616485cc952b106c54a402d856e00b2119c2bb04650dee20f837a8407071c1014207838e081a102c1c704090b8e16482e287ff106c1ff4345859a0d1219fc2cd067d27660e489d885030ae4140428585720a12143c2b9050d0ad615b82b4855f0adc15742ad856e0ab20f0c1c503c108260e3820884a307241284255839209521e3c2cf078d0c1e165830687df10741f743ed883a0fb21f5c41d07d509fe15c827e85070ae4141425983920962129c1c904a5095e0e482568417071c105430985960c22182c2cb06090c06165830086070b2c1814341859a0d021a1c2cd06850f9e20e83e687d310741f444078836101a201c41b0805100620d8400880b106c2024b8185962e02523c1c7148d182620e86088d4f0ae43534659809619625c2c4630a592e0e34385f78d6217da354c03f05b1189e35886268be717cc3544b8180ba12041844b7f818602fc01542d985820b625bec4110b7610925bdc13116dd2de62bb82ae885310442144b77899613242274b75857204bc13f4b738d0e1abe35886ae96e316842d3858496df10742a182f707d92db616684b3089d2dae024842c85630adc1584b698322065c0ab442b836e10aa30cc6290c312d9e5b281af032e05ea23fc259005607ec0b782b288f711fc23d85ae8483070c1204b65835e055a5a1c577056129a62df8a688bc31a042f0461d968618725b1c0b704510ace15b82b296c30adc2bb82b296bf05ac0be4a478966024c1044a3d88aa123a518c4d709a6113a516ca2d16060c4457a4a2d86260c3c58948cb919628b4518834b148d28b64658a2d069228ca51dc31308aa0b62516c34f119728f451d83551459204e409828b0522232a409c81f051a204a5aec5a70b3e15aa5adc13107d52c261a8834d16112d6601d82da96af06440cb815885b7116c16d46418d0219025aac191032e057a2f9c6810be517d632186290be9188626280b7044d109e20885b7084d058635b862082bb05740c9816096a703ec1e34b518bbe18ea5a7c03505ad2d36046833e969705b40b4833e96931afc30e4b478b6e1044261837109d22d0c32f40af8ae615c422740ad815a00440574b3f8aea162a59bc4c509d12ade0468342952b15e41e28402950f18cc345c68d0d1529de0d682bc94e70124004802a94db0adc2bf8a69899216ba533c4190855162620d82b70b0216ba0c0c51d0b1105fe0bf81910301298622b81ca94a711c402882ee8d7301ac30385df8d72177a2b6c0dd015515a62b685a10ad129362df85849497191431c42d385820b4a515ca2b06ae2bba4c8c0431321285616082da934306bc0ad4995814e05cc0ba81a09323036c05546b394f2086c57946a78a8e04ec14146478112191a328c6510d6e18e2337c21d1455194e1088ab68c8f0064008808701b601fc307c15102960682304c54702760faa2f8c0ff0c121a6c2f845d18ab215742d745cd80960b8a2c6c5f90d1a1aca286c575080510b604580a681df0b3407740f181e2054c09040f1801206840a6812081df12cc0498340805b15fc157400981e203bc0d04001819201940008009085a00cc1b38031005a02bc0558089011a26845298a91079e0f2c088800715422a5420083f110b110b601a80331509019e337860e801300cc0178a1c800302dc0338065017203240588a15085a00041b38033006200b4055808b042a292a000c001085a00cc1b3802d015e02ac045808d079e001c28683150ba216342e680088c23107c26c837a8ba3194c2e88647167e2a222e6c58d069e163e10a8a6c8b1b0854534450d82222102216c035006629fa000c001006600b41b380ab011619640e7c21514dd001e2c6859f0b1d000601a8033150626544c88a67068e00cc01a8365166e002432985d10c2219442e686a7150613bc0188a4d000e00045a381d1039e29ec216843108d609b418b84a503de152453b826f14e6282c2868a869417072412f89d8932300cc01a8a83132226560f38a60932300d4019843d087610dc533834706ca2cdc00486530ba218440188a4d13222654016800700022d1c0e78a7b04da2d240fb808b0412282c0b5817503422cbc077805b027204f25a4c0350066284a533c035006600b4055808b1427085453340098012000c5094615825e0a540ab45db8bb618525a3c009000e000423881d105da2d16309864d8d0219325a1c6bf0d392d0635b86508c8b1734322466f8d6e1a5a30bc6b70c2d17562ea866e967f00240008b3b88da0bb234cc5d10d3119662328658943f17443234a15806600bc50b4a13894e0cb2505c035006600b450580af014e022c1b38a66941700d4019802f006200b4004800500062cec5058a1114360b2418e82e307960f3c1a38363142a286450f8a13143a13cc1f884a7065a0ef432a86ad0cd92cf635c86108cb30b2418e836705c517662ec8658967728442328a1a96731adc3074b3786ce29f259ac0d516671a242f4c6a10bd104e609a813900552cc609b813300552cbe096812b00552cb62ba816d08052cae05b80d293b303cc27f825493ab064c0cb817c93a70c3418989fc85ab16942cf816b056100e616082d4806f00dc01c802f0066282a01cc03713b200e44e94037806200dc01e89d496532ca4522835716412ca61ac83551481) (ReplayFast.packedGroup 6 0xcde0b6833708092fbe03487d497db075411948ef825223ba5f3c4a503e92f860b58b4296bf06cc5af4bd1835218842dc8b490c560af220fc603083d0e6e59980d0822b16dc0d5839a820b041408a802a8b27164c0684bcb975a034a5e0c043014d2ef61df83ea973b01340e94b2d80d20522530c04500fd198e331868893b304ec1f648f782620fb2479c1a3073523be29a827291d7006c09048e39782198246fca6101a5236602480a691a71a6431d48af808a17fc01548758bee18bc15e474f840e080c2598b9c8d7f19d434346798cf21a1235ec0b901a10ece5d882d88737130c05c86b684730ecc35e83a311de08e40d683b30d7a0e8c477839b11be21d447b88d302d62d840fb85bf0b760e3c47188af098e02ec113861f0e9e1afa35ec3b301ba1af40dc8bec8d7b23bc0d688d911be23cc47785b7076621d40d880dd0d7a1094344869309762ef427348e782ce05a401546bd88121af246cc3b310ea06c40518bd08fab04940a445fd83662efa2c9c5e90bf9107e34e84e687672f8443a87d511de0ecc278841f11be02643a78bcb035602dc06885e50bd22d2434484250b26089c47b81f711a6207e0b58b608e9f102447b8b3f11d5107e1d9841f17951d36088815a883f1f541d9838111c623bc0d5841f0e9716ec3a4c1ab0851107e05c86830d122d242f48bd9042603421d9c7d511de06ac43a88f30b6e08f43a588df07560ebc25d841f09b203143a783b3081223dc475816d165a15d41d883bf080a239c04680ab009205ec0d7881f024e10a434386890cea1a4c1ee859909cd0ece185836b097602642db81ab0e9a1d245c486bb0d0e1a1434486750cba17a4349835f06c2034427384e5064a00d422a81890166166425f84c106f60b9417988e707c20b6431c8b410c020ecc198474f847a031426c841f11be23cc43a874f081205fc47b88eb165a0f34003474f89761f5404c85b703562e2434386850d1219d432e85e90d260d7c06884e7064a06242cc837b05ca0bcc1ef88e68e9723bc11e88f30b6e1f540d5887511ee2f9c04a874b035e207c5d788d906fa238c05c8bad01a11d2e0038875013e029404a82bb0faa06ac21481ab0e9e1d2c34485e901a202c405c88e311a6107c0b58b4302f6068459889d897cf23bc47985b7047a23dc3ea81ab10ea2fb40d78b8d14ee204c46981d517cd2fb65e8887497d7059c084817a97d3194416c4be78aee0a244ea8b5f035e204c14285a10b152f961e7836897af131405b86830d122d242f486930c422f5c0684be38b42169c2c54be191a623dc5efc5c117912f7629f85ae864f0c9c5edc4c706dd140e28185ae97b3131c1134bd7842e139a5eac48f17a71a643034bd196be234a5e7c57f05652f361df84030b4e0faa35ec6bd02f92f2e11b88ae979315dc2c54bc794c203425e2c0b701a12f0e2ba8b96821b0434080802a978319d41ef4bbf8b82299a5dec4c5046a22ba5ddc06901a52ee6088815c96772cec2734bb788522e0c0a44bb58bee179a5d9c1cb176318343214baf80d203545d6cb3308512eae5988284975302ec1b84ba78bda0342203c581080d2e961738ba38a6a04a41ef4ba1825e0a0a5c5c4c317152e7e02480a8973b05c42024a23944608745654b9b825e0a125ccc20705692e5e0b68404972b130c1b74b9389020c1a5c8c1af022205e2275c1710b021012272c4eb0b2613925c7c5eb0c652e36319868b08512e2e05c836e96fb17a40694b598d2613a25a7c4c305ce0dc2352c6350d492cee58484288bf317e43194b35884a2c2634586a294d317b40694a618cbe179251dc4c7045126562ea863e8d87067c0af46c19666034a35fc68b08491af60b688ea8d7706ac04c8b35084917fe02980550341003600685fe8d23063c34846b781a2139c2f6c5ed0d491ac605c80d28d5b03ec284825688ff072423f46a18092265234fc35316111a6e1ac8b588d2b00d451d468d8ae629a216dc2c105b51a061608b4e8ccb0b0c59d4637837a29820c0c5bd030107e60e081f886630b14198432d83522caa174c2c305d10bbe16182ee83a706fc0e941d1837e0742121c2c50659072e0de81ca8387070c12142d785820b5a1ddc2c707750bae16182ea85db0b0c17642f185860bc21dbc2c7076d0ee616383b887fb104c1fe436f882e0dba31ac6370c6917b631b85ec831f1a340c746298d1a19922f5c68d0bd517e634685f88c1b18a430645e38c52178a312c6290c490036340800c8d271a8434f46638d42198a33ac6b10ce919e635d86788cbb1aec32e461b8d76186a301c6bf0c05175e35f85d68cef1afc33b46738d7e19ca32fc6bf0cbd19fe34d867e82cb1ab40b2467d8d5a19f232ac6ad0ca9180635b86008b971adc2e546698d6e19a22cec6c30b391a46360859c8c071af42ce44338d2610ca300c691086517fe34a8432831f180c0c745fd8c02063a2fdc5ff031d175e2fe818e82cb17ec0b2400d8bae00322e9c5d30019173e2e7800c8b97172c00643fb88260fea1eec41507b90f8620a83e087bf10541ef4371882e0dc2195c2c506550cbe162832e86530b1419443bd858e0ef2212c4110849108e208842296f306b45be450d856e2de220dc41b0a1910ae20c842a96b710745ad4b6d838e2db25a1c2b716852e260d5842694ef16ec53b4b4b859a2d2a5a6c2cd1699)) (q (ReplayFast.packedGroup 6 0x341e16782c907a1341600c83048d5712b410245db8bb61aaa681c0550279340625d88e099ff168c2d58c2e8cc70b9c2148663175133f600e83049883045c14f815c925304942998c408bf724a42fd4cfb854214946044cf98092048267bc16b048a0ac2653c529194d2dce0e281c90501154e5b9855289ab11cc25244d189aa13425c1c24b0561295e5c1814493b7295452b830f13b50f161e28cc099eb0a4c0ea824905012a2e16782cb07cd2a06251856a8b230a34540455795160c3c54145538aae16442a943c187820f9a679c35b145d238e05d812905ce14d44714c4198821542678c5b3085104ee09d828699df04a41ee4a5394a62a42676c1910805238e471837089c7069c2714bb7824a2eda675c245168533a60cb828684e704941394a2d8b6e10a2211c5b70845174e51685d294f70c4c1888a7a99cf010450a44e38b6e138c2144ce585be14ac2344ce38a560b8423442f188e20bc2670c34b05b516360a4858d0aa131ae63581ca990704ec1424c7b803601fa58bcb05061a2c52504ca0916160c3c58b4a9188e231ea53eca07160a0c3c58a49298c4e09ca41bc837052224a2502c5b31905274e53e8a91150a0d24550448d970e02b2033c46f18ea019c24645d3940a274c4fc416582ca174a66fc5b319bb069c2144b59801e2d62340c34b0d01294e309864d14a5336e1a9836e999700446654cd993ca29fc1878a8899af0b9c1ef456f8ade0cba66ac0f304a9334e004812095ef0c441898af6964b152c5924c83990610a2547c1d505091a6e0ea869a950314cc2aa4a7d951e2a041a78a7c951f0d2c1aa8a8e86370c6c02b8c7896a32d443404cd196e610a2667c16b0561138e344869309c5333604580aa8bdf17bc07f4ccb803201fa035c04d18ea323c0354cc980ae0c12469c8d305ad2ebe0d18bae9877115461d4bef83462fba663c0d917811aa622a86a8864f02ec1934cb583522f1263fc461198d04de09b8cb48d3704bc63f42c185821a6a34ac2c10d29331e02082d6998b010461549d98a8e2762139c53304e5330e1df8cc182da100a65fcb11161e0fc45864cbd888610ec2524cbb80b60c0a65cc197032605e265bc059034132d60ec82848be3039c2f84cb388de0742658c50304ad32be0d281468f5b06a40d287ac995b19f433644d189a2113a655c0b909860dc2654c08b0411329e2d185a90b0932962de8562994715dc12282b1032e09fa650c4091711327e2928568993b0a34145885a993716cc58e46a9861a1aa227ec4fd078d326627f852c8be300f42f881ca992f008400980a6992b03f41eb4c9381ba2daa480c9010395324603e815e991f2ce42ee4c8d8116081a645c02102412de611e81e304651a460aa81208b9706b42dd82bd150e2de21dac5cb076a18021fac3f507e61a42644c5b71675321e11581e098c30fc46304c8589fe03cc12f8256984f010c61342ed80a211c41764c8396e61552001c34b094e19b42ea86550c7e0cbc00182da987f0c7c0234345812612cc1a24bd989fe095a5acc019014d17ce2f9850e96a70a0c142824903b6113a479c0bb17b118ee2dc84c3035218ec15e4643961213a231dcb590c61178e32185e30c7630fa34cc2cf16a518ee31d86990c86178c31c864508da31cc027848d11e601aa5c9c05d172532062e1856a98ff0a641424c7d85a6234e469848c98f701440e84c7988ee0c1263bc57507fd0d0e259834298eb11bc02681d084870204253824298e711b4188804f05d931c61888b148b9f2cf42e7424386a6090a13bc27704a931be1ac82d687df151c1f74c6d886e10d41b9830500320d024cac995142931ae59e860683e705640f9815a98d31184633c041039531960b0860498c703740564c6181da13dc1de46b58c6a1ad262fc1a5057931762da85510d6a18d415e4c5b8bb6190a2f7c5cb0bdd316618b84a498af004c01080aa98ab00640554c53802600840544c518c8228521ddc4150775202e14682911015313e27784a4989b004c01080dd0151312e236848c98932d041214c4783962ec416b4c458c720b62621c127163a31062c681469877010461d81ca987f013c0364c3d888e14b261dc6070d3228f21d9c0410766072a105c08b04152f4e0d180b9013216c425d84c30d6d24065e9848c909321241458900987310fc1a04c378baa192a5eac45717aa18da61ac0330c6d30ce20b80bb031d1ec614687b09863120402e81e0985f12742b14c2d803202a2615cbb314290ba623682e89853015c1834c2781b601fa612c0df00fd142607d850904b1011e02382e2984713bc11e4c21856e0aec60e4c1f89fe094a60ec08b04050bbe188846d009e0bba51ec30d08da28f260dcb330e91167631a859c8a07141c2814c1988ce173260bc1b70262299c2d083ec982b14c42a64bdb81762f6a609c13102b1304605181b102f9303e0a385f70d0e10a2606c1710b02100a605c5bd0a3a159a604c5c50acd301e2e28b86971f2e3c15e4c058a8a0a1a601c5c514cd1af60d586bc84eb14d409482749803049c29883dc97ff08fc285826897fb2cc4015824705052fee26184e694e7022c0e38a7297f314cc13a43ef82760fba58ec5310aa12bee465869f15f60d6458e48a78812229a5fbc3bf07cd2ca65948b00976f069c5db4bf582d605da5f9c2b702d606825f8c16b0565) (ReplayFast.packedGroup 6 0x1a9e0d58cf08277151c09d44818902078c35381e0874f00640088c24874b0e9c11d83a49333024c25982068883110421c84a492ff31b41b982e3001e004461c83048fab06dc097829919210a7629e829c80b314c402c441d85161f520c1c9c903062694610897f043a26620c1c2111331035620e8bdc819f033c0c180d49a3b16c431786310d5e1a4c68e855491bf065c1584679835202e446f8caa87fb109433c83fc970715ec5c14d7996122e22687c203011e343a6bbc53d0ad51bb62db8bd71aa11bae37686eb005535d611c8291102d21d60d28874848303b41204d73892612642274d71897625a26b7c435060d35b621f8437094918760e3861c8b9f127c2e1829b0ad50a0e29e8282848f091c13f41d18b9e07423dac1a503521ed2471c4c711c500360df800c97670d9c60c42db97660b6a6b5c4f307792a1e6a88a871a6135a60b68d67836605ea6b2c53b07cd358e2908513089d0aee15d84d70b5d183e021860e82b306bc0ac45818af2113c19d84048afb10541bf889682e305c42c082b0880f05c420345798af215f42274d61877e252a6afc3bf127919ee194867b0815355e2e18d569abb02344c84d5b811a02aa195c41708260caa6acc4f3082610541db440b88261044205460f811a00aa06bc0891a26183c06b87b6995b175455c4c37986e2ae2194c4170826129c19442e9882e1054174432b81020caa55ecab9195a103255cc413082a03a41dc4a7b865619ee5a0867a9487013c175424189ee090251ac4a7065d17ee51686bf07bd038e07280e301ce17ea517c5110a3613424f6c2b90a7a16ba1a1c0930685278602e89e093cf005401180aa93c72ae455e831113d9155e5178a35061a290a282c50514f6155a4f0c481060914164f389e1061a278a280c5050a0216ba27cc4fb09f216ba35ac1a90b6a1ad415e41198212046c5bf4107820e04645bf4a3b817628ea5c6c5bb17192cde29c8537089d17b62dc832d0bda2cda596c2bd031218bc2fb8b2c97df06a4145887517dd2e3e0d48b8e853b0a745cd4d578a76158a6aac49d19012e3e5c780d29aa714f434d4b2d83462cb22fcc5f91a6135462db8748867b0cf41bd4d4f8b621d2434386890d5e1a4c2a68d1d8b3213a267ec29114ed30ce26384130c5e18cc31586751866180c1fb83dc982714ec1f64be786023474482c47d0b5d18760e28232804f009c0d981110c3913f61ec84fd07a518760bc8cb91aa22d5a114c4c504521874350c5b1120916965c780d0888b04bc0ab443d838a111421e8be680b3122c2aa4027813e02941cb81b30832299c2fe859f0b4a17141bf839106ce0d945cb8027059633f4597805900ae04346a840598596027c0528cfd165e304c3508059021933f62228cfc804f168c051809f014a009c087829f02b6067c6aa8b2f038e07143a6c2330479009e2d088f70b4a1d346a78d53087a009c22683c70a5a0f426a9c0a3013e029459781590d4204045bf823c9a9f10ec225852d1a0d1a8604f86a102b11d362d2874d1aa6065c6a74d55859e0f4a6a9c09f0d4235460f6815a8e9b067c0f6874c9a9f183c0bd4c13982632ec0ac4d4d8a3a001a64ec5b11939352e2948006994b14746524d438b6a2e360d68b8c99eb18a430f46a181461a82641c4611a8514fe2a08cf484e70a3c13943c18a7e0f025d4c4c717510f162bc83c48bc7151c64143378afa0cda1fac3110bc50ed620983f4858f0b1c1da46438c8628b252bc1a714ad2b465518ad1149111ce23984da9a93065c201463d8cfa18f2623c4610082311a506ca0d0426297a57dca2315f52cd62db8b3509cd1a963528d309a8f09142864d458432289a35cc4570622013c35c4a23944629ac10b8a1695f72b2c107ca45041e2a6a352c6a515f5288610c820d14410036028800c9a87116c22a8aa29a83115c22e84611615143e27a850e9a7f18e45a0832e95a3083c5684a238422288a69ec45d08a22a62118c2311a211ae601986b903952afe542820d157d34ee597815e9a7311740e546438b6e190a69bc11716d1201e14789288fff1ffc4034d338b6e34ca69ac1a5052234c23ffc2910ffd34ce25d8b3a993b28b42458642920b122c2744829993a241414888289a6316e415e4827851a0a44413442388462c2658484e4971b2e3453b4c9b823a09aa5a9c51f0acd2bf61498b7316a52bee2dc84e690fb0b2c1648322900706b40d28802900f21f41458806920b327448248f990660a2c47c490b90c20a2c48548cb8b66334464d469f91962bec34f835b06ae2bf2697c05103a534b608e817e963b064c53348c1817202dc46046b58d6a2c72695c1ad085134a611c82910f5d1f3611c828d0f9934260878b648fb3091468482b085e3014417847b7808601fa3d8c7b705221ec23dbc7b705161f6207ac0f507a130b60078c2c9a4f28d41888a428fff0a343ff4823851a208a692cae915e20c345714d23808200f452a4d21826e2ff2501cb0114060c3c5884d1f88c6135268ec479060106e60dc8a669a37007400c800f03b22cc402f4d19951227941888a98907b20f41488932925f0a444974d1784720a443714d1588de2aba40ac2911029344e04480870341344625682069a1f02440d04c4180fa3102686c1af021e0a7c5b3817b00ea01bc0b38169005607241314d0b848a2d0c684c1970505))) (q (q (ReplayFast.packedGroup 6 0x1cfc1c78c9d0e8d1b8e35c873b00f701ec00146b985920b3c1ebc529022e0f5a05ec2cb059a02f20d3c1a70dc60fc42948d06834f069c2fb862f052216d462f41a787e2069c294812705920b3c1488c95195d1a463878d7f0df5069e0d38017005204841ed83f100520b2463b84fc834f0fc433886e31a2e0fc433881a70bfa1d120d3c12705920b3c2d981a71196303c2858c948ce30b2416785291b1919962df8bc88cc706ac376464d898a131c3a3838f0e7d18961c58746877b04441de4623898e198a300c28d1a8513ce20a84130f3910ee00b807f00050fc66c5871c877b0b2416783d6857f264434f426f87221baa120c5bb0f4d08fe0d781770387065c0ad419d80fa21f205ec0bd06f5058605c80b70c9905560ce85ae8017021400180290592005c167800b02aa05841e941558a9205546c5416184c21a420aac00305920b3c2fe83d30512142c16582cf01fa09840aa87450dc616cc0d3892918861cd41f787408017090400582cd059e05845468a93152e03b427b83f1077a19c431281c282c302142a4823f0006112c21d802508920b24167826f0a5a0f4c3008219041a188c15f816109e62b1a15fc02508920b3456182bf17c20822311c2cd059e28fc0b08a388c0302142a4844b087614b411f8003004a112410c820d14822b24279c0d904122f845b5426f800600943c6811d043213cc1378a4089e7047415f84610692331215fc003004a0b3451c826f81b223620b0c04108c20582120c2c914f22b8c230804104dd021612082c9010a2b8c53c82cb057e34941d9432f980e1d12137c2c9059a0b3c5718aed15d60584577424183da000a0b0c349132a3182042c00b000609bc04281e509e50216137800b00060b2c0f880850c0a1a5c6348a89147a2a62042c2cb059e2ce40b0808504822c3a137c00304de079419781f1156913ce1678a63156211841208c6518cd002e00182c909e609bc00544f385920b3c57f82cb15ea000c1208623167a021400544318a7a0a021b6cb3901090cbe16482cb14c62aac61d8aae85b705ac15642bf83e2000a071c2cd059e2b6c56c83f115ad002e0f28aaa80070b2416580e319b2000c4fe8af50cca00cc2308c2a80070b2416580e314fa000c13682c90596038c2e9803909de33640de81e703de32f42258029057e0b34167845d001600cc1878af915fe2b8c55584a704de11c456982551a72181430084f30a4a2c1a005c2c90596038c66c845d13f21ca41b682da80070b2416580e30ba633640f38003065e29f4005836d13f10cbe16582c901c629f400182c90596038c2e98cd903ce117400589f913d61ca40428c510c25002e1648033061e2aac0428b390c0a34e2001c2c90596038c2e98cd903ce27f457a8aaf08c2199458a82cb059a2c3425382c915ea00d41678b0f197e000c50a863916722d045ce832f0862002c1de466585920b2c57a82cd161a038c1a58a7c81c7038c1d982cd0cca2a32334c245050209fc2d388de8ccb00e41678a93152e0fc43c0436d859a1c32071c2c913f20b2c57a804f059e2bfc4d7878f00720db4571829305420a7c0f781e314fe1d543c286e916062aac01981250a6616d40d286b90c6e0af4302862f0c8a2ce433485f70d5e19941778c75195e154405c8c3301c635aa1b6c28900721e2c14582910eaa0db43c2478b851200e4374815d021e1c121b6c53d06da1e2a3c7c0390e75173e29e85ce8f1b0b3c16483d28f0736143c14729806a01044f2468188b61a02386ca010696281a326c7291afe1e322f0cb5100d912a62d3859f0acd0db62de8b5280730b2c1648323004a112400b803906da081c2b68afa86db13bc22480170616009416482cd059e088c6bf81e7046a02ac1d58afb0d3e08243c98ab3080e1c343c78b1f07e22c6a01cc34705960b2419184ef0616009422484a303de079c1b68207007212a4271cabb04222c12254c30b188e00e2042c4711a5d00e616482cd059e2a4c53f8a8d152e279453583f1006a00e404284a91a7d0db61a3830b05920b2c111836d151229fc53189e5152200d462d803886db088c1c8834705960b24191848506160b346238af515c62be455589f900a22a440198613167219342f0860505da01b41b682911a721ea427187a495670b241658b1116022a5c5598a9118b631fa386c4bb16be1c326cec1a91b3a034c0588aa09b3b0cb4358872a9b3700942248d99840e207a212c1ab01a10e6e0d5839b0849365e08781769b2b04c46ca4b3583562cd26cac2cb059e0fa23c0c2cd059e1d9420387809b17112c21d82c9059e0f4c6c583d09b27167c1ff4d91898632226c7c5c7170d363608e83d69b1704742964d8987a20f4c294812090fb128c43e4d8782620fa26c2c1b71805360e2f486891aa12a2e29d8a8a9b0317042154c77859a0b3c63b4d7f89b20b2c16680c506f52b3e0cb819302f52a8616582cd099a0dea2c7cacf0b1e2a82567c20d04362b3a308c0c50c2135f60d7810f02f50a0e12282829af708dc103449d893a355a6a0c1af17e533c62918568985311f42a38c28992311f429d8c2892ff0d8c4bf4c838b7a15aa61ec437187931b62d585a30ad52a0e6a08c83150a1144541454b9532152c54e4b25964a2c8a5eec47d0a760c2216bc03f05ad234e22a846f11a50ece23083b2939304c44d2c53b07d5) (ReplayFast.packedGroup 6 0x2ac34f80e2803f032400f801700520c2c001807f007206741c08160833b0a243bb87170e8e18041f8416180f60324014830b0016007c00b82cf00c201fc4e481e5046e0a746ce85e90d121d2c3cf872d0eba238c3cb40e383521e440b086c10e9501ee06480290616002c00f80170006361403f4039804a005c01c80c900f617f405380e30192009400b80a708921a44111820715f5038e01480c909ba0dac18582c9059a02f61b483a880f7137401480c906160eb46bf823c807300e403cc085001601e46c286c480f3002c2de81b8807300e436d808500f21bd201cc4dd035a00e411a85b9001616f40128449040e01ec40f85770dfa147c2c3407b835a00a4042800b059e1b9c39287391392329c3b780bd0c461daa01cc025089200e43698d990d9100e66bf8029010a002c16786c50dae1b6c36e89c91aa628b436c86cf0d7e2e92014c01f002e00e4071807b0052021401283950dd60e2437783a10dee130c1cf86f5035a34ca071c039010a1ba403cc079000500e604280390dd2000c030800b0f061b540d485bb08520904344877f0bd235fc19687268073002c0ce8039010a038c37a8061010a1b140d5826f06fa0e4c37786f70b6e0902137c029003e00941648017059a1bac055869e81c7002c014801f004a005c001819d057e09ba042c00303ca07c407182890016112c014808508620a0c12b4085889600a412c800b0a920b24165808515a629d456e8c3b15a90a0e00581f1193d090605c8bca84630c4c56040e385120b34167840705161ae4118875b0e6a090436782830e420acc3ae85bb065e038c3a4836f96660cb2197c00b064f128c64f42b384620a2414586b9059e0b34203875b0e6a090414182b3073a08f2159c241003e04fc21d42839afe1d5c14182370ebd0a0e367800b0b72130c141875d0e921a2434984e9090a327a141c6cf098616e420981a500162a2c3ac8127071e19e406982e70bca1d5432f85d7065e0dbc29783f90c05090614582310e6a1ae411a8721048208ec3af42418ce21d5c0d2800b04821d74545839f0eb21d540938b4f0cc219d43768cfa848316e42638b3b145a1a0c5a4821511e508c6118824105061bf40d3875085071b3411a873f05960b3c1f78741059a101c3a186cd034a1c7c14187450b76188c39d839508521cf4341865f064d0a0e36687510016171420c8449088615dc4f683a309b50906144800b048a10c40ea8283032e00942248207055908c600586b9034a04fc144823104821b8c1b580c9001614f416582cf07de007c00b8741046e1d1c1de85b905661a8c2748485097a018403f80d3065e17a43a286890e9112f60ea81f48567002c34586291aa22d3c3a2832f0e75090611882890566002c1228431039a14f468584bd048213cc3a48683169228ec39944f3801614f468587a6897b002c29e8cfa865f171454042b380161c7c15985b90b9e1d1a159c00b0dfa0cbc479861f0d160aca197c1f7103e1d42159c749065d08c635c82890dc20b3c166840705960fbc27981a504621c7c3a0873f024e189415981630bae1a0c2f286f28567189400582b3033e19340e684bc8c4b16ec2dc86250e8912f625e86fb0c3d12f611281f716c21d42159c2cb059a0dec25e85a90dfe187c11381f705651bfe55087470b721bee34585eb0de734ac196874500d20e1439d42318016009416582cd050609140cb819f08621bcc118837a8de7002c29e8d0b0f351b860058d7f0de51ae6145828900161ae46bf86e101721d5c379c6e30e7d1b8614586b90dc208d436746ed801614bc29d8cd70eb11b8614586b90512002c37086e3848a075421846e185161ae411a86cc8d730a2400586b90a7a1b8c3708d0b0e3e02ec39f81a70df91b8e058800b004a112416582cd016e02e438f872b0506091437146e18d720a2437046e3832e0dec2d48b988dc3002c01287330ea21b8405d8283048a1e6c0cb8431017a08c62d4823105691ae63908735016e02ec36787570ce302f465387608c9b14f41424601804a11246518d4703aa081a2f0c0350bc11116299828d0aa10fc60b5844b00522f846be825487af15dc67b43bd8e8e130c39f4267834a34c20daca211419069e6bf8d9a8017002c1f882390ce21c62005c00b1b2a0f5c1de81a707e206d436c87410ce2099a0dac601034e002c6ca81b5053201e422281110e2118060d383d7077a002c6ca86010eb1038e3aa80690d9d002e001806105960b3c32683ef07ae0ef42d983f118ee0b241e983d1141614a400580e31a2e1bcc5db875a8c9b069c1f882c9059e0f442948740857f0d1c01282c9059a0afa1ebc3f11b0200a41648017059e17f46c443bd87e21c4c3388744871f018400141a787e2069c6c083d7071e00941648017059a1bb41de80a706d10ef61f881a70d7216cc32686e30e921a1c35783bd0a16305424587390cca1d1a376c38f034e009400b80ab0dda04440bf46ed87e2069c35c86fc84cf16cc3a4868f0c6a14a408b8a77051a0a241338703048a1bfa371c38f07e2069c35c86cc8c9b0e3c1f8864d0daa1a9c347863514ee1d9414685770e0a1cec67b87548c9b069c03e8002871f0e3c1f881a71b020f5e16482cf07ae1d121c7c1a707e216cc35c86e31a561a1c35786fd071e0ef438f850b182a122c11b8746871f06b42d9864d0c46)) (q (ReplayFast.packedGroup 6 0x282457b89fb061a27fa118c9e30dae08c44f746d7861a0c3c4f8469581321efa042c08b010a080a077c0ef0d3d0fd61fa8694833306640ca817a8dab012c1b38ccc8d1b010c3db8bc105061a322e6c3670b991b4e406829111751b4633080aa893f19a443f447b893e170c5ae85cf03c311ec0f046cf88320682366c0f300551b2e3658a1d08a2286a365c45708ba2922364c0af0b091b1e6c283ac8d8b0a0c4d0441f883e0ffa252c64d050a11d425244078876101a360c50304a9101620f84048d7f1ab4275869882a3086c089c21914890436024814b02a2198408680a902e617fa081c1030226043a086c0a30cc2012408680a88d73168453346b78262056a35ac10f04651a860b981a08d3b04e408d8cb8812302440d04691854a05721d1c29307450d061a0833f095e100a248c53b0ad50db61b6849088930db4224424786da091a346c36d1a8119e61b68d0e85770db415d40d786da035a338c36d196119861b68d128a030db428044f986da13e2329c36d17cd191e1b689ec8a070db4281462586da2fca1b8c36d06e10cbe1b6832e8bff0db42ff462386da1a3223dc36d08f517461b685d08c3f0db4536461d86da191a078c36d01e100261b680088b5f0db42d741a186da0682307c5291935101e20385668c030db40b98cd28bf30db42488304896712cc049836306811646453889e8b0f0a445c64581801e23aa2bcc31307650db64ce821b139904861b68604808b01140904535892a09c2291cc6908c22ec4673451f846e219228ac00f18a9143628e8b7089e714d467744db8a46145413844d18b8e10aa25ec53b0acd070e0d78b910222070a24bc3bf07d1124602d8cb68903125c248827088ff06bc5b48176858f0b1c622447983120522227ca6703262ef2225c1a300d229a4350444988f22412221cb45152110f60f382328007000c6b9443b8006358a218c0030c1d10a60018580883f000c2bc41198006046220cc00311cd101e0018b36820f000c08343f980062eaa1f9c003145d0fc60018d3a87df000c57e43bd8006346a1d1c0031a410e860018d0c872b000c268438f80062ff2086c00302190416001810486e3000c539436f800628c2197c003115d0cb60018b768597000c23f40af800602ba164c00316610a0e0018b2e8273000c09c402b800600aa138c003089d091e00185d10962358a0e2c1c9038a0a5c21841558336055202ec05d090101662d88058842715d42c2420f835a2a1a0dac5bb1a55069e0d687b4833b04cc123413b862a25fa087c003044600745bf40c98b6a1642051c01d021e131406482c90392071c141850d038a067405183991822288c0da877302da0e0c1ca84110b6e1dc43b4876309ce02ec351869d0c522d245ed8b4f11e61db410682130276283c50c875307e609c420f419d821e03240e481c7050614343b384bb01ba083c165410f8392071c141850d0eea08ec064c1c9038e0a0c28680c90ef2067439b40c98392071c141850d01921b940878736819316d414881c9038e0a0c28686d101921d4c0e481c7050614340e2813b0eda0b2439b86b50a16069a064c1c9038e0a0c28686d103460a3c15e862f01921cda173c09909761ada0cec2830392147c1508264821f0b240e4810f03390b362e08b3e8597071c6a28a70859307240e382830a1a1c02141c1c9038e1dec16d871a833b0a7c131401d850600740ce82cb0ee50a0e0ce823505050ad60988c12856714742b442838566067414182cb0da10a0e0d68a2d0d1216dc0ce8a8705120b2c14186930bd2071426186b109d2018424281f48567067411b82cb0ee90a0e141876884df02e45c74181835234c200ec26f033a00746018195056618742d481810ef5007615a801d05961dec16482cd0c3a0b3e2d4858a859b07240e2819f17c60a1a15ac1c9038a071c2158d810b3e168c1198199056a1dea00ec3970722007400a8c25087a0b3415342b38392071c0c8819505660ad2166c2cb1a961dea165c1c9038e0ab41578199056716a430e426f833a09bc11b82b2859307240e281c70b42168c14382bf833e08ca159c23513ce0afc16485fd0d8e026425d81c705650b262e08b870e290afe3d581c709761b7c04c82b3944e083450e426f84de1c22141c0c509b21872137c5fd0f2909a62d18b8684830e0411e419d8e46067439841a7823a09a20cec1c9038e14320bcc4d3046505860d98178828f0b9c32f867306e2166466b40e386de1d2a064c533024a17dc31386af028e09cc2a880fd17fd021615882ad00ff12c4646407b811a2e7a03ccb9318522e6a01cc539090500962e588d6801b11c4006401780d22e3a005c1a50bf232ba001c003002e002c2a482c9059607c40f68024805329e43298af2804b29e45718ae918762bc200fc5c3185d005e00f80170efa1c743a8816b1af9007e00b80850df1005e00f8079003e00e40058029010a0b3c00b80250d8a1b7436d89c9070206b42dd86d90dae188c11b86ca804b00e4042802504761bda012c23b00160b3c4e48017070600e401487a30f3208d43d081ad0b76188c3974017803e00e4014808500160b3c00b86f70f461b744e48235035a16ec3d0872f0c461e6438b81a70eed005e00f823b010a009400b86c501561b2436686d302d606bc6cb401f804a0b2400b82cd019201ec0018061003e) (ReplayFast.packedGroup 6 0x2e435881470bc91a9635286330bd618a466d80d0862f0c5c63c480d901a2ca240ac28b11910b3e2d182ce901b20346798b04901f2ccc067480d86ae0d54522480986aa148a227c3bf089e299c2d38cec818f014c063446d88da345458947fd948e0da23f2c1f715f506b60d681a5103512c6051811a840f081c10184b1199d09f6258820683c316bc13e81e08f6b1664502446588ca0b8a3d9c34f15f11eae6b782e28f471e8c59347a99ae2254a236c46d08e22ad23d3c449060d1e960408a348f472a7c1088acc83a300b40e846fb86aa1bea19cc33906d114362868c0a850714346524105850604140ad445188a22a8c22c8aa488a3115c2298451154d1e8606e81128e4f122c68e41d183a209c233ccad10cf21c9c56846c18d8208dc52685770e321c823b9c6e70ee51b06360839d05121e82360c75707260f0e0568112827300841e18138856f0adc36047a1971a23c2368c0ad00921b422a2c5cb0fa50aee2a282ba8c03180447847838822105420b89568d7f1afc1e947678b421e0a300c8e1081223b22c8c59111510a5e3b38238838b071414b419b8336180239dc3190e7507fe05f81fe8497031412546cd83921b321a0c34706811a36051868c852f14f414b46018322180215fc31707d909261248541050a0dbc15f479f951e067c5f6479d8022322a08dc11b021200aa283cc9719f109460798cd50a0e09423cdcc57015a207c12c479983aa08f23cbc1d50bc51e163c2823880e301c4015479580fa2ee23c9c3ab0f230c5c1bd478f850209fc3c6c5a116391e2e0ed82848f0b0a44404476785221ff2143c1e3050d16ce18a89d88b1b004c63d41bf810206fa2a8caf515222aaa207c533024a163215bc2b704a10f1e33f840e81eb0f4407a83c685730ef415c42ab82ea1d9a07ac0f507b1093e2a0824f19d22d0a13cc5b30aa1055613c827b055605540d047838b46120a283c50717e10aae0d082ab01ed099e68e826681ab16842d385ab01a91e0617a83aa81f303e412a477f82222d92157c2450a86169c157477d84720a4440c46d182ea1b4236bc879051a2242282c6d7043a14122a6c5b319a216cc2a645f986da06842fc80c100551dee2a08b9a8123023c04847798ef208e2081c10304651de614688c68eef029404f82828eeb198446c477381e619c234ac69511091dc611d8c07015908c636b8231042214122b2c50d0ac901ee1b2807a8e53210414588fc865b14e419647258e4a1ca237ec8150471110e04386fc85db110c176471598421c54654476f8fca0a443d9476d93320da23aeca2b0eb91dae24186e68ed308e4148881a8ecf04240b9836d00551d9627781f48ec70b3427e476198a633e23afc5170a4e09c23aecae715ca0d6c51440e380d2038a246c5c7047612322c1c4b10b0514de26c83aa848f071c123432d8b4e14dc19646c3832a1b0a0ffc1ff04651d6e2a0828489b7136426d4301860e0064180474186962c62390c74104361c823a0c74115351d665918c71140d136e0628232860308ec18083070702136a3abc11d07b102ae1b280aa8eab1504140475381ba1b523a8c36701ba0eba256c4ad096217423a5c04901ba047421647478a520f6237ac11f0de91d1665580b9178d1d0e1178d108e83085453544279612109a39ec4ef19011c8e29d8c8081ef03dc12b41138226087c391473588ae11bc480472b8a4a0f6207bc0f70e69132e2658482895f17146bb42538e7a10ea07cc0f901ee1cac12944ab895612ba39fc29104711cf625884ad0abd1cee1b98c39199115ee5ea8b02888b169c2cf856287f315041fc40d7810e035a21ec5b50889092e26c843c83a315ec125407780ee01cc051802a837f06fc0e840d78032035a1c7cb73071d0cb6051832c87f32dcc1fc473992720a44420473785220a34415473581f20682125c24b055d04e609c83ea865b0cb438047338a76320a06ac0d50b5d1cc62df858a8143026c050802a8e5f0a245c6472d8a3a1bfe65285a714991bae2bb8a4c8993132c26442b985720b2401581a101f20a1a2a1c2450dd504d609a86fe85ef150c17b472b856e06820e7c21b039d1ca639489e88e3b1c74532471f84361c7a394c20d13e51c9e108821d14491c9610d821513b91c8e0a88a168e430834565471f842a297a38ec20d15511c6e141802b0012056a38cc4b104090b0e2e588dc801b0b0c0064715896216ba089c113153516b62e185630b5a1c5238bc46705c519e650d821714dd04f6101813d0cf11c562e185631aae169c329471393ca08744eb466f95e619bc53c4711840a080c21f8d048e1f1c3c41f828d10491c3e145829111f51c3649788388e0b209c424470387c60f4a380c4b504e11bfe1e183e88dfb02341bd46fb86922c6a37cc54707451bde2bd857f00051b9e15b85af0c3e1b9a37ac10b00551bce58b8b228993132421d8cfe827b006409e44db801e02aa1a0c3410d3d0a5e14b84db0ac91bbe5038b0506262c8a323c5bd0c8d1bb66268cf88dd70a545d046e9853e040a373c57b04e1035606a854304e10bde17b84828dcb323c03646e39a4e275a370c449060915062a2854104e112be25785ae8dbf295c66e455f8ab6157c2d746dd953229fc1868a888db7279454c831314fd04f6010813c820706540cf810302ad1b66459828b101d17ce2f980fe8daf)))) (q (q (q (ReplayFast.packedGroup 6 0x54c33040df882e1054521403f81be00fc01a89cf02fa271206fc45f136500fe06f803b007e25f44d989b112de042421889ac82130d3c33d407b80aa014c226403f8816037c05185a513a225dc01f898d133e010410989bb011a01ec0b9817502120cba01fc9d101be00fc1098431137516964cd89cf008205f60be89ca881700ec205804112f5037e2d280dd0076037a2d2c03b0b4a194222fc21b132505f622f817c8b4b00d42d2465181ba25f22d2c0dd0817273c22f803b130a260c0bec35502fa102a22cc035007e25b2109c3290ca2338201dc213139e272c01d845906b2285431f867f0b490d0e10b89a88427272c39d838904260d8c33e421393961cec336867d138a272c20a835b043a085c4c783430e82084c37d467d843a265a336c9cb139e26fc6ac866d0cfa169636785a48eb32fdc2d0844e8e9f0fa43c683e68e830efc4a4473b8486272a37dc413082a10446b0894284870d4c20b82430cae19fc20585a5843a267a178c417082a0bc21a8c081082e104c1a88a7b0b491b3e1ad840a871326cc10e899285cf105420886b707120e1c1c282e7077e250a35bc417082610546af893a8cdf0c2c174804f13860c844b940df81be25aa2d2c41308220d44206457194960ba2286c30d05d10b9e2cd8413030a06342ca841112961fdc173896286970d9439d42eb8076116c637404f882e1054027830f05d50ca61a583288863010c05543f98086036c05543f38df61ecc582415b8e822c020a2c0690e9e2ed40a24071822201c20acc1a90b4904b6051807500de1b3a013c10503da009a095c0a306f2015c367410582222b3c0ac4027804e1e8405181af170e044435b81c30b3e168c0ae815b008604b4095810508622e5c27e831f104a1eac221414980d2068c34386890bee17a40a481890e9d0b861f985ae8467142c5b841e183b6076405781e0840b2f8c241859c83bf1d6410e8d1883af0e5c6c0800705c20e642e081d714ce064c0ca80a30b160b3c2b985770ae202bc1198209040a0084294851d054e19c40ef8c048467028c11e836f16f1075e00382e1014617041198be30b160b3c2b98577015e1c6465482090022143429481d707f2204c33742338f9a17041cc823d0ffa16a4119819514cd1ff62e0858a8f9b0b841cc80a30b8208f40eb859c89c7135c11e43f987f20a04010867089af135c2714247847a0a4c3cf41838306091a1f8c18307e103560c180d48f4f060c3d340f9830603e20f0c18303c1094e0c182528ee7060c3b9413d830604f2155c183055517e60c185f881ef060c07b44ad830612b2255c18309551b860c186e08abf060c2af447b830611ea1b6c18306d911260c184488ce3060c338466183061982280c1830a0113e60c184f88ca7060c329432f83060cba311c1830c4517460c185d081e3060c0784009830600222d7c1830b5d06860c181a08f6b2ef41df8d488edb30743b6477599521ff23a7c1a3177510760d2841c8d4b06a426180b90d4a0602389c713140d1c6e64e848b0f6915ae1498796880f15ac24c84068123060c048871a8d9f060c0d786ce8def30c43048b808c07012c666454b8a4a326a1c1c0a30a7a180a154c2a90e3109061c182408a6f152c53c44cf899e14da368c875195d1a86037807500551a463d087cc8beb17d455f463d874a1b041d5461d8626234a1a2c36906fa0d122ffc21b14a117d610d8a128b3b02bc2c5456189da0eba011c0230b39066e0c1819a89a7060c3684139802604e2086c1830219035e0c180d686e3060c1b8427d84fa1d3a19ec1830c39084e2e0821284f716ac13d40c181820cf20ffc4d303fd14d602480a7089b05d40c186a084930724124424f889a093a155c0490555140e0c187748953126c29a437786ee08f2239c5b50b7624ca214c1ab175a18f211fcc1b084907ce5ae8c6d096905ee54a842882cf010c6ad40ab811a02aa07fc03f01fe17d450a4071835e028c0bd817f16ae02240b3804300e1053e0d7811108e607cc08886910222140c0a784a9029e08fa281c473022206bc3d080a30ac2056c0ae8bf500861ddc66686f717e111ce08881af054a056c0ae8b5d047f2fc411f87a10146010c3bb8ccc87e3028c19783f0855b1e84361808f018d09460b5825105590dde11581f4848f13bc256824706ee08bc23940f98a0603e22cec27106de07fa13dc5a104f60ada299c5b9051a14cc2ce818081ab03541f341fb804200440fd86b48a0f1e8428341018f42040464b419b8b02014c007819b02ea17fa415c37306451d063a08b208e0302bc38045538aa6337a31ec1a701a1163e62b825689c7075c119434993a6138c2c7820d04360d245624585882a104c4a045658b0a15942b98571000512c61a1837f068905f631e8a1482d305f40b484b0850f0a1c153482798060eb20aac1ab165503e60aa80f88d8308ec360482594ce171c1d4481b874a363c1d447d983e205721e5c3cb094312841914225855e19a40fb81cd0449180e33487d90afe076c2cf81c58dee07122f9c293151d0fde344818916f906e62cc8642831f13d407385f282cb0694298829118b903ae2e281b881070a442d88531098a02dc0d18127082a34d45e8862f0c6618ac2fb8675031e180c0a48c0101060fdc075806300ca0592133c29104cd20660d180690b6a0a445968b8e828f) (ReplayFast.packedGroup 6 0x1afa0b0cd4b0d5a0f4a08dc23d059e13fc0e4881f190a066426b870080272f8c2fe84ff0392046c40f8bc9199a004c024823d159e08ac0fe82711a96095454781ef0ece1e041d7411b97c613fc6428acf0236022c6668203002608ac12c8bd904ba0a1208dc2cf17c613fc08d858e82b702dc214411b89fe091c3cd409b87c60f9417c83d30236026c269414586da2f72086c223003a0dba084c22f0d55037e5b38acf033204b2001c0030a65036e001859281ab000c2eb40c18b7a1592027c05514c1011628e804f0b9a07b4022404f8a3a13ec2d485c30ab608ec0518393015a315c0f683230daa011c13b876b0ce1011e16d88d4808b174c46d403f87e6056a01dc23b011614544c88c870ec9001623184f904e1000e4e58005000611dc01d803f0306266c10889a6807f001401f8002800b00144da4003809e000c4e385791335000e4ba804f1336000c32d860d18d1000e0018005136a011c022404f807626bc2338005000626d400b89ae808f02341a5403f807613bc00a4017862a173200ac46308ee3162005c05b003601240b981750bf100160058005007626fc1e6898a80170054005803f138d005600a89ae801700544d78003002e0d9400586490caa01164e583291371002e242804f05e2002a00bc9cb03e2121400a89af002e001422d804706aa011416986390c8a0b9c3374047802e0014023845905b218e4322804f12ed011e01d83cd1381011600180950b36105c0c2818d0b2a1044492891f07160e3449387e3174e13a200bc015135e0c3c4ba4015807600141e489be800b000c01d83b1000a119c1e783670b9a262c61f830b01be25d2002c9af000a18e43228014800b104c20a8017157204241dc83b7000a10bc16c8a1506160c3c1a380030076262c4ba89ab01b6012419e825f021a066c36640178cd6287c00ac04f05e21434005c975134607ac4e34003808a000c09d800b008a000c0b0801506fe105c20a88a0800701144e582430962000c4c082c10c7e19fc1ac8413082210341a140159302000c4e58359008a005c1c5838d0029005e005800305a21adc1e940159302000c00a89cb06b2011412183a906e6005c4c0800313960d64022800b082a16140b08896802f104c0c68595182e276409d8923108a23fc3f6828b002d00561218045082e10541c2839d0722005435b8145127501162098411008a011c452404580060b4406a80c1008903562088015008e2262060c33306d1011e005817e808b104c208841712b21e0c005800305a20efc1e9400b8182002c022803b082a10441e6804707fe10042d38197177a2f944a140c18016011401d84130822011c5f2894a801700ec20b8413082a002c06080d5079a25545ad81358b4210aa06ac00b008a00ec1e68d93085503063d0804501fa00ec1c2837f01820f3402380d48183002c01381b700760f3417486b916b5002e02280fd0076104c1e6804701820e2c1c2837f071a03544228585129a1824005828b11fd035620a83ff0276167c49081350fd50306022803b008e0f3420b8415018204ec06a893a818301140238417082624f401d804517c9011e0018981069a0d5c4dd4045802a03f401d850b082606142ca8411079a01140238609028a03041b98d651b0e0f9c1f485a7032e100c4818965100e2152060c01500760f3402280fd008e051420b841308220302005c18b0015051620b84130e9e0dcc09d893d12b60e441cc892d0fe60514533842b032621344d2881912b905162cd8417082606342d085c516b62574225884c8277113c2d0830c808f105c20a804701aa24ec2c28385071a24843f581350b3e33042be4135882a06140c5818d0856051442140d586fe105420b841312aa303448a404788261054208878312860ccc4b04045802a10542088045008e03543c18333128503562e3813a808b005420b8413008a0e5c1c585c7089e24f2022c411082e01141c0803b079a104c060c959181a245a022c0a300760f3400a800305a2105c2098411127e252c1ba837301820e1c19d8d87092e035409a869d124a118c29580450ba504ee20b841507162e1c4504047882e104c20a841112c20e2c4aa4015800626041ac835713a1000e4c082e300060d1c01d83cf06c60f24023834f043a0052023c413082226ec4c48abd136d005619586570baa261c1a88ab91381000e00182e30426260401d84670616011c4ba89c5138e0d4418889b9027626d2001c03b05c6084c185824306c6119400a82670aba156428984ab0005099e109830b05c62604121836308ca005401d8467079207c424283cf09de04ec0f78d6d01aa057413389c506b6272a133c415128a251c1338842848726041a782430cf90d3e4e8835113790c362cf87b485d3104c20a88a282c305b40b0421384260b8e1c4898084270ba40bf821305ba0c32109c03b08ce30fc1718315063a0f241a7896d12e225cc61b8212869f262c4da80df81be192c65689be85c700ec23382e30792005401d8467082e104c20a8411110e2234444888b0eb20bec09d841e861b105c208888706fe2232174c98107120f3c01d421385d2037c4bc410989ee03b41dd403f861a15c4354403b8076260401f83670426272c4e2810913720d3c6ae8974869f00fc09d89b5082e31cc327860d186a266a109c03f0cb2271a0bec0a9029a)) (q (ReplayFast.packedGroup 6 0x5642538081005e0032022c0eb0b6a00f40018897034a049c0b282bd0da2142c31780fd0cea30041d883d4807b0a24075828d052221ec400886d007a22640548885008a226c01e84d11131011601e88990f421f0409780eb008a219409a8a8e808b02dc11481cd0cd2220201ec7a10f8200f444d8d5111021a0c33482af169207540fb862110c900f607587a10f8216d411b8865016e1d24341888116920892001c0eb00060a4401e8800800703ac0018d431131000e0758003110a0114400809b047620643e0409b81d6011440082910b6a069415e8003110a1c9c44d400381d6000c44c809b0b0e2002001c39d0f42026c3d680eb0b6a200414882bd0c621a4c31986290f820e1444a80b907b61c1c385889b01e2130c5fd8b950c7632ac0ac84a7090e122417282ef010227643248a1f10f61954219856f000503ae0758289028903ae07a880101d603e443d828b171903e644e8881070621b207ac0eb01ea1e8421080f9075d051607a889b01d61e8410787c081eb03ac39784ef01ea227207ccc4110d903ae44e889901f203aa09cc23b0f820e2c0a3889481f33614400823b0f820e74442806903460e2c44a86b10bce17dc400823b0f822214034841d0b9e21ea078c7c1113616e4137889481d7227444c80eb113a226407c889d11361f040788885094603d664f886c81e316e46c288010b8a1c2444f80f501e221945f7887b095e14f424984990ace02bc0c140f59b0a20042dc829b01e903e6150886c81eb2fbc43d40f19b0a200403485b9016e17b45c78485051612bc43d40a9851a1f5443d403d851200f4078889c807b14ec39e803c813701f4054889d139200f424e83cd013502a605480f1851a21ec43685470a862202054c5b50a921e843e081a9057a18cc31480f105ca0bcc05488951956226a078c5b50f421f040d482bd0c661a2c31786af008a22640988d8711ee125c078889b1712164407a848506460f245b840f58a5e08cc2a740f19b0e0f2c04dc39d113205745ab82890b960a241ce8b7b02621c245e68591013614740548d8707921282054c89d0b6a1e843e081a9057a18cc31482e505e622545d4851e813716fc360804785be1b22022cd81113d00f644d8d85054a22643d087c1056a0b9401e88950e1214ec440889f0b7a15dc17084bc807b02e46558b470cce121431a818105121ccc44f403b8fca23ca01cc2e50c21006e40786a6801708dc277801b0476002c28a847b03ea006c11d84ef0016173c6408539007615a405181670135002e0f680390542173c277801b0016170c11d8323009600f466680ad18ae0adc0228007008d01162af8467008900f605184c8807300e400d8771074900e615085cf046e006c00585c30476133422180ad18ae0adc1038720805b336401e89da8037006c150802c8037006c078402d89da13bc054800b0abe1484022401b803607a4016401b83da0d9c0058381072613bc05484ed003600e41b280a30135006e2e1823b0116061411b8d7b018e1db413e868d0c3e053c00d853b00a613f2078c02d0ec902a61b3836509de13b423482370b86158c6ab832d011609f41e8850101e9026e0f9843a805b13bc27684f1047608dc2b4851d08f614940518019003607640ee8b59056e10ec103802d11a902262da8158803f08ec1c980ad046e0c541c9838709e2007c04480a30e423074646809b0c3d022611d8515061210fc6bd8720803f022c390400b847604e40c6804900160e1c07c8c2d18a602a45ee80870112007c6aa826101e103e6005838702720634051817502e6051400f8d550992012413085c302ea05f40cf851d047603e20bec23b09a5002e27785c3047604e40c6800b0092158c640851d04c205f40ba8c070ac20e941bc80f9999a03e4023400b814614e40c5800b1859063609c84ef031a066c2e68c19086a355c180419b831a170c2768139047614540c5819b0b121c54390419b89de170c0c6823b027214540c585630a421494056881b18ae1cb427680a311aa13f417d86e6831b13bc2e18387031a2e040f18490831b063418a839d070e0c6409c823b01461d94108863c831b170c224823700fe1c8209cc18d0a4a0d9c1c083930a3a0d9409c801b003208ec051819b16b20aac27e84eb11a9066e1c9819b0702028c09c82ff0423094c39041398b86028c0c58c79060a0c0c2b1851d0a4a21dc052809f0271066e1c9838113c21d9418d819a831b0e4c1c0818c83d713b42d7419b990232443b2418d89de16b20c5c5a70a761e9a09cc47d05fe04e401540539996013c53080530a69035606a862a82fb01240be8760830b022c5e041838a3614441b7864682c3092c523861081ef1c7c38e40e18576008a009c527002616fc07080f6823704b468440f7979232140bf40e1802616fc5e480e11a96307a070c0130b7e2f246428199159e13fc0e48be30b3a11ac311873109ba147428583ef01ee095c0d780e10f160a240f6823703de1c6462b836707260d1c08d8a830e4a17d418981cf01fe297208dca83105a1c942fa890f006a0b6463e863f0f46154c1e340138226004c1b38013047a029404f8be303920d9408d822d045605840ba8a0b01e605cc19782ab05710586009823d06ca046c11582cf09fe07240b081fd04e217f427f852903060eb430882fb0d7d060e0e484a905ee) (ReplayFast.packedGroup 6 0x1e3c297811d1156200c2a6891a8103118c0f7800501d6079c00a831d00561acc24a8081005b080435980a301da19a40b8818d0e9620341a28704805700140f7846301d6079c35980a301da005401585190cd212a43ff857f1a5a2fc406e81fd184500ae23181ef000a03ac35980a309de079c0768015063a098c1e980fb0a12178c34c88831a5a2b3c6b4816d01ba1d6c21f833702960eaa00ac0ef03de1acc07584ef000a07c400a802b0e1e336410d8a7c805700ac0f786b301d613bc2318c4f08d600140f8801503ce09b42528acf021200b437e410984da14a4449802d805a336453e8d390c0a2ce4501880913f22e74555402b83de1acc07584ef08c6313c23a800503ce142c242802b0a52204c0b28281190a2f7c11c81ad0ed206e42a6402b83de1acc07584ef08c603e4051800503ce00ac100811d0eaa1ffa050c0a115f503b664c8c3d03bd03ae277855d0f42028c0f785590926101c07684a3184603ac1258195104d03b624985590aba07bc0e384ad080d02f60628790800b07bc3ec81f101da13bc08480a3000a02f43d086c6817b16a42318146800b13bc00281e703de1e840888b6b01790426076846309de079c08880050f422dac0f784d503e202f6361874c800b13bc0f78463000a03b423b8c4f03e205742ac855d0f42028c21581f3075d00160f787d901da07bc00284ef017a16ac6058d1e817b03b400281e7014607bc23181090ef6282c05e410981f215cc2e840bd800a07c427781ef16aa03b43d08d8102c100160f881ef16aa03b427781e703d20a7400285a914160ac40848afa800b07bc0f8815d09de07a4249855d079e1b0c3d080a3000a0dec05e416196860ebc1d68161048107a608b802a81db07a41e787a10146118c076849503de07c436184ef03f607a41e681111b02145c3af82cf083603ac5b58b6d068a1e4a0fdc1ef06422d52076c1e90946118c08881ef01da080408b81fa8403097c64c41fb8a5a21a427d82b083e710ec2558be483d307bc190815c83bf1d5440941dd8eba000a0edcbe30c4505260a489de83b3126467841d1835633741fb86de81e70214079850682ff147427786fe812703f404a817e811f023c049837a830b03640c241c5815a145401387b683370d941bd4167810a2daa0a9c58712690536334824519ee076c16a857f03890466147840e81e71e840a9814d0a0500fe0b3803e810b078c0f6804901ba028c0b9817503ba02145338d8f0b4608f40b7811d02220a9c1648118810b05cc0e8823709e213b4390808b1af6021421f843704b603cc13d819a83a307bc06e80a302e605d411e81d909b60eac0e8809f055507760f780dd02e605d4603800b05360a8411e828303b2094446a41d9809202ac0458009045a1d0c1b6837b03a30eac1d683670645046608c81a08393007c25041b1964a1aca09bc137071d003600688290f62067e2dd815a82370a7c08d4035806a18720c5c447031505be008816e81e316e4078419b83921dca0c6c0a303a1062e21c824e8307091413f41558d4e2ccc0aa417d845e08242b985ae82f7212c00185fd005e2e344234179843614da0bbc23b0226180c390416f8042022c35a41698e7e2082080c09f0d8a06bc0b9810107e101ee021818500f600220b2c73f1039057e40a8816829705ec27e404f8296013a0a4c21b13ed051e28983950ba105160a48748805711045c2400981462dac045817302ea1b340158085045a002209dc5ff14b904e61d683af066a0dea09ac02103f6095a094cb4b036635a45a68176808f011c0948bbf03262dbc05185c10a521b245b882bf19c904a61c88bbf03262dbc1cf80a3073a36042fe813b070a1e742c0833f025204d429383cd0ebe02bc3a783eb06320c5c2d584b50a3a0a9c1bb4135977e064c5b780a30b820e143648b7105be0fb418b8468825317f46c08581177e064c5b780a30b820e144ec86090b660c5c1e684690d91011e5df819316de028c0238527015e1ff2023c0a30b82011c1ec40f9887e10dc62740f58f420eba078c5b512d103be32c811281db01f45aa40eb847a079c0bc40c197020f8c37b409d88560a9a040c08111f1021e04e808b010e138a054cc97085a1ad2050c34701dd023604683670097012c2b640058ab212ac002409b910621dc0b78b8304e208045e740818522208a02cc291123900be017851d0512011605180c0807b077c371402f807a00bc1448059047a0b3c5f181370089016605185bf0b16001c5f1857300261d7c0ed8280808b2a3c3cf8193033e27541b88ace807b00bc144803d17c604da01ec1b117d6028c050816902fd00be144860f1025003640586d8800700f40018b8d1131000e00188970f421f040d4800d073a221402c8061008a00bc43d4045808a200401e82990d65016607585b5007a000c44b8531008a20043d087c103520af431786af001a0e7444285550cea06dc02c831117460f7c43d81230532057a02cc0451002003401e87a10f8206a402c887b053227d202cc003112e0e74442802f825204e2006c03d01d616d402288010f421f040d482bd0c5e1abc00188971136016444287d510f6000c44b803d01d616d43d087c103520af4317862711de09d4357889b00b2221431886930c6618a433a853118ba15545d184f309ea114c0768385112a03c405c8b8b17f6))) (q (q (ReplayFast.packedGroup 6 0x4140bd80f9171a000c017804f01c622fa07cc0f912a2353440c894e80a707b402941db9a9a21da0eac1d509de086c54c41d589de2c8a0e9c3530f4906ee0ea864c835b14c42fd818903a1028e14d80a28203029408040bd89b202f20ccc1d5037504b612481ac822313c40f5410582220664567812d020907466c18424839f122c21141c788fe00ba0d0c155034105f60be8202838b0a5405341bf859e06fa045c7a10115059e3d0816680131e84004401d8f4200720a6c7a10785028e051814c8203028c08040a98f4202a2016c7a10059026e051809a80271e8400941bf814608120ddc0a303c106e63d084ce836f1e843cc41af8f4215120d6c0a30ea9069e05186f4833f1e8464b419781461dda0c6c7a10a29062e3d08b588307028c202417f814615020b8c7a10fc10596051848082bf1e840d3415d81461062083c0a3020d056e3d08d2882af028c1ca40af814602ba0aac0a30591054e3d083ac82971e840dd41478f421f3a09ec7a10fad04ee3d087d082731e843e941358f421eba099c7a10fbd04c63d087ba825f1e843e541298f421f2208dc7a10fe9043e3d087b882071e843f340ff8f421fa207cc7a10fdd03de3d087bc81e71e843ed40d78f421fea069c7a10f8902c63d087c2815b1e843e340a18f420ea2048c7a1075501be3d087f8809f1e843f84035826a05f2014c7a10479005e0288090801b1cc42ba806f03b62adc2bb80070b7e0b3c11d80a309de08dc10580ad002600340f681e3009e00a42338017040900a627784dd150617d439280f7069200d409d81cf01fe039c570400d847601bc05681db0e6215dc11b820b001a0284014406f872613bc1c08237068e0d9c398807f01622784069806f03e9034e02884ef03da17d43928313039e148c55140b18e6208dc277807f17c6076c0038051014602c40f284cb0ebd031e0f6806e817f07b400640b189de08c201ec4ef007902ae503821b13c9029e097800d0efd014602888db0cca233a028c0a700a208ec055838b046e02c41cb86950f7e04cc0ac85b5112102c611b838b014e014411d85fd072e1f9c49c892b026616d404c8158815702ac44680a700a22e32055cd4b014e01442778939126a02ac53b829f022206bc317806f0c2a055c31381f511fa048c0e68bf8815724e40a98840814f02c405380aa816305fc6038892815713bc2b4817f0a4a236a053c28902fe2e3449a40a1851200bc03d8b6681231e8449b888f121a022e5f08013000d01e600281f480eb086c10c8a32807f0e14094400980920022006c00d00fa01ba006c6b300ea00fc029823b046e00346ba8d290ed21e1404c819e801b00fc006831f070e01d400585cf0142057a03ac393001900fe037807d00de0e1c03783930d6600bc03a81e5007e1c143348912807f01bc18f80a1047600fa03ac4ef193d01be0898721008608ec216808b001a044405186c4801b08ec006802d02250036089823b00de1acc03080531996163403a82370146025402180a713220d9c055800d07461be42d38b9709f901d611b82390d6608ec3c2876902aa34a2037c00b0225014e1cb806f187e10dc11d839d09a2332c6bd805280df02c4277823700f20e5c11d839d038a0e2c05180c700ea06dc156806f012204c465d80be818f02c42778079072e08ec1ce81c50716332c6bd843f199202fe2ab82190db902c6277823700f208ec1ce86b3071601442e7872301620acc44940b1804e06cc665813d0b1a340c063862480f30e5c1ce823b00a7071457d404f84c203ca016c0530222013c06b8bc0803b00b45b5808503e9006600e80b1003221ac00c81470dfa07541448b75025e02fc12688ce8033051c14481d5003201e40178669122101e60a381d50512127a00cc14703aa0a24210812f0d36060c2d580790206006410480f903e900660a3869b0b560a2421080790dd2014411a87970032052c09c40798512051c0ea819d00a21a6c2d582350f2e01d403c86a1021e04e205fc77f025a02fc35040b18da622b41d0886280a3051c144805102ba05c40ad8237115a08dc0d5812f036a1a240b285e900c2034c058811b10c5056e0b8815b046e22e20b8c15d02b6014414481a902e2018459585e90d12062c06fc11101bd062e0da888c82e30a240288147025e1dfc4358165825e1dfc69b889319d621fa0aec23b028e1f443ee87e707ae1efa0adc4d100a3057441b82370da608ec3b7805108e620f404c815a80a308ec3b781a902ba20dc0a382370da609b4144838b0e1a131c05b84ef0476137404c8bc50bca2d2432f8b63044e2ea40e6805108e2074c0fb8b390d2e07d40e286cb189619e20aec15d02c30254089415d872e08ec3b78473107a056c11b86d282972e4c183847d1735051e3bc870f07421b5a099c0b7017222da02ec05d17010426017829681f721dc0b588d481db12ec21340eb85421aca06ec11d0e550366257853d000a3022040c06903a101ee088802e805b036403d402b89e2172200ac2c5037d00160f786b3002a001407584ef03ce00ac5f1802d17be14a401788030146121440981650ed2062c14286430952065c2628bcf03fa1e12016c02b17c607bc35980eb03ce0014016881305020a140998bd8805b14a4015c1ef0d66005418e80a3000a118c07581e70a161214076802b0402125401680810502) (ReplayFast.packedGroup 6 0xdf447086010132330c66080d111d20ec40c483dc808f00d4012813d1aa21a2434984e50bd21a1432e81ab1b22239464485990cc622c44108019000616dc02388e9024e17ec172837d0c222384192809906ba0344067845500020fd2023c37d05e62fdc3004025800e142c5f180351a9a08e401280290b0e2e3409a869b0d2100966a6823903561a9c64486870b321abc13c82891a9a08e4014828d02121a6c06f8866803300d40128d4d000e08e42858047027606ac353866319121a1c2cc86af003209e2023cd4d0472122c27286a30d1606d2012c877002e00d42db813d004a0a2408281451041009609e80df10422ebc0498080800700d42db80bb03562e245eb8003004a3534458801710ee172c46a8289029e20845d7808117de025407e88cd197206ea012c003006a02ec0d585b717122f5c11c81cf00320092001c03501762cd426180470182353406382c300060a2406f8d74818f00d405d8047166a130c0608d4d06fa172c437828901be1df2060c8e506fa238205dc0bb0069011e01a8047017704f46a68239039e04ec0d7828902b61e5407b40b181062f0a023c5b703562e2459a8d7901321aec341868517ae165c26184c1097e0e6c33b861b0cba061c05980b500020d7c1b0831308aa027405783fb0662011c32d40af858e2fa4198409d837a070411040478c3218340fc8c35044100d643888f101162342010cc75009a1b92008cd81000e14a428e801110260a245df81930a4e1ff45f1878b015d004600883910bfa000c0088bbf0322001c2948391008e0e146c085fd006a02741e68021189a1d8a010c0070022011c2fe8d810a520e441c28bbf032202741e680b100421d8a058c011070a0e4434f82cd067d02761e986ed0f3a0d0201ac0070a3a004429486b30b8202740f78527062a0b3c0cc81be8023004401481d7177e065405887fd17be15cc3ba4011800e149c28b85c1009e055c5338193032a00a40588011005208ac00385170a3a14a46c085c117c62f7c01a8286802300a40038527009e14a42e08a67032a02c411581930bfa318c002851d1b021ff45f18bdf037e02bc547817d05fa0bec40980110f560772058c0070a4e135c05787fc81471cdc4854097863e0f62041c0970bfa028c1b2803d010602361fc808d1055028e57d80978116291a041c24b0051005e0518935002e2104013889280cb088c0144017802e04fc05189350e721ca429e8cfb11b5005e0328103002e16e40584065812e040c3c48787002e02ec49c8065010624c2032c0bb1272236c00b8097098a040c0c0862b16922d8c0e6862f0d5e189c2dc8065018223f421e812504e603243688453031d030614985e2812f025c49c80bb81d6236a04bc103002e16e404b88db0206005c0c0862f0c4e19d42dc88bd00c601943c4878701761b442f780e701d209cc60088fd0ad624c204bc0970166056205fc50f0bb632ca05dc123024a049c47e89310a8e17ca051cb8d017e02ec39488db1126028c48840bf912602fc21081c3020200ea05fc0bb0546236a05dc10312721a9c347863514ee040c00b8663003102de210803a801f035c00789670b6e0512058c1a5057a18bc2fb8479171d02b624283228017002c3a840ab801603c2053c00b0f51021e00580868143002c0db409180161102014c00b00510226005815280ff002c439407b801620c2037c00b10390176005880480a7002c47a405180162422027c00b014100f600580908077002c07a401f8016217a007c00b12d100361b38c62801713bc00f800b073a014c028800d0dc6002c1ce805100a60e5c00f84ef02ee1412006c07b0017003c0278237007a0e4c037805d012a00340058c63007602fc3b281cd00fe230c462858701c501fe65a85e50bd22d243448a3b036a257a02ec05d15f501be02e800f009e08dc144803b15f5017602e80bf030a044a02ec03d02261d4c0e4403b971a230401d403d803e013c2778051018e0e942e98367007900ee04a800d001602244b3401f8e42013c00f89e1046e13c4277811300fe00743a981110e06194a00fc03b038a013c11b839d003e0c54037899900ba1d9434f828907262e344a8405d81820174154811080df007c57d403b8632031a007c04f046e13c4037803b073a0e5c6318afb133202ac05380ad0e2215dc370800f0d3e1c5c37540ad80760e5c029839d00a201bc631803c814f00ec1cb8053073a01440378c6315f607dc0278237025203fc05d80a705ca00f2055c06f015900ee037803b01a501be01d806f0cca17f4099406f817e01ba03dc397091901be01d804f046e0754037811b025e0e7405d805100f6029c18880aa80f708541068a9a8077013c11b81b50d061a3c5a4863514ee0a2401d80bf0eca073403d811b147604ba03dc00d00f500ee05680b10262003401d40a7898e2ea467a8226809f013c1c38051071608dc0798139038a230c4548099016e044c00589671032022442e8289051a029c48341c5846e19940068afb0e321cc209cc0f3071601bc6a5813881e7071c1c08b8d036a1a3c31a8113001a002c63180d719fa0a3409e810f038a03ca0e3c5bb009e0e1c0288381046e02645d78b8d047e02dc071811281f301d450840e3851200340058c63118a204414680a7116901ee144807b038d013e1c08003046e0e1c1c5838100a2)) (q (ReplayFast.packedGroup 6 0x34591845d01de003c56e85f114b100360018151001e0034003c261000d003610d800f08ae2b7c2f88a5a800f001c006402b8c0a2ce40328c74801f003c0168112804f02ac15e400f8006009c0f78027000a00a4004830b04d604741d98025001d009e001801d04ba096c1ec401d807200060018001022e007418f8016803b009c0f2801d005200ac6318269008500ae00b830b0766003a013c029004e01cc0f2801d0002069c18c803d0372023c26d40278076007600b8391002e0b7400b8001005207b4359807303ca07c40d3810b023a338c0ff814b0632009c00e816f0cc204b408683c11a05009e08e8c9f0672352c01587ff03fe14fc334812d0b060382000c1ed002e0c7c00b807d002e00c400081f1012e142c359830b03ca0c641d98026808705bc4c8402796062a0c0308d2314aa2bd45828aab004e072c39a814309c204640904031802e0c640f2830b068e311c0f88a830052088c6918c6b0aa1009e691846d0af5009600d8c930e41008e62080028043327c0014019804600a200bc0090051002e01880208013002c0898043002e30940c683670012044a00bc00b03da044c0128043004d002600581ed0012005c0218025004e309402b86dd04361bca005c009002e002c00c86ee808b00bc051400b80162ecc089400b8226002c0f68009002e011437780350ea60d9c26d804e808b002c0f68009002e086c36d802d8ea61c82005c009001605e40d840098226002c0f781f10e4208b4002801b002615240488c93001200b41de8cd50cb21d5a00cc21b0db5005e00c8016807300d40fa400b8016044a007c07501f2087c542400b8016003c6a6803918c6062c001872b034e021c04d82a103b100e6005800f01ba000a005c00f02260d9c0058c0718c500b611680471925004e1328002801f003c00980031a96000c14f8bb91155003e022800f0032218403480d6801f00640098029005a136406288ab001e00e2023c175089a016c1b84039829200a401a871300f205bc00d844d009200e2007c013005a011c1448045001e2182023c37f014e281a016c013005200d401688ab009e022402387250e2608b40b38095014a359c567816301f605740b5829300be2464419817105ca068c05c874501b604940284047809e004c0168713029222ac0148035013e02943928079045a006c226803982aa028a016c0110111009e013808900761364062819b032e04aa012c02d0072006c27f8043006a331c0cf818b01520e9c2d585a917360b2a009c113002604140c28720802700a40898c27031a015c01281ed005a006c01c818b00261acc02381b30111011e01480c300aa189402c8832808b011c6a680450542236a022c047008a152c0014045808e011428e8016808b01140f681f10ad2011a022c047006a01140fa82a103b5011600281ef008a224a023c0171122022c487403984c6000a01ac02904561c82000c00102f5009626c80c50335007e18c8482803709ac00140199a96000a000c001003e0174045807a800300d400d8099097600e4012808b0052088c2d8854900360064318869309ce139425f848b000100660c08289014600640b44001835218cc31685eb0c36033c0688001016602d403685dd0bbe185c30381f90c6e0882012c025106a00444174039804a00e40238d4d10b9011e0128c0700732184008885a804b006c04c802908420d1c01e84bb068e009405b82f30c220c9400d8d5100361a14344865d0bd21a4c1ae80cf09ca0b4403080ac804b00d400d81ab004a214c01780391a9a20ec38d885080731bc425d801b022a00d40d585b7061602c44278409194203b435d839b166a1a0c3428187016602d40008597098212fc33b865d07fa0fec1b08455015d009600d8347016e009433986831aa1009600d84bb006a0c2c01c8409008e0c940418859078a014c03788611aa21a14344865d004a0d72037c3c5067605940468a4480a70cec00d81ab035a21840b28373011a28da023c01b0356184405e82e505ea06b4023816d17862e5c0c188610a421112023c8590506215a01cc4bb022a06ac2db8b8901da1aec1cd8b350d0a062405980b50002166426084bf0c36197404e836106be1154057832500720f8201ac4bb068e006c6318099148900960d585b70bd21a4c06880cf09ca000424483f48037000c6a5810e803302843344007810a0992001c01b0032000c1c28003004e0064008882111ca001c1c888e0800f000c0088053000e2f4c352823905120a2c06c88cc8033006400dc003002221da00cc01b003208e200dc0070006004400b88191042009c43b4019980e000a003c003002204f2001c0350006001c2c382391a9a014a003c00300fe000c082806e8007000c00c8d4d006a04245c6400380e2011c0128007027e00646a68239000612dc25d84b9006a354434485e902c2006c0e886bd000202cc05a8113001a1784036808118921772040c36515f101c60a68047800e00640458071119d0096003813b00e203da003c00701ee001c00c808b028d001e01a80191a9a08e42458d4f0a16001a00cc003006a21dc00c810511b604f42db8821043e2eba00cc0031a020df44728019027a02e40e880348033087c001c019004a21dc0388035004a04f40d5800310ee00646a88c891b221a1c344859911ca19d42f480470b4e) (q (ReplayFast.packedGroup 4 0x640bf801e804307c40104003864e000a013c7470005007609b8002802b0434014401383fe00a2008c19d0005003e001810700510036014853f0005002e67280028013047c0014007808a1ffa000c1ed0002000c003825b04c2114401481e304462a644f28a75153a298c02680be800f00a40f180070012000411189e51532298c63a86130c822a6c69e8a4f0616002c006834706ce0b5c53f400d80020c2c1118a9914c631d43098641037200f40b7808d00962a343408a7e8017000418589e515360e44631803f151a1a040168a7e800f00040018007053e078c01480370016057c5318a9b13ca293c50b814100120004014822313ca2a6463a821714d62ce434b86130bb219042378d3d061601ac03382eb091e032c27084df14fe0c545448a5305da14c41b584b3152e2a341da81d2801700a40048001002200dc003802904460a840f182890616298c54c8a9b13ca293c50b846f00d60334065806318ea05041c286130c820bac10b8a7f14d612cc5468015004e039406a4007800200a411181e300120c2c5318a9913ca002c52740018002001400340018002003c0094007803a0006000821b001a31a430586410082118400382d903de1bba006c0070002086c4fd803303de078c5418b0b155a00ac0e54007801e000c0a8800701de) (ReplayFast.packedGroup 2 0x401180168003000c0f7800080071acc0018017006a001c077849b000a1254005802f004e1ffc006801916e2002400e400b892a126c051800d0032006c089802502ea05cc024800f0341001e01a800703e9000e0018016800f00843598007002e07c40f2800d002201dc009800b002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17867 : (runProg 6 (evenMask 217) (s17867,get4 s17867 0) p17867).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h22 h30 h32 h44 h82 h84 h86 h88 h96 h104 h106 h108 h110 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u94 := (R u30 Z1500 30)
  have u29 := (R u32 (R u30 (R u22 Z1502 22) 30) 32)
  have u26 := (R u32 (R u30 (R u22 Z1511 22) 30) 32)
  have u14 := (R u32 (R u30 (R u22 Z1514 22) 30) 32)
  have u62 := (R u32 (R u30 (R u22 Z1515 22) 30) 32)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s17867 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4912 u14 14),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1069,(R (R Z6858 u44 44) u108 108),Z1069,Z1069⟩,(R Z2343 u110 110),Z3464⟩,⟨⟨(R u1 Z201 1),(R (R Z5129 u14 14) u29 29),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1389,(R (R Z7253 u82 82) u110 110),Z1389,Z1389⟩,(R u113 Z2636 113),Z3756⟩,⟨⟨Z486,Z5623,Z486,Z486⟩,⟨Z1812,(R (R (R Z7759 u44 44) u108 108) u110 110),Z1812,Z1812⟩,(R u113 Z2952 113),(R (R Z4142 u14 14) u29 29)⟩,⟨⟨(R (R Z723 u94 94) u110 110),(R (R Z6083 u44 44) u108 108),(R (R Z723 u94 94) u110 110),(R (R Z723 u94 94) u110 110)⟩,(R u104 Z2059 104),(R u127 Z3166 127),Z4572⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4978 u26 26) u62 62),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u22 Z1099 22) u24 24),Z6917,(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,Z2454,Z3553⟩,⟨⟨Z284,(R Z5166 u14 14),Z284,Z284⟩,⟨(R u84 Z1435 84),(R (R (R Z7288 u82 82) u110 110) u118 118),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u84 Z2692 84),Z3830⟩,⟨⟨Z506,Z5755,Z506,Z506⟩,⟨(R u104 Z1863 104),(R (R (R (R Z7844 u44 44) u108 108) u110 110) u118 118),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u106 Z3005 106),Z4320⟩,⟨⟨(R u79 Z757 79),(R (R Z6228 u82 82) u118 118),(R u79 Z757 79),(R u79 Z757 79)⟩,(R u104 Z2075 104),(R u127 Z3249 127),Z4684⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5020 u62 62),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1259 u26 26),(R (R (R Z7027 u44 44) u108 108) u110 110),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u113 Z2531 113),Z3639⟩,⟨⟨(R u79 Z341 79),Z5484,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7458,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u63 Z2811 63),Z3885⟩,⟨⟨Z567,Z5802,Z567,Z567⟩,Z1920,(R u127 Z3057 127),(R Z4400 u26 26)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6659 u110 110),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u106 Z2112 106),(R u127 Z3293 127),(R Z4759 u14 14)⟩⟩,⟨⟨⟨Z141,(R Z5056 u62 62),Z141,Z141⟩,⟨Z1330,(R Z7178 u82 82),Z1330,Z1330⟩,(R u49 Z2551 49),Z3683⟩,⟨⟨Z406,(R (R Z5558 u26 26) u62 62),Z406,Z406⟩,⟨(R u106 Z1755 106),(R Z7630 u118 118),(R u106 Z1755 106),(R u106 Z1755 106)⟩,Z2870,(R Z4048 u62 62)⟩,⟨⟨(R Z617 u108 108),Z5853,(R Z617 u108 108),(R Z617 u108 108)⟩,(R Z1950 u40 40),Z3112,(R Z4468 u62 62)⟩,⟨⟨Z969,(R Z6754 u82 82),Z969,Z969⟩,Z2215,Z3357,(R (R Z4848 u29 29) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4952 u26 26),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1074 u86 86),(R Z6881 u118 118),(R Z1074 u86 86),(R Z1074 u86 86)⟩,Z2350,Z3493⟩,⟨⟨(R u65 Z225 65),(R Z5151 u14 14),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1394,(R (R (R Z7260 u44 44) u82 82) u108 108),Z1394,Z1394⟩,Z2658,Z3761⟩,⟨⟨(R u106 Z492 106),Z5650,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1817,(R (R Z7764 u110 110) u118 118),Z1817,Z1817⟩,(R u113 Z2958 113),(R Z4154 u14 14)⟩,⟨⟨(R u15 Z735 15),Z6139,(R u15 Z735 15),(R u15 Z735 15)⟩,(R u104 Z2063 104),(R (R Z3226 u94 94) u110 110),(R Z4587 u62 62)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4987,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1154 u24 24) u31 31),Z6972,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,(R (R Z2479 u40 40) u44 44),Z3613⟩,⟨⟨Z295,(R (R Z5189 u14 14) u62 62),Z295,Z295⟩,⟨Z1491,(R Z7305 u118 118),Z1491,Z1491⟩,(R u49 Z2719 49),Z3848⟩,⟨⟨(R u15 Z531 15),Z5759,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1892,(R u106 Z3010 106),Z4336⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z6335 u110 110),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,(R u104 Z2079 104),(R u127 Z3254 127),Z4724⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5027,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1265,(R Z7034 u118 118),Z1265,Z1265⟩,(R u113 Z2535 113),Z3645⟩,⟨⟨Z353,(R Z5512 u26 26),Z353,Z353⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7479 u44 44) u108 108) u110 110),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u127 Z2834 127),(R Z3980 u14 14)⟩,⟨⟨(R Z590 u44 44),(R Z5806 u62 62),(R Z590 u44 44),(R Z590 u44 44)⟩,Z1929,Z3071,(R Z4413 u26 26)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z6682 u44 44) u108 108) u118 118),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u106 Z2170 106),(R Z3316 u96 96),Z4804⟩⟩,⟨⟨⟨Z159,(R (R (R Z5103 u14 14) u26 26) u29 29),Z159,Z159⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z7194 u82 82),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,(R (R Z2593 u82 82) u118 118),Z3697⟩,⟨⟨(R u1 Z415 1),(R (R Z5576 u26 26) u62 62),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1786,(R (R Z7655 u44 44) u108 108),Z1786,Z1786⟩,(R (R Z2884 u24 24) u40 40),Z4084⟩,⟨⟨(R u79 Z646 79),(R Z5872 u62 62),(R u79 Z646 79),(R u79 Z646 79)⟩,(R (R Z1975 u110 110) u118 118),(R Z3121 u108 108),(R Z4482 u29 29)⟩,⟨⟨(R u84 Z1004 84),(R (R Z6762 u82 82) u118 118),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R Z2237 u108 108),Z3395,Z4868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4965 u62 62),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1083 22),(R Z6907 u82 82),(R u22 Z1083 22),(R u22 Z1083 22)⟩,(R u63 (R u15 Z2411 15) 63),Z3500⟩,⟨⟨(R u65 Z237 65),(R Z5155 u14 14),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u32 Z1413 32),(R (R Z7270 u82 82) u118 118),(R u32 Z1413 32),(R u32 Z1413 32)⟩,Z2681,Z3765⟩,⟨⟨(R u106 Z498 106),(R (R Z5671 u29 29) u62 62),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1828,(R (R (R Z7787 u44 44) u108 108) u110 110),Z1828,Z1828⟩,Z2992,(R Z4168 u14 14)⟩,⟨⟨(R u79 Z742 79),(R Z6194 u82 82),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u104 Z2067 104),(R u63 Z3233 63),Z4608⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4999 u29 29),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1168,(R Z6997 u110 110),Z1168,Z1168⟩,(R u49 Z2515 49),Z3617⟩,⟨⟨Z300,(R (R Z5430 u26 26) u62 62),Z300,Z300⟩,⟨(R Z1496 u94 94),(R (R Z7383 u44 44) u108 108),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u113 Z2744 113),Z3861⟩,⟨⟨(R u79 Z545 79),(R Z5778 u62 62),(R u79 Z545 79),(R u79 Z545 79)⟩,Z1897,(R u63 Z3024 63),(R Z4366 u62 62)⟩,⟨⟨(R u79 Z786 79),(R Z6555 u110 110),(R u79 Z786 79),(R u79 Z786 79)⟩,Z2083,(R u63 Z3269 63),Z4738⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5045,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1282,(R Z7050 u82 82),Z1282,Z1282⟩,(R u49 Z2542 49),Z3661⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5528 u26 26) u29 29),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1712,(R Z7486 u118 118),Z1712,Z1712⟩,(R u127 Z2846 127),(R Z4002 u29 29)⟩,⟨⟨Z602,(R Z5813 u62 62),Z602,Z602⟩,Z1933,(R Z3094 u44 44),(R (R Z4420 u26 26) u62 62)⟩,⟨⟨(R Z940 u20 20),(R (R Z6695 u110 110) u118 118),(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R (R u106 Z2183 106) u108 108) u110 110),Z3320,(R Z4816 u26 26)⟩⟩,⟨⟨⟨Z176,(R (R Z5111 u14 14) u26 26),Z176,Z176⟩,⟨Z1356,(R (R Z7200 u82 82) u118 118),Z1356,Z1356⟩,(R u49 Z2610 49),Z3706⟩,⟨⟨(R u65 Z437 65),(R (R Z5583 u26 26) u62 62),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1791,(R (R Z7679 u44 44) u108 108),Z1791,Z1791⟩,(R u104 (R u88 Z2905 88) 104),Z4097⟩,⟨⟨(R u79 Z660 79),Z5995,(R u79 Z660 79),(R u79 Z660 79)⟩,(R Z2002 u40 40),(R u127 Z3151 127),(R Z4494 u29 29)⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),Z6790,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,Z2300,Z3417,(R Z4875 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4971 u26 26),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u30 (R u22 Z1093 22) 30),(R (R Z6913 u82 82) u110 110),(R u30 (R u22 Z1093 22) 30),(R u30 (R u22 Z1093 22) 30)⟩,(R u127 (R u79 Z2437 79) 127),Z3525⟩,⟨⟨(R u22 Z263 22),(R Z5161 u14 14),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u84 Z1428 84),(R (R (R Z7284 u44 44) u82 82) u108 108),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u84 Z2688 84),Z3794⟩,⟨⟨Z502,(R (R Z5686 u29 29) u62 62),Z502,Z502⟩,⟨(R u104 Z1851 104),(R (R (R Z7808 u44 44) u108 108) u110 110),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u106 Z3001 106),(R Z4184 u14 14)⟩,⟨⟨(R u79 Z748 79),(R (R (R Z6214 u44 44) u82 82) u108 108),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u104 Z2071 104),(R u63 Z3241 63),Z4640⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5013,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1218 88),(R (R Z7011 u44 44) u108 108),(R u88 Z1218 88),(R u88 Z1218 88)⟩,(R u113 Z2527 113),Z3632⟩,⟨⟨(R u15 Z309 15),Z5469,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7444,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u22 Z2766 22),Z3868⟩,⟨⟨(R u79 Z556 79),(R Z5788 u62 62),(R u79 Z556 79),(R u79 Z556 79)⟩,Z1906,(R u127 Z3049 127),(R (R Z4376 u26 26) u29 29)⟩,⟨⟨(R u79 Z793 79),(R (R Z6611 u44 44) u108 108),(R u79 Z793 79),(R u79 Z793 79)⟩,(R Z2105 u42 42),(R u63 (R u32 Z3273 32) 63),(R Z4750 u62 62)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5050 u62 62),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1287,(R (R Z7164 u44 44) u108 108),Z1287,Z1287⟩,(R u49 Z2546 49),Z3668⟩,⟨⟨(R u88 Z391 88),(R Z5549 u26 26),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1736 u42 42),(R (R Z7618 u44 44) u108 108),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u127 Z2852 127),Z4028⟩,⟨⟨(R Z613 u108 108),Z5828,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1943,Z3099,Z4448⟩,⟨⟨(R u84 Z951 84),(R Z6731 u82 82),(R u84 Z951 84),(R u84 Z951 84)⟩,(R (R (R u106 Z2188 106) u108 108) u110 110),Z3326,Z4836⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5117 u14 14),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1370,(R (R (R Z7233 u44 44) u82 82) u108 108),Z1370,Z1370⟩,(R u113 Z2632 113),Z3735⟩,⟨⟨(R u65 Z449 65),(R Z5596 u29 29),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1800,(R (R Z7743 u44 44) u108 108),Z1800,Z1800⟩,(R u113 Z2940 113),(R Z4120 u62 62)⟩,⟨⟨(R Z719 u110 110),Z6019,(R Z719 u110 110),(R Z719 u110 110)⟩,(R u104 Z2010 104),(R u127 Z3162 127),(R Z4506 u29 29)⟩,⟨⟨(R Z1049 u29 29),(R (R Z6843 u44 44) u108 108),(R Z1049 u29 29),(R Z1049 u29 29)⟩,Z2315,Z3437,(R Z4900 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4917 u14 14),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1070 u86 86),(R (R (R Z6874 u44 44) u108 108) u110 110),(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R Z2344 u110 110),Z3465⟩,⟨⟨(R u1 Z211 1),(R (R (R Z5137 u14 14) u29 29) u62 62),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1390,(R Z7254 u82 82),Z1390,Z1390⟩,Z2645,Z3758⟩,⟨⟨Z488,Z5643,Z488,Z488⟩,⟨Z1813,(R (R Z7760 u44 44) u108 108),Z1813,Z1813⟩,(R u113 Z2953 113),(R (R Z4144 u14 14) u29 29)⟩,⟨⟨(R u15 Z728 15),(R Z6087 u110 110),(R u15 Z728 15),(R u15 Z728 15)⟩,(R u104 Z2060 104),Z3175,Z4576⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4979 u29 29),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1129,(R (R Z6941 u44 44) u108 108),Z1129,Z1129⟩,(R (R Z2475 u40 40) u44 44),Z3555⟩,⟨⟨Z288,(R Z5178 u14 14),Z288,Z288⟩,⟨Z1436,(R (R Z7290 u82 82) u118 118),Z1436,Z1436⟩,(R u84 Z2693 84),Z3831⟩,⟨⟨Z512,Z5756,Z512,Z512⟩,⟨(R Z1868 u108 108),(R (R (R Z7846 u44 44) u108 108) u118 118),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z3006,(R Z4322 u29 29)⟩,⟨⟨(R u15 Z763 15),(R (R Z6275 u44 44) u108 108),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u104 Z2076 104),(R u127 Z3250 127),Z4712⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5023,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1260 u26 26) u29 29),(R (R Z7028 u44 44) u108 108),(R (R Z1260 u26 26) u29 29),(R (R Z1260 u26 26) u29 29)⟩,(R u113 Z2532 113),Z3641⟩,⟨⟨(R u79 Z343 79),(R Z5505 u62 62),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7463 u44 44) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u63 Z2814 63),Z3886⟩,⟨⟨Z577,Z5803,Z577,Z577⟩,Z1922,(R u127 Z3061 127),(R Z4404 u26 26)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6663,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u106 Z2113 106),(R u127 Z3295 127),(R Z4760 u14 14)⟩⟩,⟨⟨⟨Z146,(R Z5092 u14 14),Z146,Z146⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R (R Z7183 u44 44) u82 82) u108 108),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,(R u113 Z2569 113),Z3684⟩,⟨⟨(R u1 Z408 1),(R Z5564 u26 26),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1761,(R (R Z7647 u44 44) u108 108),Z1761,Z1761⟩,(R Z2880 u40 40),(R Z4068 u26 26)⟩,⟨⟨Z618,Z5863,Z618,Z618⟩,(R u104 Z1951 104),(R Z3118 u108 108),(R Z4474 u29 29)⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R Z6755 u82 82),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,Z2229,Z3359,Z4859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4953,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1075,(R Z6884 u82 82),Z1075,Z1075⟩,(R (R Z2369 u42 42) u62 62),Z3495⟩,⟨⟨(R u65 Z226 65),(R Z5152 u14 14),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u32 Z1400 32),(R Z7262 u82 82),(R u32 Z1400 32),(R u32 Z1400 32)⟩,Z2664,Z3762⟩,⟨⟨(R u106 Z495 106),(R Z5652 u62 62),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1818,(R Z7766 u118 118),Z1818,Z1818⟩,Z2965,(R Z4155 u14 14)⟩,⟨⟨(R u15 Z737 15),(R (R Z6151 u44 44) u108 108),(R u15 Z737 15),(R u15 Z737 15)⟩,(R u104 Z2064 104),(R (R (R Z3227 u94 94) u110 110) u118 118),(R Z4588 u62 62)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4990 u62 62),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1156 88),(R (R Z6977 u44 44) u108 108),(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R (R Z2503 u108 108) u110 110),Z3614⟩,⟨⟨(R Z296 u86 86),(R (R Z5192 u14 14) u62 62),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1492,(R (R Z7357 u44 44) u108 108),Z1492,Z1492⟩,(R u113 Z2738 113),Z3849⟩,⟨⟨(R u79 Z539 79),(R Z5760 u62 62),(R u79 Z539 79),(R u79 Z539 79)⟩,Z1893,(R u106 Z3011 106),Z4340⟩,⟨⟨(R u15 Z767 15),(R (R Z6431 u44 44) u108 108),(R u15 Z767 15),(R u15 Z767 15)⟩,(R u104 Z2080 104),(R u127 Z3257 127),(R Z4726 u62 62)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5028 u62 62),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1268,(R Z7038 u82 82),Z1268,Z1268⟩,(R u113 Z2537 113),Z3647⟩,⟨⟨Z354,(R Z5519 u26 26),Z354,Z354⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7481 u44 44) u108 108) u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z2837 127),Z3992⟩,⟨⟨Z593,Z5807,Z593,Z593⟩,Z1930,Z3086,(R Z4414 u26 26)⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R (R Z6683 u44 44) u108 108) u118 118),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,(R u106 Z2171 106),Z3317,(R Z4812 u62 62)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5105 u14 14) u26 26),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R (R Z7197 u44 44) u82 82) u108 108),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,Z2594,Z3699⟩,⟨⟨(R u1 Z424 1),(R Z5579 u26 26),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1787,(R (R Z7662 u44 44) u108 108),Z1787,Z1787⟩,(R (R Z2885 u24 24) u40 40),Z4086⟩,⟨⟨(R u79 Z647 79),Z5955,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1977,(R Z3122 u108 108),(R Z4484 u29 29)⟩,⟨⟨(R u84 Z1006 84),(R (R Z6774 u44 44) u108 108),(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R Z2238 u108 108),Z3397,Z4870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4966 u26 26),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u30 (R u22 Z1084 22) 30),(R Z6909 u82 82),(R u30 (R u22 Z1084 22) 30),(R u30 (R u22 Z1084 22) 30)⟩,(R u63 (R u15 Z2417 15) 63),Z3505⟩,⟨⟨(R u65 Z239 65),(R (R Z5156 u14 14) u62 62),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z1422 84),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u84 Z2682 84),Z3767⟩,⟨⟨Z499,(R (R Z5679 u29 29) u62 62),Z499,Z499⟩,⟨Z1834,(R (R Z7788 u44 44) u108 108),Z1834,Z1834⟩,(R u106 Z2994 106),(R Z4176 u14 14)⟩,⟨⟨(R u79 Z743 79),(R Z6195 u82 82),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u104 Z2068 104),(R u63 Z3234 63),Z4612⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5000 u29 29),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1181,(R Z6999 u118 118),Z1181,Z1181⟩,(R u49 Z2524 49),Z3618⟩,⟨⟨(R u15 Z302 15),Z5441,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1497 u94 94),(R (R (R Z7388 u44 44) u108 108) u110 110),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u113 Z2745 113),Z3863⟩,⟨⟨(R u79 Z550 79),Z5784,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1899,(R u63 Z3025 63),(R Z4368 u62 62)⟩,⟨⟨(R u79 Z788 79),(R Z6563 u118 118),(R u79 Z788 79),(R u79 Z788 79)⟩,Z2095,(R u63 Z3270 63),Z4741⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5046 u62 62),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1283,(R (R Z7051 u82 82) u118 118),Z1283,Z1283⟩,(R u49 Z2543 49),Z3663⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5530 u26 26) u29 29),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1733 u42 42),(R (R Z7592 u44 44) u108 108),(R Z1733 u42 42),(R Z1733 u42 42)⟩,(R u127 Z2847 127),(R Z4004 u29 29)⟩,⟨⟨Z603,(R Z5816 u62 62),Z603,Z603⟩,Z1934,(R Z3095 u44 44),(R Z4422 u29 29)⟩,⟨⟨(R Z941 u20 20),Z6713,(R Z941 u20 20),(R Z941 u20 20)⟩,(R (R (R u106 Z2184 106) u108 108) u110 110),Z3321,(R Z4822 u26 26)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z5112 u14 14) u26 26),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1364 u31 31),(R Z7217 u82 82),(R Z1364 u31 31),(R Z1364 u31 31)⟩,(R u113 Z2621 113),Z3716⟩,⟨⟨(R u65 Z440 65),(R Z5584 u26 26),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1796,(R (R (R Z7680 u44 44) u108 108) u118 118),Z1796,Z1796⟩,(R u49 Z2920 49),Z4104⟩,⟨⟨Z702,Z6007,Z702,Z702⟩,(R u104 Z2004 104),(R u127 Z3152 127),(R Z4498 u29 29)⟩,⟨⟨(R u84 Z1016 84),(R Z6791 u118 118),(R u84 Z1016 84),(R u84 Z1016 84)⟩,Z2303,Z3418,Z4878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4975 u26 26),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u30 (R u22 Z1094 22) 30),(R Z6914 u82 82),(R u30 (R u22 Z1094 22) 30),(R u30 (R u22 Z1094 22) 30)⟩,(R u127 (R u79 Z2443 79) 127),Z3528⟩,⟨⟨Z275,(R Z5162 u14 14),Z275,Z275⟩,⟨(R u84 Z1429 84),(R (R (R (R Z7285 u44 44) u82 82) u108 108) u118 118),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u84 Z2689 84),Z3823⟩,⟨⟨(R u106 Z503 106),(R (R Z5704 u29 29) u62 62),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1854,(R (R (R Z7810 u44 44) u108 108) u118 118),Z1854,Z1854⟩,Z3002,(R (R Z4186 u14 14) u62 62)⟩,⟨⟨(R u79 Z749 79),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u79 Z749 79),(R u79 Z749 79)⟩,(R u104 Z2072 104),(R u63 Z3244 63),(R Z4648 u62 62)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5015,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z7012 u110 110),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,(R u113 Z2528 113),Z3633⟩,⟨⟨(R u15 Z320 15),Z5471,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7448 u44 44) u108 108),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u22 Z2769 22),Z3875⟩,⟨⟨(R u79 Z557 79),Z5790,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1911,(R u127 Z3050 127),(R Z4384 u26 26)⟩,⟨⟨(R Z810 u96 96),(R Z6615 u110 110),(R Z810 u96 96),(R Z810 u96 96)⟩,(R Z2107 u42 42),(R u63 (R u32 Z3274 32) 63),(R Z4753 u14 14)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5052,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1317,(R (R (R Z7165 u44 44) u108 108) u118 118),Z1317,Z1317⟩,(R u49 Z2547 49),Z3670⟩,⟨⟨(R u104 Z392 104),(R (R Z5550 u26 26) u62 62),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1737 u42 42),(R (R (R Z7623 u44 44) u108 108) u110 110),(R Z1737 u42 42),(R Z1737 u42 42)⟩,Z2855,Z4036⟩,⟨⟨(R Z614 u108 108),Z5829,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1944,Z3101,Z4452⟩,⟨⟨(R u84 Z952 84),(R (R Z6743 u44 44) u108 108),(R u84 Z952 84),(R u84 Z952 84)⟩,Z2189,Z3328,(R Z4837 u62 62)⟩⟩,⟨⟨⟨Z185,(R Z5118 u14 14),Z185,Z185⟩,⟨Z1371,(R Z7248 u82 82),Z1371,Z1371⟩,(R u113 Z2633 113),Z3742⟩,⟨⟨(R u65 Z452 65),Z5615,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1808,(R Z7744 u110 110),Z1808,Z1808⟩,(R u113 Z2943 113),(R Z4132 u14 14)⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R Z6035 u82 82),(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,Z2029,(R u127 Z3163 127),(R (R Z4510 u29 29) u62 62)⟩,⟨⟨Z1063,(R Z6846 u118 118),Z1063,Z1063⟩,Z2318,Z3445,(R Z4903 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4918 u14 14),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1071 u86 86),(R (R Z6875 u44 44) u108 108),(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R Z2345 u110 110),Z3488⟩,⟨⟨(R u1 Z213 1),(R Z5148 u14 14),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1392,(R (R Z7255 u82 82) u118 118),Z1392,Z1392⟩,Z2647,Z3759⟩,⟨⟨(R u106 Z489 106),Z5648,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1814,(R (R (R Z7761 u44 44) u108 108) u118 118),Z1814,Z1814⟩,(R u113 Z2955 113),(R Z4152 u14 14)⟩,⟨⟨(R u15 Z730 15),(R Z6095 u118 118),(R u15 Z730 15),(R u15 Z730 15)⟩,(R u104 Z2061 104),(R (R Z3224 u110 110) u118 118),Z4584⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4981,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1150 u24 24) u31 31),Z6943,(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,(R Z2477 u44 44),Z3561⟩,⟨⟨Z291,(R Z5183 u14 14),Z291,Z291⟩,⟨(R u84 Z1440 84),(R Z7291 u82 82),(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2694,Z3832⟩,⟨⟨(R u15 Z518 15),Z5757,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1871,(R (R (R Z7848 u44 44) u108 108) u118 118),Z1871,Z1871⟩,(R u106 Z3007 106),(R Z4324 u29 29)⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z6330 u44 44) u108 108),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,(R u104 Z2077 104),(R u127 Z3252 127),Z4716⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5024,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1262,(R (R (R Z7029 u44 44) u108 108) u118 118),Z1262,Z1262⟩,(R u113 Z2533 113),Z3642⟩,⟨⟨(R u79 Z346 79),(R Z5508 u62 62),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7466 u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u63 Z2815 63),Z3976⟩,⟨⟨(R Z587 u44 44),Z5804,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1923,(R u127 Z3062 127),(R Z4408 u26 26)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z6675 u44 44) u108 108) u110 110),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u106 Z2115 106),(R u127 Z3296 127),(R Z4764 u14 14)⟩⟩,⟨⟨⟨Z152,(R Z5093 u14 14),Z152,Z152⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z7186 u82 82) u118 118),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,(R u113 Z2570 113),Z3686⟩,⟨⟨(R u1 Z411 1),(R (R Z5565 u26 26) u62 62),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1765,(R Z7648 u110 110),Z1765,Z1765⟩,(R (R Z2882 u24 24) u40 40),(R Z4074 u29 29)⟩,⟨⟨(R (R Z643 u14 14) u29 29),Z5864,(R (R Z643 u14 14) u29 29),(R (R Z643 u14 14) u29 29)⟩,(R u104 Z1954 104),Z3119,(R Z4476 u29 29)⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,Z2235,Z3392,Z4866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4956,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u30 (R u22 Z1081 22) 30),(R Z6901 u82 82),(R u30 (R u22 Z1081 22) 30),(R u30 (R u22 Z1081 22) 30)⟩,(R (R Z2370 u14 14) u42 42),Z3496⟩,⟨⟨(R u65 Z227 65),(R Z5153 u14 14),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1401 32),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u32 Z1401 32),(R u32 Z1401 32)⟩,(R Z2670 u20 20),Z3763⟩,⟨⟨Z496,(R Z5669 u29 29),Z496,Z496⟩,⟨Z1821,(R (R Z7771 u44 44) u108 108),Z1821,Z1821⟩,(R (R Z2987 u26 26) u62 62),(R Z4156 u14 14)⟩,⟨⟨(R u15 Z739 15),(R Z6155 u110 110),(R u15 Z739 15),(R u15 Z739 15)⟩,(R u104 Z2065 104),(R (R (R Z3228 u94 94) u110 110) u118 118),Z4592⟩⟩,⟨⟨⟨Z35,(R Z4992 u29 29),Z35,Z35⟩,⟨(R u88 Z1158 88),Z6993,(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R u49 Z2509 49),Z3615⟩,⟨⟨(R Z297 u86 86),(R Z5421 u26 26),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R Z1494 u94 94),(R Z7360 u118 118),(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R u113 Z2739 113),Z3854⟩,⟨⟨(R u79 Z543 79),Z5763,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1894,Z3013,Z4356⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z6539,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,(R u104 Z2081 104),(R u127 Z3259 127),(R Z4733 u14 14)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5031,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1273,(R Z7043 u82 82),Z1273,Z1273⟩,(R u113 Z2538 113),Z3649⟩,⟨⟨Z364,(R (R Z5520 u26 26) u62 62),Z364,Z364⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7483 u110 110),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z2840 127),(R Z3996 u26 26)⟩,⟨⟨Z594,Z5808,Z594,Z594⟩,Z1931,(R Z3092 u44 44),(R Z4415 u26 26)⟩,⟨⟨Z917,(R (R (R Z6684 u44 44) u108 108) u118 118),Z917,Z917⟩,(R u106 Z2172 106),Z3318,(R Z4813 u26 26)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5106 u14 14) u26 26),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1341,(R (R Z7198 u82 82) u110 110),Z1341,Z1341⟩,(R u49 Z2597 49),Z3701⟩,⟨⟨(R u1 Z426 1),(R (R Z5580 u26 26) u62 62),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1788,(R (R Z7673 u44 44) u108 108),Z1788,Z1788⟩,(R u104 (R u88 Z2895 88) 104),Z4088⟩,⟨⟨(R u79 Z648 79),Z5959,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1989,(R Z3123 u108 108),(R Z4490 u29 29)⟩,⟨⟨(R u88 (R u84 Z1013 84) 88),Z6783,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,(R Z2240 u108 108),Z3399,Z4871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4969 u26 26),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u30 (R u22 Z1085 22) 30),(R Z6911 u82 82),(R u30 (R u22 Z1085 22) 30),(R u30 (R u22 Z1085 22) 30)⟩,(R u63 (R u15 Z2420 15) 63),Z3506⟩,⟨⟨Z247,(R Z5157 u14 14),Z247,Z247⟩,⟨Z1423,(R (R Z7281 u82 82) u118 118),Z1423,Z1423⟩,(R u84 Z2683 84),Z3773⟩,⟨⟨(R u106 Z500 106),(R Z5681 u29 29),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u104 Z1845 104),(R (R (R Z7789 u44 44) u108 108) u118 118),(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z2995,(R Z4178 u14 14)⟩,⟨⟨(R u79 Z744 79),(R Z6196 u82 82),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u104 Z2069 104),(R u63 Z3235 63),(R Z4618 u62 62)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5001 u29 29) u62 62),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z7004 u44 44) u108 108),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,(R u113 Z2525 113),Z3619⟩,⟨⟨(R u15 Z305 15),(R Z5442 u62 62),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1499,(R (R Z7389 u44 44) u108 108),Z1499,Z1499⟩,(R Z2750 u118 118),Z3864⟩,⟨⟨(R u79 Z551 79),(R Z5785 u62 62),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1901,(R u63 Z3037 63),(R Z4372 u26 26)⟩,⟨⟨(R u79 Z789 79),(R (R Z6583 u44 44) u108 108),(R u79 Z789 79),(R u79 Z789 79)⟩,Z2102,(R u63 (R u32 Z3271 32) 63),Z4747⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5047,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1285,(R (R Z7132 u44 44) u108 108),Z1285,Z1285⟩,(R u49 Z2544 49),Z3665⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R (R Z5531 u26 26) u29 29) u62 62),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1734 u42 42),(R (R Z7600 u44 44) u108 108),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u127 Z2849 127),Z4012⟩,⟨⟨Z605,Z5823,Z605,Z605⟩,Z1941,(R Z3096 u44 44),Z4432⟩,⟨⟨(R u84 Z948 84),(R Z6714 u82 82),(R u84 Z948 84),(R u84 Z948 84)⟩,(R (R (R u106 Z2185 106) u108 108) u110 110),Z3324,(R Z4824 u26 26)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5113 u14 14) u26 26),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1366 u31 31),(R (R (R Z7222 u44 44) u82 82) u108 108),(R Z1366 u31 31),(R Z1366 u31 31)⟩,(R u113 Z2622 113),Z3719⟩,⟨⟨(R u65 Z441 65),(R (R Z5585 u26 26) u62 62),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1797,(R (R Z7736 u44 44) u108 108),Z1797,Z1797⟩,(R u49 Z2921 49),Z4108⟩,⟨⟨Z708,(R (R Z6011 u44 44) u108 108),Z708,Z708⟩,(R u104 Z2006 104),(R u127 Z3153 127),(R Z4502 u29 29)⟩,⟨⟨(R u84 (R Z1020 u82 82) 84),(R (R Z6824 u44 44) u108 108),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,Z2304,Z3420,(R Z4882 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4976 u26 26),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1095 22),(R (R Z6915 u82 82) u118 118),(R u22 Z1095 22),(R u22 Z1095 22)⟩,(R u127 (R u79 Z2446 79) 127),Z3536⟩,⟨⟨Z277,(R Z5163 u14 14),Z277,Z277⟩,⟨Z1430,(R (R (R Z7286 u44 44) u82 82) u108 108),Z1430,Z1430⟩,Z2690,Z3826⟩,⟨⟨(R u106 Z504 106),(R (R Z5707 u29 29) u62 62),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u104 Z1856 104),(R (R Z7813 u110 110) u118 118),(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R u106 Z3003 106),(R (R Z4188 u14 14) u62 62)⟩,⟨⟨(R u79 Z750 79),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u79 Z750 79),(R u79 Z750 79)⟩,(R u104 Z2073 104),(R u63 (R Z3247 u31 31) 63),Z4676⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5017,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z7014 u118 118),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,(R u113 Z2529 113),Z3635⟩,⟨⟨(R u79 Z335 79),(R Z5472 u62 62),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),Z7450,(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,Z2806,Z3880⟩,⟨⟨Z562,Z5791,Z562,Z562⟩,Z1912,(R u127 Z3051 127),(R Z4388 u26 26)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6623 u118 118),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R Z2108 u42 42),(R u127 Z3291 127),(R (R Z4754 u14 14) u26 26)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5053 u62 62),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1318,(R Z7170 u118 118),Z1318,Z1318⟩,(R u49 Z2548 49),Z3672⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z5555 u26 26),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u106 Z1749 106),(R (R Z7624 u44 44) u108 108),(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2859,Z4040⟩,⟨⟨(R Z615 u108 108),Z5830,(R Z615 u108 108),(R Z615 u108 108)⟩,(R Z1947 u40 40),Z3108,Z4456⟩,⟨⟨(R u84 Z953 84),(R Z6749 u82 82),(R u84 Z953 84),(R u84 Z953 84)⟩,(R Z2212 u44 44),Z3351,(R Z4839 u29 29)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5125 u14 14),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1376,(R Z7249 u82 82),Z1376,Z1376⟩,(R u113 Z2634 113),Z3745⟩,⟨⟨Z459,(R Z5616 u62 62),Z459,Z459⟩,⟨Z1810,(R Z7746 u118 118),Z1810,Z1810⟩,(R u113 Z2946 113),(R (R Z4136 u14 14) u26 26)⟩,⟨⟨(R (R Z721 u94 94) u110 110),Z6063,(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,(R u104 Z2057 104),(R u127 Z3164 127),(R (R Z4512 u29 29) u62 62)⟩,⟨⟨Z1064,(R (R Z6851 u44 44) u108 108),Z1064,Z1064⟩,Z2319,Z3460,(R (R Z4907 u14 14) u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4919 u14 14),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1072 u86 86),(R (R (R Z6876 u44 44) u108 108) u118 118),(R Z1072 u86 86),(R Z1072 u86 86)⟩,Z2347,Z3489⟩,⟨⟨(R u65 Z221 65),(R Z5149 u14 14),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1393,(R Z7256 u82 82),Z1393,Z1393⟩,Z2652,Z3760⟩,⟨⟨Z491,(R Z5649 u62 62),Z491,Z491⟩,⟨Z1815,(R (R Z7762 u44 44) u108 108),Z1815,Z1815⟩,(R u113 Z2956 113),(R Z4153 u14 14)⟩,⟨⟨(R u15 Z732 15),(R Z6103 u82 82),(R u15 Z732 15),(R u15 Z732 15)⟩,(R u104 Z2062 104),(R (R Z3225 u94 94) u118 118),(R Z4585 u62 62)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4982,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z6944 u118 118),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,(R Z2478 u40 40),Z3575⟩,⟨⟨(R Z294 u86 86),(R (R Z5186 u14 14) u62 62),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1443 u96 96),(R (R Z7292 u82 82) u118 118),(R Z1443 u96 96),(R Z1443 u96 96)⟩,(R u49 Z2706 49),Z3842⟩,⟨⟨(R u15 Z519 15),Z5758,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1873,(R (R Z7849 u110 110) u118 118),Z1873,Z1873⟩,(R u106 Z3008 106),Z4332⟩,⟨⟨(R u15 Z765 15),(R (R Z6331 u44 44) u108 108),(R u15 Z765 15),(R u15 Z765 15)⟩,(R u104 Z2078 104),(R u127 Z3253 127),(R Z4720 u62 62)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5025,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1264,(R (R Z7032 u110 110) u118 118),Z1264,Z1264⟩,(R u113 Z2534 113),Z3644⟩,⟨⟨Z349,(R Z5511 u26 26),Z349,Z349⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7474 u44 44) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u63 Z2826 63),(R Z3978 u14 14)⟩,⟨⟨(R Z588 u44 44),Z5805,(R Z588 u44 44),(R Z588 u44 44)⟩,Z1924,(R u127 Z3063 127),(R Z4412 u26 26)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z6679 u44 44) u108 108),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2135,(R u127 Z3298 127),(R (R Z4767 u14 14) u62 62)⟩⟩,⟨⟨⟨Z154,(R (R Z5102 u14 14) u26 26),Z154,Z154⟩,⟨(R Z1337 u94 94),(R Z7192 u82 82),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u113 Z2575 113),Z3688⟩,⟨⟨(R u1 Z414 1),(R Z5575 u26 26),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1770,(R Z7650 u118 118),Z1770,Z1770⟩,(R (R Z2883 u24 24) u40 40),(R Z4076 u29 29)⟩,⟨⟨(R u79 Z645 79),(R Z5871 u62 62),(R u79 Z645 79),(R u79 Z645 79)⟩,(R u104 Z1963 104),(R Z3120 u108 108),(R Z4478 u29 29)⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R Z6761 u82 82),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,(R Z2236 u108 108),Z3394,(R Z4867 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4964,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1082 22),(R Z6904 u82 82),(R u22 Z1082 22),(R u22 Z1082 22)⟩,(R (R (R Z2374 u14 14) u42 42) u62 62),Z3498⟩,⟨⟨(R u65 Z232 65),(R Z5154 u14 14),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1404,(R (R Z7268 u82 82) u110 110),Z1404,Z1404⟩,(R Z2671 u20 20),Z3764⟩,⟨⟨Z497,(R Z5670 u29 29),Z497,Z497⟩,⟨Z1822,(R (R Z7782 u44 44) u108 108),Z1822,Z1822⟩,(R (R (R Z2990 u26 26) u42 42) u62 62),(R Z4160 u14 14)⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z6175 u82 82),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,(R u104 Z2066 104),(R (R (R Z3229 u94 94) u110 110) u118 118),Z4604⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4998 u29 29),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1159 88),(R (R Z6996 u44 44) u108 108),(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R u49 Z2511 49),Z3616⟩,⟨⟨(R Z299 u86 86),(R Z5429 u26 26),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R Z1495 u94 94),(R (R Z7365 u44 44) u108 108),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u113 Z2743 113),Z3860⟩,⟨⟨(R u79 Z544 79),Z5766,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1896,Z3018,Z4360⟩,⟨⟨(R u79 Z785 79),(R (R Z6551 u44 44) u108 108),(R u79 Z785 79),(R u79 Z785 79)⟩,(R u104 Z2082 104),(R u127 Z3263 127),(R Z4737 u26 26)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5042,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1274,(R (R (R Z7048 u44 44) u82 82) u108 108),Z1274,Z1274⟩,(R u113 Z2540 113),Z3651⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5522 u26 26) u29 29),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7484 u110 110) u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z2841 127),Z4000⟩,⟨⟨Z599,Z5812,Z599,Z599⟩,Z1932,Z3093,(R Z4416 u26 26)⟩,⟨⟨(R Z938 u20 20),(R (R Z6687 u44 44) u108 108),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u106 Z2182 106),Z3319,(R (R Z4814 u26 26) u29 29)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z5107 u14 14) u26 26),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1343,(R Z7199 u82 82),Z1343,Z1343⟩,(R u49 Z2598 49),Z3703⟩,⟨⟨(R u65 Z434 65),(R Z5582 u26 26),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1789,(R (R (R Z7678 u44 44) u108 108) u110 110),Z1789,Z1789⟩,(R u104 (R u88 Z2904 88) 104),Z4092⟩,⟨⟨(R u79 Z658 79),Z5991,(R u79 Z658 79),(R u79 Z658 79)⟩,(R Z2001 u40 40),(R u63 Z3136 63),(R Z4492 u29 29)⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),Z6784,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,Z2241,Z3412,Z4872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4970 u26 26),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1086 22),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u22 Z1086 22),(R u22 Z1086 22)⟩,(R u63 (R u15 Z2421 15) 63),Z3517⟩,⟨⟨(R u22 Z250 22),(R Z5159 u14 14),(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1424,(R (R (R (R Z7283 u44 44) u82 82) u108 108) u110 110),Z1424,Z1424⟩,Z2687,Z3793⟩,⟨⟨(R u106 Z501 106),(R Z5683 u29 29),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u104 Z1850 104),(R Z7794 u118 118),(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R u106 Z2997 106),(R Z4180 u14 14)⟩,⟨⟨(R u79 Z747 79),(R Z6203 u82 82),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u104 Z2070 104),(R u63 Z3238 63),Z4636⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5012,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z7007 u118 118),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,(R u113 Z2526 113),Z3620⟩,⟨⟨(R u15 Z308 15),Z5465,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7429 u44 44) u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u22 Z2757 22),Z3866⟩,⟨⟨(R u79 Z555 79),(R Z5787 u62 62),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1905,(R u127 Z3045 127),(R (R Z4374 u26 26) u29 29)⟩,⟨⟨(R u79 Z791 79),Z6607,(R u79 Z791 79),(R u79 Z791 79)⟩,(R Z2104 u42 42),(R u63 Z3272 63),Z4749⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5049,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1286,(R (R Z7140 u44 44) u108 108),Z1286,Z1286⟩,(R u49 Z2545 49),Z3666⟩,⟨⟨Z390,(R Z5547 u26 26),Z390,Z390⟩,⟨Z1735,(R (R Z7607 u44 44) u108 108),Z1735,Z1735⟩,(R u127 Z2850 127),Z4020⟩,⟨⟨Z612,Z5824,Z612,Z612⟩,Z1942,(R Z3097 u44 44),Z4440⟩,⟨⟨(R u84 Z950 84),(R (R Z6726 u44 44) u108 108),(R u84 Z950 84),(R u84 Z950 84)⟩,(R (R u106 Z2187 106) u110 110),Z3325,(R (R Z4825 u26 26) u62 62)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R (R Z5114 u14 14) u26 26) u62 62),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1369,(R Z7228 u82 82),Z1369,Z1369⟩,(R u113 Z2623 113),Z3733⟩,⟨⟨(R u65 Z446 65),(R (R Z5586 u26 26) u62 62),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1799,(R Z7739 u118 118),Z1799,Z1799⟩,(R u49 Z2932 49),Z4112⟩,⟨⟨(R Z718 u94 94),(R Z6015 u110 110),(R Z718 u94 94),(R Z718 u94 94)⟩,(R u104 Z2009 104),(R u127 Z3154 127),(R Z4504 u29 29)⟩,⟨⟨Z1023,(R Z6827 u118 118),Z1023,Z1023⟩,Z2314,Z3434,Z4894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4977 u26 26),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u30 (R u22 Z1096 22) 30),(R Z6916 u82 82),(R u30 (R u22 Z1096 22) 30),(R u30 (R u22 Z1096 22) 30)⟩,(R u127 (R u79 Z2447 79) 127),Z3542⟩,⟨⟨Z282,(R (R Z5164 u14 14) u62 62),Z282,Z282⟩,⟨(R u84 Z1434 84),(R (R Z7287 u82 82) u110 110),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u84 Z2691 84),Z3829⟩,⟨⟨(R u106 Z505 106),Z5753,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u104 Z1857 104),(R (R (R Z7835 u44 44) u108 108) u118 118),(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z3004,(R Z4316 u26 26)⟩,⟨⟨(R u79 Z751 79),(R (R Z6219 u82 82) u110 110),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u104 Z2074 104),(R u127 Z3248 127),Z4680⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5019,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1235,(R (R Z7022 u44 44) u108 108),Z1235,Z1235⟩,(R u113 Z2530 113),Z3637⟩,⟨⟨(R u79 Z340 79),(R Z5480 u62 62),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1659,(R Z7451 u118 118),Z1659,Z1659⟩,(R u63 Z2808 63),Z3881⟩,⟨⟨Z565,Z5792,Z565,Z565⟩,Z1919,(R u127 Z3056 127),(R Z4392 u26 26)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6655 u44 44) u108 108),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u106 Z2110 106),(R u127 Z3292 127),(R Z4758 u14 14)⟩⟩,⟨⟨⟨Z139,(R Z5055 u62 62),Z139,Z139⟩,⟨Z1324,(R Z7173 u82 82),Z1324,Z1324⟩,(R u49 Z2549 49),Z3680⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z5557 u26 26),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u106 Z1752 106),(R (R (R Z7625 u44 44) u108 108) u118 118),(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z2860,(R Z4046 u62 62)⟩,⟨⟨(R Z616 u108 108),(R Z5834 u62 62),(R Z616 u108 108),(R Z616 u108 108)⟩,(R Z1948 u40 40),Z3110,Z4460⟩,⟨⟨Z961,(R Z6752 u82 82),Z961,Z961⟩,(R Z2214 u44 44),Z3352,(R Z4845 u29 29)⟩⟩,⟨⟨⟨Z189,(R (R Z5128 u14 14) u29 29),Z189,Z189⟩,⟨Z1388,(R (R (R Z7252 u44 44) u82 82) u108 108),Z1388,Z1388⟩,(R u113 Z2635 113),Z3746⟩,⟨⟨(R (R (R Z484 u14 14) u26 26) u42 42),Z5620,(R (R (R Z484 u14 14) u26 26) u42 42),(R (R (R Z484 u14 14) u26 26) u42 42)⟩,⟨Z1811,(R (R Z7754 u44 44) u108 108),Z1811,Z1811⟩,(R u113 Z2947 113),(R Z4140 u14 14)⟩,⟨⟨(R (R Z722 u94 94) u110 110),(R (R Z6082 u44 44) u108 108),(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,(R u104 Z2058 104),(R u127 Z3165 127),Z4560⟩,⟨⟨Z1065,(R Z6854 u118 118),Z1065,Z1065⟩,(R Z2342 u110 110),Z3463,(R Z4908 u14 14)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17867 ok17867)
