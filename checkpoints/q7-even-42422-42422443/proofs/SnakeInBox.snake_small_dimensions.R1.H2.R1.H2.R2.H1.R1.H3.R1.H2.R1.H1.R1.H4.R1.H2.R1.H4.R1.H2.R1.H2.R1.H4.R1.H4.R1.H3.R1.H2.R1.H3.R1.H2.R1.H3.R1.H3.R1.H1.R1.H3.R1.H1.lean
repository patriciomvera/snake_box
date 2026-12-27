import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s36350 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375377) (lf 9002641686692668473352) (lf 155653)) (node (lf 10805813397) (lf 95668450738220) (lf 9002776810074652622884) (lf 10805813397)) (node (lf 614467) (lf 85767544438812) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 1080981565830070358) (lf 1925227) (lf 1925227))) (node (node (lf 22541666230281) (lf 3522875) (lf 7453376393276635529224) (lf 22541666230281)) (node (lf 10773348923200854310916) (lf 107214598307894) (lf 118760410497062) (lf 10773348923200854310916)) (node (lf 16107815056) (lf 136347495268392) (lf 16107815056) (lf 16107815056)) (node (lf 1657395039200723048) (lf 860278798225293332) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13892706439) (lf 3228003) (lf 8117333081340843999244) (lf 13892706439)) (node (lf 11745452175) (lf 1135026965952036954) (lf 7748542335944778924082) (lf 11745452175)) (node (lf 138003407855771) (lf 864793387331960876) (lf 138003407855771) (lf 138003407855771)) (node (lf 66528306077753) (lf 122610043371558) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642899) (lf 89620398538776) (lf 9002758786880050085908) (lf 14429642899)) (node (lf 66524279136297) (lf 783709901133512728) (lf 8560199086184591867974) (lf 66524279136297)) (node (lf 1925351) (lf 963870382258569270) (lf 1925351) (lf 1925351)) (node (lf 16980484317) (lf 945864779774967878) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1204363) (lf 3473693) (lf 6789140484234552836104) (lf 1204363)) (node (lf 516111) (lf 13086916652) (lf 118760410480676) (lf 516111)) (node (lf 98531217821735768159698950) (lf 1116978477548273692) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 860278797419986952) (lf 1941613) (lf 1941613))) (node (node (lf 5033271307) (lf 3162443) (lf 1062968268442927112) (lf 5033271307)) (node (lf 819750800901554310) (lf 105564055633984) (lf 882803394908405802) (lf 819750800901554310)) (node (lf 981902380672499858) (lf 1080963973643681832) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852679251) (lf 118760074805268) (lf 7852679251) (lf 7852679251))) (node (node (lf 10805715085) (lf 3178869) (lf 909834886264209420) (lf 10805715085)) (node (lf 32439284424723) (lf 702640709391581200) (lf 118760410644536) (lf 32439284424723)) (node (lf 51133398229021) (lf 131948912148524) (lf 51133398229021) (lf 51133398229021)) (node (lf 136905641107641) (lf 1044940128319766570) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 101715094462601) (lf 89620666974236) (lf 8560117993903508357140) (lf 101715094462601)) (node (lf 16711622809) (lf 83569326522392) (lf 990910678834053194) (lf 16711622809)) (node (lf 7315693605) (lf 1080969471202000960) (lf 7315693605) (lf 7315693605)) (node (lf 2056431) (lf 990902975072010314) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13221568645) (lf 3309863) (lf 8707610875103090622472) (lf 13221568645)) (node (lf 8191210140627507527822) (lf 878301994572759086) (lf 8117513238520078680100) (lf 8191210140627507527822)) (node (lf 99739700883462732043010058) (lf 9150449837458353291292) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110016824881924623227781164) (lf 1004423672310235144) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 42332338626571) (lf 3195219) (lf 972858892767887372) (lf 42332338626571)) (node (lf 10920940896786378440712) (lf 113262784528460) (lf 7453376411968333201450) (lf 10920940896786378440712)) (node (lf 119311441748167) (lf 5637767208) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727597867123) (lf 107764958658596) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161191059) (lf 3416479) (lf 9002920912068589207564) (lf 14161191059)) (node (lf 16443138213) (lf 783705503087034384) (lf 1098997068683182136) (lf 16443138213)) (node (lf 139103053766813) (lf 138546787385388) (lf 139103053766813) (lf 139103053766813)) (node (lf 8255135803) (lf 1004411580903374904) (lf 8255135803) (lf 8255135803))) (node (node (lf 7969822190145161576584) (lf 89620667432988) (lf 7748542319452104507412) (lf 7969822190145161576584)) (node (lf 9224227823600260169882) (lf 837753099212242968) (lf 9003074072938827055186) (lf 9224227823600260169882)) (node (lf 7047274567) (lf 9298276011418640646208) (lf 7047274567) (lf 7047274567)) (node (lf 8658034753) (lf 120960775348316) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4765048839) (lf 3195187) (lf 7305739390291907379208) (lf 4765048839)) (node (lf 864779649611399312) (lf 1080971124630487086) (lf 7453250308979743342630) (lf 864779649611399312)) (node (lf 12249124504285601153036) (lf 9298140883638609985564) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175194347) (lf 122608700981260) (lf 16175194347) (lf 16175194347))) (node (node (lf 79174300680324) (lf 3490139) (lf 9002749775282748817420) (lf 79174300680324)) (node (lf 1053944578863022218) (lf 1117005970372755534) (lf 9003074050948594499626) (lf 1053944578863022218)) (node (lf 136354006220952) (lf 1135043453861691432) (lf 136354006220952) (lf 136354006220952)) (node (lf 8121147447) (lf 1098968476817285156) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312403) (lf 89619861700624) (lf 6125057704176870785044) (lf 10537312403)) (node (lf 101717107957927) (lf 9150449830861283524624) (lf 1098989372907094090) (lf 101717107957927)) (node (lf 1585320401457348640) (lf 1135002771931168814) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 14020102025499227619420) (lf 14497120351) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 8043618171440365453450) (lf 107215269134376) (lf 6789149506826970382372) (lf 8043618171440365453450)) (node (lf 516143) (lf 7896134288639582126104) (lf 516143) (lf 516143)) (node (lf 8121032807) (lf 136347495694412) (lf 8121032807) (lf 8121032807)) (node (lf 3252619) (lf 1099008064269221996) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 3522833) (lf 6567707497755597504520) (lf 286739)) (node (lf 10537312397) (lf 100060054863916) (lf 8707664933691781955620) (lf 10537312397)) (node (lf 1663171) (lf 1134992876326158364) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 1135039055815114848) (lf 7315742763) (lf 7315742763))) (node (node (lf 79790579942186610048679940) (lf 3440961) (lf 9002902895471056437256) (lf 79790579942186610048679940)) (node (lf 25841275035655) (lf 1135007172595253302) (lf 1098986072358944806) (lf 25841275035655)) (node (lf 63227757764691) (lf 95662612267048) (lf 63227757764691) (lf 63227757764691)) (node (lf 16175194349) (lf 107762072412180) (lf 16175194349) (lf 16175194349))) (node (node (lf 18143082815497) (lf 3211625) (lf 6789203536828359393292) (lf 18143082815497)) (node (lf 8781505959233624260750) (lf 138549404860512) (lf 8560235103986494619698) (lf 8781505959233624260750)) (node (lf 9224371956933029675162) (lf 105558217064492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872528070710259417144) (lf 1062972118746890278) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 7896026202252887867526) (lf 783715955561054232) (lf 8707628896098669903892) (lf 7896026202252887867526)) (node (lf 66524816023577) (lf 83568521183256) (lf 9002956972751445442630) (lf 66524816023577)) (node (lf 1990891) (lf 864793389479493690) (lf 1990891) (lf 1990891)) (node (lf 1056863) (lf 990900776048754758) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1597587) (lf 3408159) (lf 7748371176069194350600) (lf 1597587)) (node (lf 1319063) (lf 119859854393388) (lf 1098986072224727076) (lf 1319063)) (node (lf 963883583311200390) (lf 9297942725255005323292) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68726792478765) (lf 1004403881100640264) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9597722763) (lf 3293515) (lf 9003001974662858768392) (lf 9597722763)) (node (lf 8486322024707295297670) (lf 107215269298240) (lf 7305739408983605051434) (lf 8486322024707295297670)) (node (lf 64327672045651) (lf 102259682132008) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255332435) (lf 1044916484390248468) (lf 8255332435) (lf 8255332435))) (node (node (lf 1187977) (lf 3252619) (lf 1062957273595084812) (lf 1187977)) (node (lf 11289920815357025861650) (lf 702640712344371216) (lf 1098986073566904376) (lf 11289920815357025861650)) (node (lf 53332555767837) (lf 1135020364117164076) (lf 53332555767837) (lf 53332555767837)) (node (lf 136904835801273) (lf 107764958773298) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 119307817394325) (lf 107212853051420) (lf 945863683820109844) (lf 119307817394325)) (node (lf 32439015923739) (lf 783709903146827800) (lf 8560280153176907939914) (lf 32439015923739)) (node (lf 15638241477) (lf 981890277923520576) (lf 15638241477) (lf 15638241477)) (node (lf 2023647) (lf 1044957722653294666) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11074183301) (lf 3506473) (lf 7453250292487068925960) (lf 11074183301)) (node (lf 6509830173) (lf 878307492130979886) (lf 990910676283916324) (lf 6509830173)) (node (lf 129207314800843) (lf 963856087936237596) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135039063399416036) (lf 1098953083654234120) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 42333143965709) (lf 3342675) (lf 9002677717688710758412) (lf 42333143965709)) (node (lf 32438613270539) (lf 119859854393420) (lf 8560199070791429079082) (lf 32438613270539)) (node (lf 119311441649815) (lf 136347495530536) (lf 119311441649815) (lf 119311441649815)) (node (lf 13724936103172250681428) (lf 1004411579561197604) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14161240211) (lf 3359103) (lf 8707809035685718540300) (lf 14161240211)) (node (lf 2007225) (lf 79170474704912) (lf 909835989533933638) (lf 2007225)) (node (lf 138553297944732) (lf 819750795330633774) (lf 138553297944732) (lf 138553297944732)) (node (lf 16980598971) (lf 1044940129259290680) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107144219) (lf 1135014318951071772) (lf 8707773011286746021908) (lf 6107144219)) (node (lf 1532061) (lf 864774696439644184) (lf 1099005866923688040) (lf 1532061)) (node (lf 16577798375) (lf 117653516222540) (lf 16577798375) (lf 16577798375)) (node (lf 17249050873) (lf 129756868477023) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355786375) (lf 3359031) (lf 8117396129536604045320) (lf 13355786375)) (node (lf 417827) (lf 1135014320159031342) (lf 9002776811174164250662) (lf 417827)) (node (lf 12322920488879339913230) (lf 9298239962830412316700) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943823) (lf 945832893937762316) (lf 16040943823) (lf 16040943823))) (node (node (lf 1171471) (lf 3293533) (lf 882796795825274892) (lf 1171471)) (node (lf 59926403964941) (lf 131954482479188) (lf 891820490304831538) (lf 59926403964941)) (node (lf 51133398278219) (lf 95662612267052) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130791) (lf 1004400584578973734) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312389) (lf 878301992559493136) (lf 7305649324896429572116) (lf 10537312389)) (node (lf 100617327796375) (lf 1116971880478769168) (lf 1098993770953605202) (lf 100617327796375)) (node (lf 843877) (lf 864791189114060854) (lf 843877) (lf 843877)) (node (lf 139105067245805) (lf 122610312052828) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51129237020685) (lf 13086916648) (lf 8117315080136474017828) (lf 51129237020685)) (node (lf 1564847) (lf 8043744270026546003992) (lf 1564847) (lf 1564847)) (node (lf 66528037642281) (lf 113256140800078) (lf 66528037642281) (lf 66528037642281)) (node (lf 3318163) (lf 6051162634893771505672) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3326229) (lf 7453151213295266594824) (lf 1138821)) (node (lf 8117288054694580748428) (lf 105564055535660) (lf 972878685588095012) (lf 8117288054694580748428)) (node (lf 125357547602052) (lf 864776894657429532) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906726091) (lf 122610311200831) (lf 15906726091) (lf 15906726091))) (node (node (lf 79174032212100) (lf 3547567) (lf 8707773004689676255240) (lf 79174032212100)) (node (lf 56628540137479) (lf 927848738104918074) (lf 8560235097389424853030) (lf 56628540137479)) (node (lf 63228026183699) (lf 1135002771930857512) (lf 63228026183699) (lf 63228026183699)) (node (lf 16175177961) (lf 891794096455729172) (lf 16175177961) (lf 16175177961))) (node (node (lf 1224996691971784716) (lf 3285391) (lf 882806691430072332) (lf 1224996691971784716)) (node (lf 16174817425) (lf 1135043458626453624) (lf 1098997068280528946) (lf 16174817425)) (node (lf 53332555817045) (lf 981890277923356716) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905775456473) (lf 107764958707754) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 84626873552489231146975240) (lf 864780748853870616) (lf 7453286327881157722132) (lf 84626873552489231146975240)) (node (lf 12953526455) (lf 1134990677302902808) (lf 9003002008747719229510) (lf 12953526455)) (node (lf 1990819) (lf 102261024522298) (lf 1990819) (lf 1990819)) (node (lf 909407) (lf 1098987168514752575) (lf 909407) (lf 909407)))) (node (node (node (lf 1409359877) (lf 3195173) (lf 8707601867903835865096) (lf 1409359877)) (node (lf 1269911) (lf 131952334995500) (lf 8560181053094384680996) (lf 1269911)) (node (lf 7047012361) (lf 9150404801462079504412) (lf 7047012361) (lf 7047012361)) (node (lf 62129722466349) (lf 1004411577682149384) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11476787339) (lf 3457357) (lf 6051198665889813790732) (lf 11476787339)) (node (lf 31338833174537) (lf 105564055797824) (lf 8707691958588081111082) (lf 31338833174537)) (node (lf 1531287651155091538) (lf 105558217064488) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16443662547) (lf 1062954525352886292) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570207763) (lf 3449251) (lf 8117459182130410602508) (lf 5570207763)) (node (lf 8929061901273685835922) (lf 819734300642836496) (lf 9002902921859335503928) (lf 8929061901273685835922)) (node (lf 68725718556749) (lf 136347495596076) (lf 68725718556749) (lf 68725718556749)) (node (lf 9187586568371679461560) (lf 118760075051058) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 101715631349897) (lf 878301993364799516) (lf 1062957274131955732) (lf 101715631349897)) (node (lf 12550824091) (lf 7084369463003828371480) (lf 9003056054142271029322) (lf 12550824091)) (node (lf 15906676901) (lf 1135012667535818816) (lf 15906676901) (lf 15906676901)) (node (lf 9445859000902036996286) (lf 1099000918181838922) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1105927) (lf 3326251) (lf 6789203534629336137736) (lf 1105927)) (node (lf 4362346513) (lf 95668451049518) (lf 8560280132286187012132) (lf 4362346513)) (node (lf 1053955576127045770) (lf 1116978477548535836) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 138554573168868) (lf 666609717040283660) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 81000833945388945089052676) (lf 3408215) (lf 6789140486433576091660) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 136352529055820) (lf 8707809052178392956970) (lf 90068884478223274941366282)) (node (lf 8191327264458147414166) (lf 131948912214056) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104933028083) (lf 118758262431780) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 46731190542357) (lf 3506559) (lf 1062968268711362572) (lf 46731190542357)) (node (lf 2007189) (lf 783705505637187600) (lf 1044943978355294278) (lf 2007189)) (node (lf 794719) (lf 864786791067549742) (lf 794719) (lf 794719)) (node (lf 16846250171) (lf 122608835657798) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361547) (lf 13086588968) (lf 1044953870738718740) (lf 10537361547)) (node (lf 2072769) (lf 9150449835259330035736) (lf 9003074085033454960744) (lf 2072769)) (node (lf 16040911015) (lf 136347495596108) (lf 16040911015) (lf 16040911015)) (node (lf 17249018049) (lf 1044956066809110620) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13355901063) (lf 3506487) (lf 891820487486259208) (lf 13355901063)) (node (lf 1466531) (lf 878307492667850806) (lf 882806693174902822) (lf 1466531)) (node (lf 16040714439) (lf 105557411594280) (lf 16040714439) (lf 16040714439)) (node (lf 16040714415) (lf 1004423672578670604) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154239495) (lf 3408225) (lf 8560036924712169029644) (lf 3154239495)) (node (lf 1351139264859242508) (lf 117660831187030) (lf 990899682107162674) (lf 1351139264859242508)) (node (lf 121510733439179) (lf 837769590141796396) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577880247) (lf 107763280371750) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838675991) (lf 864770297789153296) (lf 8117306064141126238228) (lf 5838675991)) (node (lf 9076653869361651925142) (lf 702645107706527768) (lf 134154915709044) (lf 9076653869361651925142)) (node (lf 942183) (lf 9150449851752004452406) (lf 942183) (lf 942183)) (node (lf 16980599005) (lf 129755526979692) (lf 16980599005) (lf 16980599005))) (node (node (lf 10478164980977407000588) (lf 13087014952) (lf 6789167521225479897124) (lf 10478164980977407000588)) (node (lf 11806492703664705568800) (lf 9150666008041444212760) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136905372803303) (lf 119853210615892) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260681) (lf 882782501905465352) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138823) (lf 3473689) (lf 8707529810309797806088) (lf 1138823)) (node (lf 778273) (lf 113260637044780) (lf 9002839860469435924516) (lf 778273)) (node (lf 5839118407) (lf 963856087935975452) (lf 5839118407) (lf 5839118407)) (node (lf 16846250187) (lf 1004384089891045384) (lf 16846250187) (lf 16846250187))) (node (node (lf 1138699) (lf 3293511) (lf 8707809033486695284744) (lf 1138699)) (node (lf 88859811120682653817520134) (lf 107214866743354) (lf 8560280133385698639910) (lf 88859811120682653817520134)) (node (lf 102158438020455122562727954) (lf 927841584031383592) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17248952553) (lf 909808494965243924) (lf 17248952553) (lf 17248952553))) (node (node (lf 1187983) (lf 3457393) (lf 8560117989505461846028) (lf 1187983)) (node (lf 131954281660560) (lf 684626313297985552) (lf 9003074055346641010738) (lf 131954281660560)) (node (lf 51133398294605) (lf 1135012667535654956) (lf 51133398294605) (lf 51133398294605)) (node (lf 141303956283609) (lf 1004418177033715754) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10330428900450345598984) (lf 963877532842246168) (lf 7305739396888977145876) (lf 10330428900450345598984)) (node (lf 136902151184567) (lf 83567984345112) (lf 8117513259410799607882) (lf 136902151184567)) (node (lf 7315726437) (lf 927847081589702720) (lf 7315726437) (lf 7315726437)) (node (lf 2105583) (lf 945866978798223434) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2483200005) (lf 3326245) (lf 882796795556839432) (lf 2483200005)) (node (lf 1237135) (lf 136352529055788) (lf 972888581192892452) (lf 1237135)) (node (lf 1663051) (lf 864776895999770652) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623630630956) (lf 1004418174752014344) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624500363) (lf 3440975) (lf 882786900220477452) (lf 13624500363)) (node (lf 57728185999397) (lf 1080971125838446656) (lf 118760410529834) (lf 57728185999397)) (node (lf 47834326425623) (lf 1080969471201902632) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846315731) (lf 860278799299035172) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570453523) (lf 3187075) (lf 7748542315054057996300) (lf 5570453523)) (node (lf 1466533) (lf 79171279978512) (lf 8560235107285029503032) (lf 1466533)) (node (lf 105181121531399715726983244) (lf 119853210615852) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8389615707) (lf 107764488069176) (lf 8389615707) (lf 8389615707))) (node (node (lf 6789122479188201341064) (lf 89620667269148) (lf 8117459186528457113620) (lf 6789122479188201341064)) (node (lf 16845856923) (lf 8855256894083166552088) (lf 8560280157574954451026) (lf 16845856923)) (node (lf 9003074085041038983332) (lf 1116998268757999680) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 8658067553) (lf 1044950569250971730) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4764803079) (lf 3440943) (lf 8117369107938839773192) (lf 4764803079)) (node (lf 10805813393) (lf 981891932828155950) (lf 9003056033251550101540) (lf 10805813393)) (node (lf 51132458688525) (lf 1134992876326518812) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449960527) (lf 1004393985764278284) (lf 7449960527) (lf 7449960527))) (node (node (lf 86321394720907) (lf 3539287) (lf 972867688861040652) (lf 86321394720907)) (node (lf 129204361715851) (lf 981897981551394894) (lf 8560280135584721895466) (lf 129204361715851)) (node (lf 136903762043033) (lf 136347495694376) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712114405) (lf 1044925280483532836) (lf 16712114405) (lf 16712114405))) (node (node (lf 10182981046450943836164) (lf 878285499884830736) (lf 9003001976861882023948) (lf 10182981046450943836164)) (node (lf 31339772796967) (lf 7084387473004291375120) (lf 118760813396042) (lf 31339772796967)) (node (lf 1827035) (lf 95663954690094) (lf 1827035) (lf 1827035)) (node (lf 68727732084845) (lf 115461875818578) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698111123) (lf 107214597963816) (lf 8707908119275567382548) (lf 14698111123)) (node (lf 1564735) (lf 83569326784536) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266164902) (lf 119853210615884) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3187075) (lf 1062977062656868447) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1140924423) (lf 3359035) (lf 990899679288590344) (lf 1140924423)) (node (lf 10773096719422698307588) (lf 963877534855512118) (lf 8707691956389057855526) (lf 10773096719422698307588)) (node (lf 1966286) (lf 117653515894824) (lf 1966286) (lf 1966286)) (node (lf 13577380161132323242088) (lf 1062972117002059788) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892722831) (lf 3514795) (lf 882798994848563212) (lf 13892722831)) (node (lf 11142328850567594852390) (lf 119853210615843) (lf 7453376416366379712562) (lf 11142328850567594852390)) (node (lf 121510733373595) (lf 100062001020972) (lf 121510733373595) (lf 121510733373595)) (node (lf 9150697582724241866934) (lf 1004413778718703654) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10268893319) (lf 89619862126608) (lf 6789149498030877360148) (lf 10268893319)) (node (lf 35737953558569) (lf 702645111196188696) (lf 1062977068562481256) (lf 35737953558569)) (node (lf 1925349) (lf 1116992771199696950) (lf 1925349) (lf 1925349)) (node (lf 17249050845) (lf 134153572876383) (lf 17249050845) (lf 17249050845))) (node (node (lf 121506572230805) (lf 131954482479144) (lf 7748398213060121411620) (lf 121506572230805)) (node (lf 1581217) (lf 783712100156768284) (lf 1581217) (lf 1581217)) (node (lf 131957033582820) (lf 138546787385428) (lf 131957033582820) (lf 131957033582820)) (node (lf 3244301) (lf 972854494452875272) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 90119) (lf 3440913) (lf 6051198663690790535176) (lf 90119)) (node (lf 121506840682645) (lf 95662008287276) (lf 882803394505752612) (lf 121506840682645)) (node (lf 680003) (lf 85768349745180) (lf 680003) (lf 680003)) (node (lf 7449976939) (lf 9298276023513268551766) (lf 7449976939) (lf 7449976939))) (node (node (lf 1677860873) (lf 3350935) (lf 972886380290555912) (lf 1677860873)) (node (lf 125355399856260) (lf 1080963977066709046) (lf 990899681301856294) (lf 125355399856260)) (node (lf 1966224) (lf 138546786959400) (lf 1966224) (lf 1966224)) (node (lf 1657395039200706664) (lf 1004393986301149204) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13892968591) (lf 3260771) (lf 8560054939110678544396) (lf 13892968591)) (node (lf 16040452267) (lf 131952334995552) (lf 972888582132416562) (lf 16040452267)) (node (lf 138003407790235) (lf 102260219002924) (lf 138003407790235) (lf 138003407790235)) (node (lf 70926621024313) (lf 1004423674323501094) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12282159239) (lf 107212584583192) (lf 7453250299084138692628) (lf 12282159239)) (node (lf 66524279136281) (lf 819738698689347608) (lf 9002920943954426413126) (lf 66524279136281)) (node (lf 1990887) (lf 1080963973644025910) (lf 1990887) (lf 1990887)) (node (lf 9445872513900345131228) (lf 1004418178912763974) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1335435) (lf 3490077) (lf 882795696045195272) (lf 1335435)) (node (lf 778255) (lf 117658683621420) (lf 990899681167638564) (lf 778255)) (node (lf 127008023109831) (lf 1134992876326191132) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930667) (lf 1004393985495842824) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 2885804043) (lf 3195211) (lf 1098997065461956616) (lf 2885804043)) (node (lf 1035927981531652258) (lf 107215269232704) (lf 7453286339975785627690) (lf 1035927981531652258)) (node (lf 1089988771729391762) (lf 1116992771199516712) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7852679219) (lf 118757188689940) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187981) (lf 3228021) (lf 118760410284044) (lf 1187981)) (node (lf 63225878470707) (lf 702640709660016656) (lf 990899682509815864) (lf 63225878470707)) (node (lf 68725718605853) (lf 136347495530540) (lf 68725718605853) (lf 68725718605853)) (node (lf 141303956185305) (lf 1044957720505810986) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 119307280507017) (lf 107212853018652) (lf 8707691946493453205524) (lf 119307280507017)) (node (lf 136902151184537) (lf 1080947480969183256) (lf 1044953874362597450) (lf 136902151184537)) (node (lf 7852564517) (lf 1116998268757835840) (lf 7852564517) (lf 7852564517)) (node (lf 2056415) (lf 1004423676739420234) (lf 2056415) (lf 2056415)))) (node (node (node (lf 10000375941) (lf 3375401) (lf 6789167505832317108232) (lf 10000375941)) (node (lf 2214830105) (lf 837765199141748782) (lf 8560235096289913225252) (lf 2214830105)) (node (lf 99740291179273090748661770) (lf 9298023790048298139676) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104396091627) (lf 1062954524547579912) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 42333143932939) (lf 3227987) (lf 8117234002149041668108) (lf 42333143932939)) (node (lf 10920940896786378424328) (lf 5637767203) (lf 8707755008982864412714) (lf 10920940896786378424328)) (node (lf 135804250415315) (lf 117653516156968) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727597867093) (lf 107763146154020) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013723795) (lf 3441021) (lf 972892977628856332) (lf 12013723795)) (node (lf 16443138197) (lf 819734300642869264) (lf 8560280143281303289912) (lf 16443138197)) (node (lf 16913244378) (lf 1117024657037197356) (lf 16913244378) (lf 16913244378)) (node (lf 16980599027) (lf 118760075100216) (lf 16980599027) (lf 16980599027))) (node (node (lf 7969822190145161560200) (lf 107212853477404) (lf 972888580119150612) (lf 7969822190145161560200)) (node (lf 1581243) (lf 837753100017549336) (lf 1044956074325377116) (lf 1581243)) (node (lf 7047274535) (lf 963883575726948428) (lf 7047274535) (lf 7047274535)) (node (lf 8657969249) (lf 122610312216668) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 9597689991) (lf 3277107) (lf 7453313342881852227592) (lf 9597689991)) (node (lf 303139) (lf 1116988376039227438) (lf 972870989140803622) (lf 303139)) (node (lf 1495254456089550860) (lf 1080949679992864796) (lf 1495254456089550860) (lf 1495254456089550860)) (node (lf 16175194343) (lf 891789698409218060) (lf 16175194343) (lf 16175194343))) (node (node (lf 85771571798154) (lf 3178845) (lf 6272640659568023879692) (lf 85771571798154)) (node (lf 8633913991695749628042) (lf 1135020368882270286) (lf 882806693980209202) (lf 8633913991695749628042)) (node (lf 136354006220952) (lf 819750793317302316) (lf 136354006220952) (lf 136354006220952)) (node (lf 7986798647) (lf 860280998456541222) (lf 7986798647) (lf 7986798647))) (node (node (lf 86321931657349) (lf 783715955024183312) (lf 6272631656766815633428) (lf 86321931657349)) (node (lf 101717107859607) (lf 9298023783451228373008) (lf 118761350266962) (lf 101717107859607)) (node (lf 12987084341976450695200) (lf 7084387493895012302902) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 14020102025499227553884) (lf 14967046340) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1286173) (lf 13086851112) (lf 882796797435887652) (lf 1286173)) (node (lf 1581247) (lf 83569326850072) (lf 1581247) (lf 1581247)) (node (lf 66527500754985) (lf 138546787385420) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260675) (lf 1099008059235991647) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 548883) (lf 3178773) (lf 6789068426640514777096) (lf 548883)) (node (lf 121506572181645) (lf 102265520603180) (lf 9002812838871671652388) (lf 121506572181645)) (node (lf 1728707) (lf 783712100156801052) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 122606687084582) (lf 7181262891) (lf 7181262891))) (node (node (lf 84122371432583) (lf 3473729) (lf 7748542312855034740744) (lf 84122371432583)) (node (lf 30239321546759) (lf 1135014320695902262) (lf 7748524314949199642662) (lf 30239321546759)) (node (lf 47834460741651) (lf 95663954444328) (lf 47834460741651) (lf 47834460741651)) (node (lf 16175194345) (lf 122608701046804) (lf 16175194345) (lf 16175194345))) (node (node (lf 10035172900632860393480) (lf 3178861) (lf 882803392895139852) (lf 10035172900632860393480)) (node (lf 12953444497) (lf 138551552344160) (lf 990910677223440434) (lf 12953444497)) (node (lf 9224371956933029609626) (lf 927847081589604396) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775554793) (lf 1098983323579875366) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1253401) (lf 878297595049787416) (lf 9002776801278559600660) (lf 1253401)) (node (lf 66524279021593) (lf 83569326489624) (lf 1062968272603676742) (lf 66524279021593)) (node (lf 1925315) (lf 102261024456762) (lf 1925315) (lf 1925315)) (node (lf 1007735) (lf 1004423676470984774) (lf 1007735) (lf 1007735)))) (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 972867688592605192) (lf 7158066364012550996100)) (node (lf 1319055) (lf 10939531308) (lf 7748524313849688014884) (lf 1319055)) (node (lf 1035941177349128326) (lf 7084369465202851627036) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 59930564993069) (lf 107764958429192) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10403029131) (lf 3342667) (lf 8707908112678497615880) (lf 10403029131)) (node (lf 31338833174565) (lf 963875884313002048) (lf 7453313361573549899818) (lf 31338833174565)) (node (lf 51132995624981) (lf 102261024309288) (lf 51132995624981) (lf 51132995624981)) (node (lf 7718199347) (lf 1044940126843371540) (lf 7718199347) (lf 7718199347))) (node (node (lf 1319057) (lf 3375481) (lf 1098986070614114316) (lf 1319057)) (node (lf 12550856883) (lf 702640713149677584) (lf 7748524324844804292664) (lf 12550856883)) (node (lf 68725987057741) (lf 117653516222508) (lf 68725987057741) (lf 68725987057741)) (node (lf 9445854497302812360920) (lf 107764085678130) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 101715094446217) (lf 783715955829489692) (lf 118760410349588) (lf 101715094446217)) (node (lf 11585104751532957909018) (lf 783709903683698712) (lf 8707854105766852788298) (lf 11585104751532957909018)) (node (lf 15638241445) (lf 105559559405632) (lf 15638241445) (lf 15638241445)) (node (lf 2023615) (lf 1062972121162809418) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13221666949) (lf 3522857) (lf 972870987127537672) (lf 13221666949)) (node (lf 2214797329) (lf 95668450983982) (lf 1044953871812460580) (lf 2214797329)) (node (lf 120410416439435) (lf 981870486714155036) (lf 120410416439435) (lf 120410416439435)) (node (lf 131957302051044) (lf 1098983321566609416) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 42334217707533) (lf 3391829) (lf 6125057699778824273932) (lf 42334217707533)) (node (lf 58827831877675) (lf 6443073571) (lf 8707773023381373927466) (lf 58827831877675)) (node (lf 135804250415255) (lf 138546787221544) (lf 135804250415255) (lf 135804250415255)) (node (lf 13724918087124272316500) (lf 909817291058266148) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14161436819) (lf 3383707) (lf 9002956940865608237068) (lf 14161436819)) (node (lf 16443187365) (lf 79171280011280) (lf 945864786552963142) (lf 16443187365)) (node (lf 138553297944732) (lf 837765193303277614) (lf 138553297944732) (lf 138553297944732)) (node (lf 16846315739) (lf 1044957721445335096) (lf 16846315739) (lf 16846315739))) (node (node (lf 3959644171) (lf 2953117731) (lf 9002920916466635718676) (lf 3959644171)) (node (lf 2072763) (lf 864774696976515096) (lf 1099008065946943596) (lf 2072763)) (node (lf 15638257863) (lf 119852807913548) (lf 15638257863) (lf 15638257863)) (node (lf 17249050865) (lf 129757339123820) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208351879) (lf 3408183) (lf 8560117987306438590472) (lf 11208351879)) (node (lf 1351843) (lf 837769597188259894) (lf 882803394639970342) (lf 1351843)) (node (lf 13893198023) (lf 95660598984744) (lf 13893198023) (lf 13893198023)) (node (lf 16040943791) (lf 118760074739724) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154255887) (lf 3342685) (lf 7305658327697637818380) (lf 3154255887)) (node (lf 59926403915789) (lf 136352529055828) (lf 909834888814346290) (lf 59926403915789)) (node (lf 67626072694859) (lf 95663149137964) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130775) (lf 860288695038050342) (lf 16712130775) (lf 16712130775))) (node (node (lf 702645114753925252) (lf 837759150552727568) (lf 7453223277486374420500) (lf 702645114753925252)) (node (lf 135801968418983) (lf 79171280338960) (lf 120960776175708) (lf 135801968418983)) (node (lf 876645) (lf 864791189650931766) (lf 876645) (lf 876645)) (node (lf 139105067245789) (lf 127556503724136) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10477894764999764770828) (lf 117660831105064) (lf 8560036937906308562980) (lf 10477894764999764770828)) (node (lf 1581121) (lf 1080947480969609240) (lf 1581121) (lf 1581121)) (node (lf 7584161833) (lf 963883576398102606) (lf 7584161833) (lf 7584161833)) (node (lf 3326211) (lf 6124949611188743929864) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204357) (lf 3375385) (lf 972858892499451912) (lf 1204357)) (node (lf 270363) (lf 105557613084716) (lf 8117396144929766834212) (lf 270363)) (node (lf 125357547602052) (lf 85767007600668) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906726059) (lf 630578720997998600) (lf 15906726059) (lf 15906726059))) (node (node (lf 83572078723204) (lf 3162439) (lf 9002920909869565952008) (lf 83572078723204)) (node (lf 88858040197222780681601030) (lf 107214866645050) (lf 8707809049979369701414) (lf 88858040197222780681601030)) (node (lf 102158438020456222141603906) (lf 837769590141796392) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175177961) (lf 1004411578487455764) (lf 16175177961) (lf 16175177961))) (node (node (lf 1224996691971784712) (lf 3375473) (lf 7305739392490930634764) (lf 1224996691971784712)) (node (lf 12886327440) (lf 684626310882066448) (lf 8560280139982768406578) (lf 12886327440)) (node (lf 53332555817037) (lf 105559559241772) (lf 53332555817037) (lf 53332555817037)) (node (lf 136905775456441) (lf 107763548807210) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10330320810210796666888) (lf 89620398833688) (lf 8560090972305744085012) (lf 10330320810210796666888)) (node (lf 12416639129) (lf 783709901133545496) (lf 8707908146763358076998) (lf 12416639129)) (node (lf 1597603) (lf 1080966172667281466) (lf 1597603) (lf 1597603)) (node (lf 115457138689183988937637950) (lf 1098987173548294214) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 2483101701) (lf 3227941) (lf 9002749773083725561864) (lf 2483101701)) (node (lf 1269903) (lf 131948912074796) (lf 8707755005684329529380) (lf 1269903)) (node (lf 22012280840) (lf 837755297698627612) (lf 22012280840) (lf 22012280840)) (node (lf 68726792429613) (lf 909832137216704520) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13624270987) (lf 3539277) (lf 6124985642184786214924) (lf 13624270987)) (node (lf 57728185999399) (lf 105559559266368) (lf 9002839863767970807850) (lf 57728185999399)) (node (lf 1531287651155091476) (lf 927847081589604392) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 16443662515) (lf 1062972117538930708) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422740499) (lf 3473785) (lf 8560181039900245147660) (lf 3422740499)) (node (lf 1515699) (lf 864770297587630096) (lf 972888582535069752) (lf 1515699)) (node (lf 51132995575837) (lf 138546787287084) (lf 51132995575837) (lf 51132995575837)) (node (lf 9445854497302006923448) (lf 1004423675128807474) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 119307817394313) (lf 837759151358033948) (lf 1098986071150985236) (lf 119307817394313)) (node (lf 16845856947) (lf 819738700165857304) (lf 9003074068540780544074) (lf 16845856947)) (node (lf 16443547845) (lf 981890278326222912) (lf 16443547845) (lf 16443547845)) (node (lf 2105473) (lf 118761349439570) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1006706695) (lf 3391789) (lf 882803392626704392) (lf 1006706695)) (node (lf 6509830161) (lf 95663149309998) (lf 8707854084876131860516) (lf 6509830161)) (node (lf 1053962173196812426) (lf 1134992876326453276) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1957999) (lf 1004384090159480844) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 3424599) (lf 882795696313630732) (lf 81000834017446539126980612)) (node (lf 90068884532266470469812234) (lf 138551552344140) (lf 1044953872215113770) (lf 90068884532266470469812234)) (node (lf 9076798002144061571222) (lf 136347495596072) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712114419) (lf 990882084351082532) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182728842672787832836) (lf 3539327) (lf 1098997065730392076) (lf 10182728842672787832836)) (node (lf 16443023509) (lf 7084369458605781860368) (lf 1062958376864809030) (lf 16443023509)) (node (lf 778331) (lf 864786791604420654) (lf 778331) (lf 778331)) (node (lf 16846119099) (lf 111063829307466) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550643867) (lf 95668450738216) (lf 1062968269248233492) (lf 12550643867)) (node (lf 16980123805) (lf 9298023787849274884120) (lf 16980123805) (lf 16980123805)) (node (lf 16577781959) (lf 138546787287116) (lf 16577781959) (lf 16577781959)) (node (lf 17248952513) (lf 1044957723861254236) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13356032135) (lf 3522871) (lf 909834885995773960) (lf 13356032135)) (node (lf 1351717) (lf 107214598144054) (lf 972878685722312742) (lf 1351717)) (node (lf 13893165199) (lf 5100634152) (lf 13893165199) (lf 13893165199)) (node (lf 1974385) (lf 1044940126306500620) (lf 1974385) (lf 1974385))) (node (node (lf 5301985295) (lf 3440993) (lf 8707610877302113878028) (lf 5301985295)) (node (lf 1433647) (lf 1080981571400237142) (lf 1044942877635706930) (lf 1433647)) (node (lf 138003542139091) (lf 864791188308672556) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577781975) (lf 122608701194278) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691175955) (lf 878307490117713936) (lf 8560027921910960783380) (lf 3691175955)) (node (lf 9076653869361651826838) (lf 7084252369413516525592) (lf 1044956072983199836) (lf 9076653869361651826838)) (node (lf 942187) (lf 9298023804341949300790) (lf 942187) (lf 942187)) (node (lf 141304224719069) (lf 129755526299743) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10478164982626875768844) (lf 131948911853603) (lf 882798996459175972) (lf 10478164982626875768844)) (node (lf 1441222253865320480) (lf 9298239960631389061144) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 136905372803301) (lf 1135026961187029076) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293449) (lf 7305541231908302716936) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 9002677715489687502856) (lf 1204359)) (node (lf 221207) (lf 113262784528428) (lf 891820489365307428) (lf 221207)) (node (lf 6912925767) (lf 981870486713892892) (lf 6912925767) (lf 6912925767)) (node (lf 16846250155) (lf 860277697908342792) (lf 16846250155) (lf 16846250155))) (node (node (lf 1006739467) (lf 3342663) (lf 9002956938666584981512) (lf 1006739467)) (node (lf 100617059360903) (lf 1080971125435793466) (lf 8707908129171172032550) (lf 100617059360903)) (node (lf 102158438020456222074355730) (lf 100061195714600) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1974505) (lf 1004413777510744084) (lf 1974505) (lf 1974505))) (node (node (lf 88520417976457) (lf 3482023) (lf 8707691942095406694412) (lf 88520417976457)) (node (lf 131954281660560) (lf 684626313834856464) (lf 891820490707484728) (lf 131954281660560)) (node (lf 68725718605909) (lf 5637767212) (lf 68725718605909) (lf 68725718605909)) (node (lf 141303956283577) (lf 118760074985514) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10330428900450345582600) (lf 89620398997528) (lf 7453313349478921994260) (lf 10330428900450345582600)) (node (lf 136901614297241) (lf 927825091356885016) (lf 8560235117180634153034) (lf 136901614297241)) (node (lf 7852597349) (lf 105558754033728) (lf 7852597349) (lf 7852597349)) (node (lf 2105567) (lf 118760813355082) (lf 2105567) (lf 2105567)))) (node (node (node (lf 9463472261) (lf 3162407) (lf 972868788104249352) (lf 9463472261)) (node (lf 1564823) (lf 138549404860460) (lf 8117477209723059650596) (lf 1564823)) (node (lf 50033081294923) (lf 8043645193033766928412) (lf 50033081294923) (lf 50033081294923)) (node (lf 110016382146554406048989228) (lf 118760074706952) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7453250302387237781643) (lf 3457359) (lf 7305577262904345001996) (lf 7453250302387237781643)) (node (lf 57727112224777) (lf 1116998271643877440) (lf 990899681570291754) (lf 57727112224777)) (node (lf 12617996332616565440534) (lf 1116998268757737512) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16846315699) (lf 1004393987374891044) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 3219847) (lf 972888579582279692) (lf 10134659219)) (node (lf 1466517) (lf 1080943082922639376) (lf 990910677626093624) (lf 1466517)) (node (lf 105180088500219139439820828) (lf 1135026961187029036) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8389615675) (lf 107764958822456) (lf 8389615675) (lf 8389615675))) (node (node (lf 7969714099905612644488) (lf 107212853379100) (lf 8560181044298291658772) (lf 7969714099905612644488)) (node (lf 102816351084699) (lf 9150404799263056248856) (lf 8707854110164899299410) (lf 102816351084699)) (node (lf 1892455) (lf 1135012667535917120) (lf 1892455) (lf 1892455)) (node (lf 8658067521) (lf 1044957723190165586) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2617368583) (lf 3457327) (lf 8560090965708674318344) (lf 2617368583)) (node (lf 10805780625) (lf 95668451147822) (lf 9003074047650059616292) (lf 10805780625)) (node (lf 59928551710733) (lf 8043744272225569259548) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449960495) (lf 1004403881369075724) (lf 7449960495) (lf 7449960495))) (node (node (lf 86321394720901) (lf 3359067) (lf 8117306059743079727116) (lf 86321394720901)) (node (lf 837765199679471754) (lf 113260637192270) (lf 8707854088174666743850) (lf 837765199679471754)) (node (lf 16644776150) (lf 138546787385384) (lf 16644776150) (lf 16644776150)) (node (lf 1135043461982863588) (lf 1044957720103157796) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10182981046451145187332) (lf 878287698908119056) (lf 8707908114877520871436) (lf 10182981046451145187332)) (node (lf 93696104730989123407855638) (lf 864770298393133072) (lf 990902981850005578) (lf 93696104730989123407855638)) (node (lf 1827031) (lf 1080959575597350958) (lf 1827031) (lf 1827031)) (node (lf 70926889558125) (lf 115461875032146) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12550627467) (lf 107214866432040) (lf 9003056024455457079316) (lf 12550627467)) (node (lf 532543) (lf 1080947480969445400) (lf 532543) (lf 532543)) (node (lf 1908841) (lf 1080983764853276748) (lf 1908841) (lf 1908841)) (node (lf 3195139) (lf 1062977070374420584) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1677795335) (lf 3391803) (lf 1044942874817134600) (lf 1677795335)) (node (lf 10773348923201055662114) (lf 981884785264377910) (lf 891820489499525158) (lf 10773348923201055662114)) (node (lf 1687696) (lf 119852807585832) (lf 1687696) (lf 1687696)) (node (lf 13577380161132323242088) (lf 1098955282677751820) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222795) (lf 3539297) (lf 7305676342096147333132) (lf 11745222795)) (node (lf 11142328850567594852366) (lf 119859854442586) (lf 7748524321546269409330) (lf 11142328850567594852366)) (node (lf 138003542139035) (lf 1080963973643681836) (lf 138003542139035) (lf 138003542139035)) (node (lf 2039929) (lf 945860936248999974) (lf 2039929) (lf 2039929))) (node (node (lf 12282175639) (lf 107212048171024) (lf 882796796362145812) (lf 12282175639)) (node (lf 35737953558553) (lf 8855139800492854706200) (lf 1099005865581510760) (lf 35737953558553)) (node (lf 1990885) (lf 1135007169977614390) (lf 1990885) (lf 1990885)) (node (lf 139104664527069) (lf 134155385471092) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10537361549) (lf 136350381572136) (lf 972870989006585892) (lf 10537361549)) (node (lf 2105537) (lf 819740897712603164) (lf 2105537) (lf 2105537)) (node (lf 136355080093924) (lf 1117024657037197396) (lf 136355080093924) (lf 136355080093924)) (node (lf 3260685) (lf 8117197971152999383048) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 155655) (lf 3457297) (lf 6124985639985762959368) (lf 155655)) (node (lf 10805813389) (lf 107214061027372) (lf 972875387053162532) (lf 10805813389)) (node (lf 1614019) (lf 1080949679992406044) (lf 1614019) (lf 1614019)) (node (lf 8255283307) (lf 1135026961187078234) (lf 8255283307) (lf 8255283307))) (node (node (lf 2751602697) (lf 3375425) (lf 8117459179931387346952) (lf 2751602697)) (node (lf 1368103) (lf 1080971125167358006) (lf 1044942876830400550) (lf 1368103)) (node (lf 1728595) (lf 819750793317302312) (lf 1728595) (lf 1728595)) (node (lf 132507192107241) (lf 1004396185324437524) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187857) (lf 3309923) (lf 8707628891700623392780) (lf 1187857)) (node (lf 11745419407) (lf 131954482479200) (lf 8560199075189475590194) (lf 11745419407)) (node (lf 9224371956933029675210) (lf 102261024309292) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872528070710259515496) (lf 1044940128051331110) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14429642887) (lf 89620398571544) (lf 972870987932844052) (lf 14429642887)) (node (lf 35737953443865) (lf 864774695634141208) (lf 8560235114981610897478) (lf 35737953443865)) (node (lf 1892547) (lf 1116992771199860790) (lf 1892547) (lf 1892547)) (node (lf 1056887) (lf 118760544919622) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1597579) (lf 3522845) (lf 7305649318299359805448) (lf 1597579)) (node (lf 86441664369572614215221262) (lf 117660831105068) (lf 1044942876696182820) (lf 86441664369572614215221262)) (node (lf 118211393151111) (lf 783712102170083356) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129722712141) (lf 1004396184519131144) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5033287691) (lf 3244363) (lf 8560280116893024223240) (lf 5033287691)) (node (lf 1035923583015338118) (lf 927847087293972544) (lf 9002812842170206535722) (lf 1035923583015338118)) (node (lf 1089990970752647314) (lf 1135007169977434152) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986896979) (lf 122610043224084) (lf 7986896979) (lf 7986896979))) (node (node (lf 10805715081) (lf 3277173) (lf 990899679557025804) (lf 10805715081)) (node (lf 11289668611578869858322) (lf 7084252365015470014480) (lf 1044942878038360120) (lf 11289668611578869858322)) (node (lf 53332555767885) (lf 138546787221548) (lf 53332555767885) (lf 53332555767885)) (node (lf 141303956185273) (lf 1062972119015325738) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 119309428007063) (lf 89620667007004) (lf 891820488291565588) (lf 119309428007063)) (node (lf 1116998273120780440) (lf 1116976278525018136) (lf 1062968272872112202) (lf 1116998273120780440)) (node (lf 15906709733) (lf 1135012667535753280) (lf 15906709733) (lf 15906709733)) (node (lf 2056383) (lf 1044946177043005514) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11074117765) (lf 3424553) (lf 882798994580127752) (lf 11074117765)) (node (lf 2214830097) (lf 878304193596047406) (lf 8707809048879858073636) (lf 2214830097)) (node (lf 99740291233316286277107722) (lf 927827290380402716) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 139104396091621) (lf 1062924286098661384) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 24740152582149) (lf 3277139) (lf 8559955859918876213260) (lf 24740152582149)) (node (lf 1400875) (lf 13086916684) (lf 7748542331546732412970) (lf 1400875)) (node (lf 119311441748119) (lf 6443073576) (lf 119311441748119) (lf 119311441748119)) (node (lf 112434676557187077582389332) (lf 122608701177892) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161207443) (lf 3506557) (lf 8117513225325939146764) (lf 14161207443)) (node (lf 1515685) (lf 864770297587662864) (lf 8707908139066776682552) (lf 1515685)) (node (lf 14832844956) (lf 1135039055815114796) (lf 14832844956) (lf 14832844956)) (node (lf 16980599019) (lf 122610043519032) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269787) (lf 1080971123422527516) (lf 8117477200926966628372) (lf 1269787)) (node (lf 12953542813) (lf 8855274908481676066840) (lf 1062970472834891868) (lf 12953542813)) (node (lf 6912794663) (lf 981897974504865868) (lf 6912794663) (lf 6912794663)) (node (lf 8657969217) (lf 127558315868264) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 10134560903) (lf 3309875) (lf 7748461248061741924360) (lf 10134560903)) (node (lf 319523) (lf 1116999921649516590) (lf 8560054953404329705510) (lf 319523)) (node (lf 1695823) (lf 1134992876326617116) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 1004411577950584844) (lf 16175194319) (lf 16175194319))) (node (node (lf 85771370446980) (lf 3244381) (lf 6567788564747913576460) (lf 85771370446980)) (node (lf 24741897609229) (lf 119859854393428) (lf 972878686527619122) (lf 24741897609229)) (node (lf 16644776088) (lf 837765192095219756) (lf 16644776088) (lf 16644776088)) (node (lf 7986667575) (lf 1004396186532397094) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537345173) (lf 878297594512916496) (lf 6789140490831622602772) (lf 10537345173)) (node (lf 135802102669479) (lf 79170474967056) (lf 990907379896516690) (lf 135802102669479)) (node (lf 12987084341976450695200) (lf 837769591886659638) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 14020088513050675347548) (lf 120959433957468) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15944730714125) (lf 113262784528424) (lf 7453232293481722200100) (lf 15944730714125)) (node (lf 1564859) (lf 1080947480969510936) (lf 1564859) (lf 1564859)) (node (lf 7047274537) (lf 1117024657037197388) (lf 7047274537) (lf 7047274537)) (node (lf 3285391) (lf 1099008066416705644) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277077) (lf 882786899952041992) (lf 77978150488493595035746308)) (node (lf 14832345237) (lf 102259078152236) (lf 882806693040685092) (lf 14832345237)) (node (lf 15302435010) (lf 819740897712635932) (lf 15302435010) (lf 15302435010)) (node (lf 16040960235) (lf 13154902111) (lf 16040960235) (lf 16040960235))) (node (node (lf 684626317392527492) (lf 3506497) (lf 972888579313844232) (lf 684626317392527492)) (node (lf 56628540153895) (lf 878307492936286266) (lf 8707755006783841157158) (lf 56628540153895)) (node (lf 63228026200147) (lf 1080959575597105192) (lf 63228026200147) (lf 63228026200147)) (node (lf 16175194345) (lf 891794094777950228) (lf 16175194345) (lf 16175194345))) (node (node (lf 10035172900632860393480) (lf 3244397) (lf 972875385442549772) (lf 10035172900632860393480)) (node (lf 16174817455) (lf 1117024662070427760) (lf 1044953872751984690) (lf 16174817455)) (node (lf 9224371956382669815962) (lf 105558753935404) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775554777) (lf 1099000915765919782) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 13745439023113) (lf 878301993096364056) (lf 882803393432010772) (lf 13745439023113)) (node (lf 11511056563710617518104) (lf 1080947480969150488) (lf 1098997069622706246) (lf 11511056563710617518104)) (node (lf 1925283) (lf 1080966172667117626) (lf 1925283) (lf 1925283)) (node (lf 1007727) (lf 1062958370959122502) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1089541) (lf 3522847) (lf 8117306057544056471560) (lf 1089541)) (node (lf 1564833) (lf 13087014956) (lf 972886382169604132) (lf 1564833)) (node (lf 1035945575395639430) (lf 819740899189112860) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930637) (lf 107761267105800) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11476770955) (lf 3375437) (lf 9003056017858387312648) (lf 11476770955)) (node (lf 22542605918217) (lf 963877535526600768) (lf 972878685990748202) (lf 22542605918217)) (node (lf 64327135158293) (lf 1080966172666970152) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577896691) (lf 1044916484390510612) (lf 16577896691) (lf 16577896691))) (node (node (lf 1204243) (lf 3408249) (lf 7748524300655548481548) (lf 1204243)) (node (lf 12282388627) (lf 9150287701274697891856) (lf 972886383511781432) (lf 12282388627)) (node (lf 53332555702301) (lf 6443139116) (lf 53332555702301) (lf 53332555702301)) (node (lf 9445854497302812360888) (lf 122608701292594) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 119307280490633) (lf 878297595318222876) (lf 990899680093896724) (lf 119307280490633)) (node (lf 11585104751532957843482) (lf 783709904489005080) (lf 9003002010946742485066) (lf 11585104751532957843482)) (node (lf 16443613413) (lf 1080969471202066496) (lf 16443613413) (lf 16443613413)) (node (lf 1958111) (lf 1098989372571549770) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13221798021) (lf 3162411) (lf 8560054936911655288840) (lf 13221798021)) (node (lf 4362346521) (lf 107214061273134) (lf 1062968270321975332) (lf 4362346521)) (node (lf 1053962173398212802) (lf 85768350040092) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 138554573168874) (lf 1098953083654496264) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 42334217805837) (lf 3424597) (lf 6272631652368769122316) (lf 42334217805837)) (node (lf 32438747488267) (lf 13087014988) (lf 9002920928561263624234) (lf 32438747488267)) (node (lf 135804116066455) (lf 117653516222504) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724936101522781798484) (lf 945846088077295652) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1220629) (lf 3408255) (lf 990910674673303564) (lf 1220629)) (node (lf 1351829) (lf 1080943082922672144) (lf 118760544960582) (lf 1351829)) (node (lf 16913244316) (lf 837765193840148526) (lf 16913244316) (lf 16913244316)) (node (lf 16846315707) (lf 108864806051910) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107389979) (lf 10939105320) (lf 8560235087493820203028) (lf 6107389979)) (node (lf 16980074653) (lf 864774697781821464) (lf 8707908158857985982556) (lf 16980074653)) (node (lf 15638257831) (lf 6443139148) (lf 15638257831) (lf 15638257831)) (node (lf 17249050817) (lf 134154915668084) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13355835527) (lf 3424567) (lf 8707691939896383438856) (lf 13355835527)) (node (lf 1368227) (lf 878304194132918326) (lf 8707664934791293583398) (lf 1368227)) (node (lf 16040714443) (lf 100059182366760) (lf 16040714443) (lf 16040714443)) (node (lf 16040911055) (lf 118756651819020) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301739535) (lf 3318163) (lf 7748380185467472363532) (lf 5301739535)) (node (lf 1351139264859291684) (lf 138551552344148) (lf 945863685833375794) (lf 1351139264859291684)) (node (lf 104576584825608357357961242) (lf 95663954444332) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130743) (lf 1004403883113906214) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 878304191582781456) (lf 7748371182666264117268) (lf 1237015)) (node (lf 7010591510958326464662) (lf 1116971880478933008) (lf 127557845942376) (lf 7010591510958326464662)) (node (lf 942181) (lf 864791190456238134) (lf 942181) (lf 942181)) (node (lf 16980599029) (lf 127556503011423) (lf 16980599029) (lf 16980599029))) (node (node (lf 10478164982626875818004) (lf 119859854393384) (lf 8707610890496253411364) (lf 10478164982626875818004)) (node (lf 1441187619047669792) (lf 1116976278525444120) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 8121032745) (lf 9298276019115222040654) (lf 8121032745) (lf 8121032745)) (node (lf 3178761) (lf 6272523563778688778248) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335429) (lf 3408153) (lf 8117233999950018412552) (lf 1335429)) (node (lf 270359) (lf 107215269134380) (lf 8560118002699601379364) (lf 270359)) (node (lf 125357547602052) (lf 927827290380140572) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943819) (lf 860268901815189512) (lf 16040943819) (lf 16040943819))) (node (node (lf 83572548509830) (lf 3211591) (lf 8117513223126915891208) (lf 83572548509830)) (node (lf 88859811120685952419553314) (lf 963877535123947578) (lf 1044953871946678310) (lf 88859811120685952419553314)) (node (lf 102157552558725185994768402) (lf 864791188308672552) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17248952557) (lf 909808493555867668) (lf 17248952557) (lf 17248952557))) (node (node (lf 1224996691971768328) (lf 3408241) (lf 7748461250260765179916) (lf 1224996691971768328)) (node (lf 16107700398) (lf 684626311150501904) (lf 8707908135768241799218) (lf 16107700398)) (node (lf 68725987057755) (lf 1080969471201902636) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905775325369) (lf 122608701227050) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10330428900450345598996) (lf 927848735823216664) (lf 8707664924895688933396) (lf 10330428900450345598996)) (node (lf 16711622839) (lf 819738698689380376) (lf 9003056051943247773766) (lf 16711622839)) (node (lf 8929278100447367282850) (lf 1135009369001033786) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105595) (lf 1098987168514957382) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1409392645) (lf 3260709) (lf 6272640657369000624136) (lf 1409392645)) (node (lf 1564827) (lf 131954482479148) (lf 9002902910864219226148) (lf 1564827)) (node (lf 180326886850568) (lf 837755299040804892) (lf 180326886850568) (lf 180326886850568)) (node (lf 68726792233005) (lf 909801897895477256) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11476885643) (lf 3359055) (lf 6272559594774731063308) (lf 11476885643)) (node (lf 57727112241161) (lf 107215269396544) (lf 891820489767960618) (lf 57727112241161)) (node (lf 1761367) (lf 105558753935400) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 1098983322371915796) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570224147) (lf 3506553) (lf 8707754992490189996044) (lf 5570224147)) (node (lf 12416606373) (lf 79169937801232) (lf 8560199078488010473528) (lf 12416606373)) (node (lf 68725718556701) (lf 117654187327532) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445854496202495295672) (lf 1044957721042681906) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 119309428072601) (lf 878304192388087836) (lf 7453376399873705295892) (lf 119309428072601)) (node (lf 12550758555) (lf 819738700702728216) (lf 990910679370924114) (lf 12550758555)) (node (lf 16443547813) (lf 8855419045659984740416) (lf 16443547813) (lf 16443547813)) (node (lf 8658067577) (lf 122610043732050) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1543577607) (lf 3359023) (lf 7453286321284087955464) (lf 1543577607)) (node (lf 6510092321) (lf 963865988708352046) (lf 9003001990056021557284) (lf 6510092321)) (node (lf 8634058124478159274122) (lf 981870486714220572) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 738667311078342668) (lf 7584211023) (lf 7584211023))) (node (node (lf 81000834017453136196747268) (lf 3473751) (lf 7305649320498383061004) (lf 81000834017453136196747268)) (node (lf 102816082649227) (lf 113262784577614) (lf 1062968270724628522) (lf 102816082649227)) (node (lf 9076798002144061472918) (lf 138546787287080) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104933028069) (lf 1004423674189283364) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10182981046451145187346) (lf 13086556195) (lf 8560280119092047478796) (lf 10182981046451145187346)) (node (lf 1098979476094877844) (lf 819734303461523472) (lf 1098987173883838534) (lf 1098979476094877844)) (node (lf 778327) (lf 864786792409727022) (lf 778327) (lf 778327)) (node (lf 9298289549712696230074) (lf 111063828521034) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698127515) (lf 107214061027368) (lf 8560280123490093989908) (lf 14698127515)) (node (lf 2072733) (lf 83568521478168) (lf 2072733) (lf 2072733)) (node (lf 16577781927) (lf 981902372551442508) (lf 16577781927) (lf 16577781927)) (node (lf 1157563659344281792) (lf 1062972122370768988) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 7305658333200028598407) (lf 3211577) (lf 945863683014803464) (lf 7305658333200028598407)) (node (lf 24741763391493) (lf 927841589735833654) (lf 8117396146029278461990) (lf 24741763391493)) (node (lf 8781650092016033906830) (lf 113254932512808) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946281) (lf 1044912086343999500) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731956871) (lf 3473761) (lf 9002758782482003574796) (lf 9731956871)) (node (lf 25841409253391) (lf 1117010368419266646) (lf 1062957276145221682) (lf 25841409253391)) (node (lf 121510733439131) (lf 100060658843692) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577781943) (lf 891817740720455718) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838921751) (lf 107212048072720) (lf 8707601874500905631764) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 702645109854011416) (lf 1062970471492714588) (lf 9076653868811560468630)) (node (lf 106994141370981130044981282) (lf 100061195894838) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050869) (lf 129757338959980) (lf 17249050869) (lf 17249050869))) (node (node (lf 86322065875085) (lf 131952334995496) (lf 7305676355290286866468) (lf 86322065875085)) (node (lf 1581241) (lf 9298275989428408090648) (lf 1581241) (lf 1581241)) (node (lf 1117024664621465828) (lf 131948912312404) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3178765) (lf 7453115184498247565320) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335431) (lf 3375389) (lf 6125057697579801018376) (lf 1335431)) (node (lf 221199) (lf 10939433004) (lf 909834887874822180) (lf 221199)) (node (lf 5839052807) (lf 85768349777948) (lf 5839052807) (lf 5839052807)) (node (lf 15772246187) (lf 738665112055087112) (lf 15772246187) (lf 15772246187))) (node (node (lf 1812045835) (lf 3424585) (lf 990910674404868104) (lf 1812045835)) (node (lf 127005875364007) (lf 1116999922454822970) (lf 9003056034351061729318) (lf 127005875364007)) (node (lf 133605361377491) (lf 963870381587218472) (lf 133605361377491) (lf 133605361377491)) (node (lf 2105585) (lf 945837291984273428) (lf 2105585) (lf 2105585))) (node (node (lf 9731940489) (lf 3506545) (lf 9002839847275296391180) (lf 9731940489)) (node (lf 16107700368) (lf 684626314640162832) (lf 909834889216999480) (lf 16107700368)) (node (lf 51133398294557) (lf 117653516156972) (lf 51133398294557) (lf 51133398294557)) (node (lf 136905641238745) (lf 122610043404330) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 84122774184073) (lf 107212585041944) (lf 7748461254658811691028) (lf 84122774184073)) (node (lf 12953526425) (lf 83568521216024) (lf 8707809069770579001418) (lf 12953526425)) (node (lf 7047258149) (lf 963875879145537600) (lf 7047258149) (lf 7047258149)) (node (lf 2105535) (lf 118760812568650) (lf 2105535) (lf 2105535)))) (node (node (node (lf 10000343173) (lf 3211559) (lf 8117315064743311228936) (lf 10000343173)) (node (lf 1826967) (lf 138551552344108) (lf 8560199067492894195748) (lf 1826967)) (node (lf 58829174317131) (lf 864776896805077020) (lf 58829174317131) (lf 58829174317131)) (node (lf 110016824881924623630434348) (lf 122610043125768) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1155085) (lf 3490127) (lf 7453151215494289850380) (lf 1155085)) (node (lf 57728185999369) (lf 1116999922857476160) (lf 1044942877098836010) (lf 57728185999369)) (node (lf 12618104422856248672278) (lf 1135012667535654952) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16309182643) (lf 860288694903832612) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403094675) (lf 3375485) (lf 8560199054298754662412) (lf 10403094675)) (node (lf 2007219) (lf 1116971880478474256) (lf 1044953873154637880) (lf 2007219)) (node (lf 105181121531399715726983196) (lf 131948912312364) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 8255332411) (lf 107764488331320) (lf 8255332411) (lf 8255332411))) (node (node (lf 7969822190145161576596) (lf 963877533110681628) (lf 8707754996888236507156) (lf 7969822190145161576596)) (node (lf 138001260109995) (lf 9297978751853001097240) (lf 8707908153360427843666) (lf 138001260109995)) (node (lf 7449944167) (lf 9150666030031676768320) (lf 7449944167) (lf 7449944167)) (node (lf 8658034801) (lf 1062964968028889170) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4764852231) (lf 3506479) (lf 9002812823478508863496) (lf 4764852231)) (node (lf 12953329817) (lf 107214061436974) (lf 6789167522324991524902) (lf 12953329817)) (node (lf 59929625468941) (lf 963856088607408156) (lf 59929625468941) (lf 59929625468941)) (node (lf 7449927727) (lf 107764958461964) (lf 7449927727) (lf 7449927727))) (node (node (lf 702640716170477700) (lf 3391835) (lf 8560027917512914272268) (lf 702640716170477700)) (node (lf 1053944579064422562) (lf 113262784675918) (lf 8707908131370195288106) (lf 1053944579064422562)) (node (lf 14564376728) (lf 1117024657037197352) (lf 14564376728) (lf 14564376728)) (node (lf 2023543) (lf 1062939679261188132) (lf 2023543) (lf 2023543))) (node (node (lf 86321931657363) (lf 89619861667856) (lf 9003056020057410568204) (lf 86321931657363)) (node (lf 93696104730989123407757334) (lf 8043645186436697161744) (lf 1044946177378549834) (lf 93696104730989123407757334)) (node (lf 1827023) (lf 1135002771931103278) (lf 1827023) (lf 1827023)) (node (lf 68727329366109) (lf 122609640964178) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698111115) (lf 105564055535656) (lf 9003074038853966594068) (lf 14698111115)) (node (lf 516155) (lf 1116976278525280280) (lf 516155) (lf 516155)) (node (lf 66528037642343) (lf 1135026961187029068) (lf 66528037642343) (lf 66528037642343)) (node (lf 3219847) (lf 1099005860212703327) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1140924421) (lf 3440955) (lf 1062957273326649352) (lf 1140924421)) (node (lf 88255274378863047984037892) (lf 981891933365026870) (lf 909834888009039910) (lf 88255274378863047984037892)) (node (lf 16107815056) (lf 6442811432) (lf 16107815056) (lf 16107815056)) (node (lf 1657386792662171752) (lf 738671709124853780) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13892706443) (lf 3162467) (lf 7453250294686092181516) (lf 13892706443)) (node (lf 11142328850567594819598) (lf 1080983770423492698) (lf 8117459203021131530290) (lf 11142328850567594819598)) (node (lf 138003407855819) (lf 1116992771199516716) (lf 138003407855819) (lf 138003407855819)) (node (lf 66528440393833) (lf 1004418176765280294) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429659287) (lf 1080971122617221136) (lf 8560036929110215540756) (lf 14429659287)) (node (lf 66524816023607) (lf 9297861658262689251352) (lf 1099008064604766316) (lf 66524816023607)) (node (lf 1876163) (lf 927841585239539766) (lf 1876163) (lf 1876163)) (node (lf 16980549869) (lf 909835982755938374) (lf 16980549869) (lf 16980549869))) (node (node (lf 14832345243) (lf 138549404860456) (lf 8117333094534983532580) (lf 14832345243)) (node (lf 1597507) (lf 864776894657396764) (lf 1597507) (lf 1597507)) (node (lf 136355549880550) (lf 1135039055815114836) (lf 136355549880550) (lf 136355549880550)) (node (lf 3293453) (lf 8559919828922833928200) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 155659) (lf 3490065) (lf 6272559592575707807752) (lf 155659)) (node (lf 14832378013) (lf 100066497314860) (lf 8117369123332002562084) (lf 14832378013)) (node (lf 1630403) (lf 1116978477548240924) (lf 1630403) (lf 1630403)) (node (lf 7315742795) (lf 1117024657037197408) (lf 7315742795) (lf 7315742795))) (node (node (lf 2751668233) (lf 3408193) (lf 8707754990291166740488) (lf 2751668233)) (node (lf 30239724216359) (lf 1116992774085738550) (lf 1062957275339915302) (lf 30239724216359)) (node (lf 50033618231379) (lf 837765192095219752) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194349) (lf 107764958527508) (lf 16175194349) (lf 16175194349))) (node (node (lf 9346855575561) (lf 3342691) (lf 9002776796880513089548) (lf 9346855575561)) (node (lf 16040452263) (lf 136352529055840) (lf 9002920932959310135346) (lf 16040452263)) (node (lf 8191345281055680184474) (lf 1080966172666970156) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 13872528070710259515448) (lf 1062954526560845862) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429905047) (lf 107212584615960) (lf 8560054943508725055508) (lf 14429905047)) (node (lf 66524816023593) (lf 83567984312344) (lf 8707809067571555745862) (lf 66524816023593)) (node (lf 1892515) (lf 864793388137316410) (lf 1892515) (lf 1892515)) (node (lf 1056879) (lf 122610043633734) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1335443) (lf 3359007) (lf 7453223270889304653832) (lf 1335443)) (node (lf 1319067) (lf 119857706909740) (lf 1062957275205697572) (lf 1319067)) (node (lf 1035945575865442498) (lf 783712102706954268) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 68726792478797) (lf 860285394489851912) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5033517067) (lf 3260747) (lf 8707854069482969071624) (lf 5033517067)) (node (lf 1035927981061849222) (lf 927848738507571264) (lf 882806693443338282) (lf 1035927981061849222)) (node (lf 8929206034056095482002) (lf 864793387331960872) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896947) (lf 1004423673115541524) (lf 7986896947) (lf 7986896947))) (node (node (lf 10805715081) (lf 3309941) (lf 1044942875085570060) (lf 10805715081)) (node (lf 11289920813158002606098) (lf 702640711807500304) (lf 1062957276547874872) (lf 11289920813158002606098)) (node (lf 68725987057749) (lf 113256140750892) (lf 68725987057749) (lf 68725987057749)) (node (lf 141303956054201) (lf 1099000916034355242) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 88520954912905) (lf 85766403620892) (lf 909834886801080340) (lf 88520954912905)) (node (lf 1531963) (lf 1134990677302935576) (lf 1098997069891141706) (lf 1531963)) (node (lf 16443580645) (lf 927847082797678656) (lf 16443580645) (lf 16443580645)) (node (lf 2023663) (lf 1044946171204460618) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13221601413) (lf 3457321) (lf 7305676339897124077576) (lf 13221601413)) (node (lf 4362346525) (lf 864786796906020910) (lf 9002956954059747770404) (lf 4362346525)) (node (lf 99740291233317385788735498) (lf 85767544733724) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1135039063399416036) (lf 1062972116733624328) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 24740957921293) (lf 3293523) (lf 8707529812508821061644) (lf 24740957921293)) (node (lf 32438747504683) (lf 117660831105100) (lf 972888581595545642) (lf 32438747504683)) (node (lf 135804250415303) (lf 131948912148520) (lf 135804250415303) (lf 135804250415303)) (node (lf 13724936103172250681444) (lf 891802892548751396) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12013756563) (lf 3539325) (lf 8560235083095773691916) (lf 12013756563)) (node (lf 1515669) (lf 79169937834000) (lf 9003056044246666379320) (lf 1515669)) (node (lf 138553297944732) (lf 1135043453861691436) (lf 138553297944732) (lf 138553297944732)) (node (lf 16980599003) (lf 1004423675531460664) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959660571) (lf 1116999920441557020) (lf 8560199058696801173524) (lf 3959660571)) (node (lf 16980123835) (lf 9297996766251510611992) (lf 1062977069904658536) (lf 16980123835)) (node (lf 16040927463) (lf 113256140750924) (lf 16040927463) (lf 16040927463)) (node (lf 8657838145) (lf 129756869156972) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11208302727) (lf 3326259) (lf 972878683709046792) (lf 11208302727)) (node (lf 352291) (lf 1135002774548742190) (lf 8707628905994274553894) (lf 352291)) (node (lf 12322920488879339945998) (lf 9150666010240467468316) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194287) (lf 1004413776973873164) (lf 16175194287) (lf 16175194287))) (node (node (lf 85771571798148) (lf 3277149) (lf 6789149493632830849036) (lf 85771571798148)) (node (lf 59926403964965) (lf 13087014996) (lf 9002839868166017318962) (lf 59926403964965)) (node (lf 1794139) (lf 864786790262095916) (lf 1794139) (lf 1794139)) (node (lf 16712130803) (lf 860285396503117862) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268876933) (lf 819744752043212816) (lf 882795696850501652) (lf 10268876933)) (node (lf 135802102669463) (lf 79171280273424) (lf 1044950575425060946) (lf 135802102669463)) (node (lf 1585337444088922144) (lf 837769592691966006) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 14020102025498824900700) (lf 120959433171036) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 18143888187405) (lf 10939433000) (lf 972868789983297572) (lf 18143888187405)) (node (lf 1564855) (lf 1134990677303263256) (lf 1564855) (lf 1564855)) (node (lf 8121098345) (lf 1135039055815114828) (lf 8121098345) (lf 8121098345)) (node (lf 3293443) (lf 5460866824533992112136) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1106053) (lf 3293461) (lf 7305577260705321746440) (lf 1106053)) (node (lf 14832345229) (lf 107214866432044) (lf 7305739405685070168100) (lf 14832345229)) (node (lf 13222035588) (lf 837755296490553372) (lf 13222035588) (lf 13222035588)) (node (lf 16846266603) (lf 122608834625599) (lf 16846266603) (lf 16846266603))) (node (node (lf 684626317392527492) (lf 3522881) (lf 8560199052099731406856) (lf 684626317392527492)) (node (lf 30239724199943) (lf 107214866579514) (lf 8560199068592405823526) (lf 30239724199943)) (node (lf 50033618214931) (lf 1116988373152940072) (lf 50033618214931) (lf 50033618214931)) (node (lf 1974511) (lf 891817739512496148) (lf 1974511) (lf 1974511))) (node (node (lf 1224988445433233416) (lf 3342701) (lf 9002812825677532119052) (lf 1224988445433233416)) (node (lf 16174669969) (lf 1135039060579942512) (lf 1062968271261499442) (lf 16174669969)) (node (lf 1810525) (lf 963875879145439276) (lf 1810525) (lf 1810525)) (node (lf 136905775554745) (lf 1004403883382341674) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 31337759285257) (lf 837759151089598488) (lf 7305712375291212873748) (lf 31337759285257)) (node (lf 11511308769138242289688) (lf 1116976278524985368) (lf 8560280150977884684358) (lf 11511308769138242289688)) (node (lf 1990851) (lf 927843784262795322) (lf 1990851) (lf 1990851)) (node (lf 974959) (lf 1062972120894373958) (lf 974959) (lf 974959)))) (node (node (node (lf 872488965) (lf 3178789) (lf 8560027915313891016712) (lf 872488965)) (node (lf 1826977) (lf 131948911886371) (lf 8117459195324550135844) (lf 1826977)) (node (lf 8486466157489704943750) (lf 819740900531290140) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930605) (lf 122608700948488) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624254603) (lf 3391821) (lf 9003074032256896827400) (lf 13624254603)) (node (lf 57727112241189) (lf 981891934036115520) (lf 8560118005998136262698) (lf 57727112241189)) (node (lf 64327672045589) (lf 1116994970222805032) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846332147) (lf 1044957719029415956) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422724115) (lf 3424633) (lf 972886380558991372) (lf 3422724115)) (node (lf 16308953267) (lf 79167790317584) (lf 8117459206319666413624) (lf 16308953267)) (node (lf 68725987057693) (lf 131948912214060) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445854497302812229816) (lf 1004411580500721714) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 119309428007061) (lf 819744752848519196) (lf 1044942875622440980) (lf 119309428007061)) (node (lf 12550824107) (lf 9297942723055982067736) (lf 8707908148962381332554) (lf 12550824107)) (node (lf 15906676933) (lf 1116998268757901376) (lf 15906676933) (lf 15906676933)) (node (lf 1958079) (lf 1098989367538212938) (lf 1958079) (lf 1958079)))) (node (node (node (lf 7231862348606289805445) (lf 3309867) (lf 8707628889501600137224) (lf 7231862348606289805445)) (node (lf 6509830169) (lf 927848737299611694) (lf 1098997067341004836) (lf 6509830169)) (node (lf 981897982089117834) (lf 1080949679992700956) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 138554371817700) (lf 1099000913752653832) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 80999653353768227677749252) (lf 3359063) (lf 6567779557548658819084) (lf 80999653353768227677749252)) (node (lf 58827831894059) (lf 131954482479180) (lf 8560235099588448108586) (lf 58827831894059)) (node (lf 9076798002144061571270) (lf 6443139112) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13724936103172250566740) (lf 118760074936356) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 15944596496403) (lf 3441023) (lf 1044953870201847820) (lf 15944596496403)) (node (lf 2007205) (lf 1116971880478507024) (lf 990900782826750022) (lf 2007205)) (node (lf 1826911) (lf 837765194645454894) (lf 1826911) (lf 1826911)) (node (lf 16846250203) (lf 108864805265478) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361555) (lf 4496654376) (lf 8707809040083765051412) (lf 10537361555)) (node (lf 1581213) (lf 8855301930079440338968) (lf 9003074078436385194076) (lf 1581213)) (node (lf 16040911047) (lf 131948912214092) (lf 16040911047) (lf 16040911047)) (node (lf 17249018097) (lf 134155385634932) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11208417415) (lf 3473719) (lf 9002839845076273135624) (lf 11208417415)) (node (lf 1400995) (lf 864791194952532022) (lf 9002812839971183280166) (lf 1400995)) (node (lf 13893197967) (lf 102258474057768) (lf 13893197967) (lf 13893197967)) (node (lf 16040911023) (lf 122610043158540) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154239499) (lf 3375457) (lf 972868788372684812) (lf 3154239499)) (node (lf 1351139264859291660) (lf 981902379597906006) (lf 118760410595378) (lf 1351139264859291660)) (node (lf 104576584825608357357895706) (lf 1135002771930857516) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577880279) (lf 107764958674982) (lf 16577880279) (lf 16577880279))) (node (node (lf 3691192343) (lf 864780748316999696) (lf 972867689397911572) (lf 3691192343)) (node (lf 9076653869361651925158) (lf 702645107438092312) (lf 129756869197932) (lf 9076653869361651925158)) (node (lf 876647) (lf 8855301946572114755638) (lf 876647) (lf 876647)) (node (lf 16980599021) (lf 127558315704424) (lf 16980599021) (lf 16980599021))) (node (node (lf 10478164982626875817996) (lf 10939531304) (lf 9002758795676143108132) (lf 10478164982626875817996)) (node (lf 1441222253865320504) (lf 1134990677303361560) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 108807751488355205487820840) (lf 117654187327572) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3211529) (lf 6789032397843495747592) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597573) (lf 3424537) (lf 8559955857719852957704) (lf 1597573)) (node (lf 270351) (lf 10939367468) (lf 8707691955289546227748) (lf 270351)) (node (lf 1630279) (lf 85767544471580) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 666607518017028104) (lf 16040943787) (lf 16040943787))) (node (node (lf 83572548509828) (lf 3227975) (lf 8560235080896750436360) (lf 83572548509828)) (node (lf 88859811084653856798556166) (lf 981891933633462330) (lf 1062968270456193062) (lf 88859811084653856798556166)) (node (lf 102158438002440724053245970) (lf 100060658843688) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1974509) (lf 909832138022010900) (lf 1974509) (lf 1974509))) (node (node (lf 9731956877) (lf 3441009) (lf 972878683977482252) (lf 9731956877)) (node (lf 16107552912) (lf 7084234350616960499728) (lf 9003056040948131495986) (lf 16107552912)) (node (lf 53332555816989) (lf 1116998268757737516) (lf 53332555816989) (lf 53332555816989)) (node (lf 141303956283625) (lf 1004411579963850794) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10330428896601853558792) (lf 963859940656201752) (lf 882806691966943252) (lf 10330428896601853558792)) (node (lf 106115288719513) (lf 864774695634173976) (lf 9003074066341757288518) (lf 106115288719513)) (node (lf 1876069) (lf 9298239979323086733370) (lf 1876069) (lf 1876069)) (node (lf 2105591) (lf 1099000917913403462) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 6789149491433807593480) (lf 2483134469)) (node (lf 1826971) (lf 136350381572140) (lf 7748542328248197529636) (lf 1826971)) (node (lf 22012559368) (lf 864776895462899740) (lf 22012559368) (lf 22012559368)) (node (lf 110016824881924623630630988) (lf 945830694914506760) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13624369291) (lf 3408207) (lf 6789068428839538032652) (lf 13624369291)) (node (lf 31338833158153) (lf 1080969474624847936) (lf 909834888277475370) (lf 31338833158153)) (node (lf 65426781003847) (lf 105559559241768) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880243) (lf 1099000914557960212) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570256915) (lf 3539321) (lf 9002902897670079692812) (lf 5570256915)) (node (lf 16443187379) (lf 79170474672144) (lf 972892980581646392) (lf 16443187379)) (node (lf 68725718491165) (lf 1135024762163740716) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056315) (lf 1098983324385181746) (lf 2056315) (lf 2056315))) (node (node (lf 119309428007049) (lf 878307490923020316) (lf 972886381095862292) (lf 119309428007049)) (node (lf 16845856939) (lf 819738701508034584) (lf 1062968273408983122) (lf 16845856939)) (node (lf 15369543845) (lf 1080969471202164800) (lf 15369543845) (lf 15369543845)) (node (lf 8658067569) (lf 1004423677276291154) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2617319431) (lf 3408175) (lf 7748434226463977652232) (lf 2617319431)) (node (lf 10805813401) (lf 963877534318641198) (lf 8707908128071660404772) (lf 10805813401)) (node (lf 59929625469003) (lf 85768350105628) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584210991) (lf 860278797688422412) (lf 7584210991) (lf 7584210991))) (node (node (lf 81000834017453136398098436) (lf 3490135) (lf 7748371178268217606156) (lf 81000834017453136398098436)) (node (lf 129205167055019) (lf 963883583041880142) (lf 1098997067743658026) (lf 129205167055019)) (node (lf 9076798001593970114710) (lf 131948912312360) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980582645) (lf 1044940127917113380) (lf 16980582645) (lf 16980582645))) (node (node (lf 10182981044251920580612) (lf 95668450910254) (lf 8707854071681992327180) (lf 10182981044251920580612)) (node (lf 1499191) (lf 9150404794865009737744) (lf 945866985576218698) (lf 1499191)) (node (lf 778319) (lf 963865983540887598) (lf 778319) (lf 778319)) (node (lf 2072701) (lf 122609104093258) (lf 2072701) (lf 2072701))) (node (node (lf 12550627475) (lf 100066497314856) (lf 8707854076080038838292) (lf 12550627475)) (node (lf 138551351525532) (lf 963853888912982040) (lf 138551351525532) (lf 138551351525532)) (node (lf 15503777959) (lf 117654187327564) (lf 15503777959) (lf 15503777959)) (node (lf 3162371) (lf 1099000919389798492) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3277113) (lf 118760410251272) (lf 1122313)) (node (lf 55528357437477) (lf 927848737836482614) (lf 8560118003799113007142) (lf 55528357437477)) (node (lf 16174932113) (lf 5637505064) (lf 16174932113) (lf 16174932113)) (node (lf 70926084186217) (lf 1044957718492545036) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11745239183) (lf 3490145) (lf 6789167508031340363788) (lf 11745239183)) (node (lf 11142112669538808283150) (lf 1135024766928781398) (lf 1098986073164251186) (lf 11142112669538808283150)) (node (lf 138003542139083) (lf 100061195714604) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577650871) (lf 1004411579695415334) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893331) (lf 981891930814890000) (lf 9002749779680795328532) (lf 10268893331)) (node (lf 1515577) (lf 702645110390882328) (lf 1098999268511744092) (lf 1515577)) (node (lf 1892581) (lf 100062001201206) (lf 1892581) (lf 1892581)) (node (lf 17249050861) (lf 134153573490804) (lf 17249050861) (lf 17249050861))) (node (node (lf 10537361557) (lf 131948912074792) (lf 7453250307880231714852) (lf 10537361557)) (node (lf 17248559289) (lf 85764860084252) (lf 17248559289) (lf 17248559289)) (node (lf 1117024664621465828) (lf 136347495694420) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3195149) (lf 7748263089678137262088) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597575) (lf 3391773) (lf 6272631650169745866760) (lf 1597575)) (node (lf 188431) (lf 5637693484) (lf 945863684893851684) (lf 188431)) (node (lf 47834057990151) (lf 1080949679992438812) (lf 47834057990151) (lf 47834057990151)) (node (lf 9224444023324234301610) (lf 1004392885984198664) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885787659) (lf 3490121) (lf 1044953869933412360) (lf 2885787659)) (node (lf 127005875298439) (lf 1135014320964337722) (lf 9003074048749571244070) (lf 127005875298439)) (node (lf 1089990970954113218) (lf 100062001020968) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1990771) (lf 1004418175557320724) (lf 1990771) (lf 1990771))) (node (node (lf 9731940489) (lf 3539313) (lf 891820487754694668) (lf 9731940489)) (node (lf 1466419) (lf 9150269686876188377104) (lf 945863686236028984) (lf 1466419)) (node (lf 68725718605901) (lf 6443073580) (lf 68725718605901) (lf 68725718605901)) (node (lf 136905641238713) (lf 1004423674591936554) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 119307280507029) (lf 1080971123154092056) (lf 8117396136133673811988) (lf 119307280507029)) (node (lf 16711688377) (lf 963853888912719896) (lf 9002956974950468698186) (lf 16711688377)) (node (lf 7852630117) (lf 105559559340096) (lf 7852630117) (lf 7852630117)) (node (lf 2056439) (lf 122610043666506) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11074084997) (lf 3260711) (lf 8560036922513145774088) (lf 11074084997)) (node (lf 1564815) (lf 819750800632234030) (lf 9002920925262728740900) (lf 1564815)) (node (lf 99740291233317385855918146) (lf 8855301932278463594524) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 110016824868412175078228012) (lf 990866691188293640) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 24740152582155) (lf 3162451) (lf 7748299120674179547148) (lf 24740152582155)) (node (lf 10920724715757726105608) (lf 1135014321366990912) (lf 1062957275608350762) (lf 10920724715757726105608)) (node (lf 12618104422856248573974) (lf 113254932774952) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2007157) (lf 1004403882979688484) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 3391869) (lf 8707773006888699510796) (lf 12013707411)) (node (lf 12013838485) (lf 1134986279256391696) (lf 1062968271664152632) (lf 12013838485)) (node (lf 105181121531399715726917660) (lf 136347495694380) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8255266875) (lf 122608701341752) (lf 8255266875) (lf 8255266875))) (node (node (lf 7969822186296669536392) (lf 981891931620196380) (lf 9002902902068126203924) (lf 7969822186296669536392)) (node (lf 138001260044443) (lf 837753098675372056) (lf 9003056058540317540434) (lf 138001260044443)) (node (lf 7986815079) (lf 9298239982621621616704) (lf 7986815079) (lf 7986815079)) (node (lf 8658034785) (lf 120960776134748) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4764917767) (lf 3162419) (lf 882806691161636872) (lf 4764917767)) (node (lf 12953329809) (lf 1080959579020197934) (lf 882798996593393702) (lf 12953329809)) (node (lf 1495254456089550922) (lf 981870487116922908) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 7449731119) (lf 107761535541260) (lf 7449731119) (lf 7449731119))) (node (node (lf 702640716170477700) (lf 3473755) (lf 8707601870102859120652) (lf 702640716170477700)) (node (lf 1053937981793255562) (lf 1080977173353726030) (lf 9003056036550084984874) (lf 1053937981793255562)) (node (lf 136354006220952) (lf 1135039055815114792) (lf 136354006220952) (lf 136354006220952)) (node (lf 8121147479) (lf 1062939679261450276) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268876947) (lf 107212047712272) (lf 9003074034455920082956) (lf 10268876947)) (node (lf 93696104730988573316399126) (lf 864770299735310352) (lf 1062960575888064586) (lf 93696104730988573316399126)) (node (lf 1585337444088922204) (lf 95663954755630) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 14020102025499227619436) (lf 14497120447) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14698373275) (lf 105557613084712) (lf 6272640672762163413028) (lf 14698373275)) (node (lf 516151) (lf 1134990677303197720) (lf 516151) (lf 516151)) (node (lf 7584161895) (lf 131948912312396) (lf 7584161895) (lf 7584161895)) (node (lf 3227907) (lf 1099005867393450088) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2751537157) (lf 3506491) (lf 1098986070345678856) (lf 2751537157)) (node (lf 10773348921001831055364) (lf 100066497658934) (lf 945863685028069414) (lf 10773348921001831055364)) (node (lf 16107815056) (lf 131948911886376) (lf 16107815056) (lf 16107815056)) (node (lf 1657395039200723052) (lf 1004392886789505044) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11745222791) (lf 3195235) (lf 972870987395973132) (lf 11745222791)) (node (lf 11745452199) (lf 1117012567442522202) (lf 9002902918560800620594) (lf 11745452199)) (node (lf 120410684874907) (lf 1135007169977434156) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926621122665) (lf 118760074952742) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12282159251) (lf 1116999919636250640) (lf 8707610881700160389140) (lf 12282159251)) (node (lf 31339772715033) (lf 83565836828696) (lf 7748542346939895201862) (lf 31339772715033)) (node (lf 1876131) (lf 1116992771199762486) (lf 1876131) (lf 1876131)) (node (lf 16980549853) (lf 1004413780866187334) (lf 16980549853) (lf 16980549853))) (node (node (lf 88521223348365) (lf 138551552344104) (lf 8560054952304818077732) (lf 88521223348365)) (node (lf 581699) (lf 85767007567900) (lf 581699) (lf 581699)) (node (lf 136355549880548) (lf 981902372954128470) (lf 136355549880548) (lf 136355549880548)) (node (lf 3326221) (lf 8707493781512778776584) (lf 3326221) (lf 3326221)))))))
set_option maxRecDepth 524288 in
private def p36350 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x161400f82a69ae3089c11881b890a3220c4284ca39ae20e141bd8ca29ae332ec1bf8d7097a308bc11e81b897772eec5c7837917a153060a084a4a97f005c00f808ca97b52d4a5c54bb8ab6137aa5cc067054d52de2ac855b093d52d62ea85d10f610c9e1348326a967095c0dc54b18816050425152e58f964b92a57c40b09451fce47687f2a95b096c0e054ab93ca26541c28aa6a95300f40d68092a94f09b42e682a2a94b03ac17e54a38c3a02e417042d384ce027c16954a1a6da10c49a6549fa22e063c860549da24a44a422b9120a9371e7c3ca87329bb7376c6f385151bbd52663db8760a92f11649ba5495844e08c40dd549384ce029c1695491844e08c40e0548f826200e42569423283a055a407c8ed101d52361c586ca9023220c408548b809a0a0a84ad095095e12ac84d5095a12a12b485454898b02160c3aa54878af215ec3aa53e38bae4f8aa42c5a50b9a039aa41c93f12822452a40c6570c5e19faa3fc7bb07e115962a887c30ac951f62d0860904ce027ca1e82d1109a20baa3dc85f101551e607387c90f6151de203855d0ab610ba392c7130e4a1ec2a3ac3090166040c2285473814e0b4242fc93910bd070e0e1862f0c62378a0e1cd1f0c5a35020dfc1bf0452070aa38c14b094d0d6e1ef835aa7a70f6c9e9546f880e01b4081842e854b09b40398307054951b6057844ea8d707540e8844ea8cf156c0c0802b039e0902a30c88510ab252c42a545f91e2207e4a0881ea8b709740be81c08e871b8499d40e78e8a1d0c2ca40e381c60044073545984da0a929f1c26d27c5515e30c8451089a008c3a58594a8a708740885443839213baa1fc6570d0150e62d286110c9550c644688f791f223daa08c5ab26830114141533b87be0a1c32b82fd043e0d72999c17b04ba0e5c0e0532d87ca1d44972c6610f6124362ac83e50ea61ec2208c04b082122862ba945b0c7d20ee1c2837f1ad11fbe2ce827e8fc320c43ecc93b0fdd1cd608f8090827b04f499e85a926411b0601d840f823e037a09ed3210b5e4cfc20785af267e514c833813d24e6015c2e1945f24220aec13194390afe15e41739431255a510c16f882f05e61f6441d8296881f514c833813d24e6015c2e185db28be484415d8263287e1cc4a1c932d26664d042cb857f0af609f441787d9107623f414c945906ae1a8ca2b92e506620f2c64086c1190504f6a29906728be484415d94390b2e4c842d7933f027a09f441987e1121a1fe441787d911424cb49998607080250fc9a0857d0e6a4ab405394110eae1d7499d840f222e116c22280d509ce50be0f1854a881f011c20754118c0e18fca08845b2676445c091804728cd1cd6990857f0af20bfca1782de827b15fc2bc82e7286204f495647318e6a1e5c39854398066518299bc7cb0f054cb699b945320ce15f42bc845108d610c49965435a88e20ca99bd337264150ce15d827ca66f514c83380af222e00bc05c92ad2872099c0108019287e4d042cb857d0aee16dc2d79211267e0aec304827d105e20cc3ec87e111fa2434a34933b286a4cdc20186a10aea1704a1954358afa15eca1a54698eba117431f5467841e039aa32c69728c71e043265461a422517e2db9320a8bb15f42bb842aa8b7242c49c88fca8b310043038574a8af1a84351933702964b92a2ac75d095e1b32a29c57d26420104207543d84c600dca1e54518c0e18eaa20c03b28810a061318280a89f1824174863aa89b095c0de544b81ba07d40ff8240a8930ed4120544792522432a22c673062d046e102811b01b9510e13285970b6e4844157827ea8830474070543f8b664c82a1ec2eb050150ee37b818706e150e617482e5267e16c4908543782520242a1ac4f1094950ce996846b085550c617382eb255a02b488b542f804a0044207542d80320044048542b914224e44175429804a00442095427834e067412044158b1e15ec20a5425895a04c40ac54238b460a02a10c6f7030e134aa0fc249044a158c413894b11dd507641a880d92222032a0dc8a112721fd2a0cc70b0e2e1ec2a0bc1710dbe06643849415903623e449a4097815a037204ac097001e0252a09c5f5281f1c4439187b08c831024a07463d8b9a0d8c03782a68ad719042b5863ca823181c22b863ea81f187405c8450a81b02b409ec2ff05bd04ee09e813b048150162029404a81715743388474a81305ec1c981b8913323b444c540792722282449c7d9112522c648d88b0909b24e442654058b5e1052484c405081d23160be82408fcb1f9446247dd8fba2422a01c6910bf1218e3f28862912b1f7444a54018b560a0a41ec83d127621829ffc63f114224e448553fd927620f29fdc5a927e94fe62d585b70b624de29fbc4050b661052454c69b0bf11fa63f488a8850709ac14153f5880a104a9f9d3ef21a616a486e53f1927220ea9f7c5ab0b6e449a9f6c115100b23d4328c91b1009036e12c80db042106060c081850055193632885790c994fae0c1817f00554fa60bc817700554f9e3a381d50a114f960758112a7c701cc15342218442087439d83ad0ec64f8643c894b12790fce1ed83f2a7bf031c08553dda646116498e53db83a2075422953d9a63a116c993427d84c609f29ebc06b00de09029ead3d527ae00bc01990b0a7af4f5480180371fcd4f56018803500723fa29e9c25507e1) (ReplayFast.packedGroup 6 0x194408955458b4e17eaaa1c9190d0155060e381eeaa7f02bc072553d83de54eea2f9512aa73195420c8468923f223c48f4815903e2052a9bd52d0acd206e40d888caa6b068c1205533843a0eb2a98d4cd012113b60e48739090e13b2a97d5132a5b23dc48e48099012044aa95c8b5100154a60948094aa4f17aca1f55258cbe0bf2a91c5cd2971548608988090d01547e46984bcaa3b08e40e0551baa2654663b19517924a23c2a8ac8050225538648188eea7db094c06593ed2a2553360318065048152f63f3882aa94b16942fb5497843e044aa29d45303dd523e9f69510a90b044433f88099012247aa40c019011924a639c8928a8ff03b4089547d8f7251d62979512a8e7400c2569032a8d3246433f4881910223eaa2bc7610b3e1d8aa25c0432895507e2a8941e91a31b7c468545584da52f2a21c40928e91d0e1c087428ac71efc2b154238f6e5202a06c59f28a94f7e2cf9468a5cb09149ef4bbb8aa653824a9c45b292d25463a292e4929f09b4a66494d87c252924a5cbb1177525061369484927f0f6ca3f493b84c6523a49cc2eb28f924c630594729253154ca21491b8072508a3f7c2630fdd046e01d811a91f31024a2b48ed80761cd2470c26f28190c96134832484f3098c13c42fb87c20bea168c26705a1111e2008446912309449f2435d87be0d7214cc26505310a561328294852f099414b429384ca0a4a17ec3e105f90bde1f082f688871004221435f87be0d7a17cc3e105f109fe131827e84f7098c13d432984d20ca21f8c3db07e10fbe1ed83ee87db0f6c1f644978806125a210c3ff0841124e20184928937100c24d449588061252277c55309dd119e2ab8466904f2244413488f9122223a440c891110121ce448887290972244425480991222022112c8f90449208e47c8822917b23e445e489f91f22382403c8f9100d220e47c889e903723e440d400d9106003241cc88310711ffe44187fe90cf220c43347e791da1f9a474c8ed11d11ff647687fc918f23b446349199236246245dc91b1175216e48d885a908f246c42348cd92622332469c93111a52276498889c924b250449f48dd92822372465c941119522be4a088ae90f7250443d48539282214a481c94b12051fae4a587ea91b7252c46d48cf9296233a45ac94b116921e64a5887890d3252c434491192222492473c91111cd21de488887691cb24a447248a5925222923fcc9290ff121d649d887491fb24e447e47d792721f5a45fc939117d1e4e4a98792929325343c9490792a21e4a482c94f0f25240e4a487928aeb240c2ba4901920215d247fc8ff0ae923f647e8574905b241c2ba482b920a15d2112c82b0449209e41682248fd7209c112400d8fd600323f3c7e700191f8e3f1800c8fbf1f7c00647db8fb600323ebc7d700190eae1ee83aa875b0f741d644ed8aa613b225ec555097912ee2aa84ba897f155425f44698aae11a2220c401088111162008444887f100421f449988061262a89c5510ac5157e2a8855e8ac315442b054fb84de53ea9b1c25526c5104e2028412a97309b4a5c54c784de531aa60c40b298154461298564aa1f1f1c9e954938c16524aa35c40928d551b6204946ca8e31af4a38543d8b4250f2a86c047082910462028410aa17011c9fa53e78a824f9aa84c04b12110c261f4830888eb157423a42db84de0b6a16fc26f05bd0b7613782dc8a0b1564282440d880a103222ac40908a9113e204844e889b1024226436f87ce0dba1b9c3e706e50dd61f38374893f102c24f43c187ca0f02153c26d054d0a8e13682a2855309b415442e184de0b82253c40b094d128620584a0854309b4150442d880e10b226bc55b09ad13562ad84d489a7156c269436d87ce0db21b8c3e706e10cc6138833085c709bc171442b880e10aa213c407084d10a6203842888a3102422844538812114a252c40b0949133e2ad84ce89a3156c268450d8ab21432284c5590a11141e2ac85068a17156428553db88124f6a217c407085d53c61cd94f0a98716c49a054b7881652daa51c26f2945164e2c994c2a843156ca10543b87ce50eaa83c04727f518f6136863caa0b012c9fb5503825e0c9ca3d8158aa030654a7fc8f3102f24c440b42a58bae0a92414c829044953f629394e2908b24c442248d790e223e446b486d926221b2944c06b048145ee8bd9288a9f70c0405882dea9f3203c49354f78baa1734396442f80e6175c21740ff81fe03ec01554f5802e15f414154f38b0a007ca2c54f187ce1bb40bd8370a6c715443e38562a4ff4d8c25691aa8947102c251517ba4fe12b48bd54ef8a52538aa76c26b0b9a500400782a6a9d7071c0f654e9895a4d92a73c4ad26cd23463df855529c2121c46d88dd1296250447788d10ac6085425e54e58b4a17ea412c24911f607b44488824a9c70954a6454e1839a1d0424384eca9bf096c0dc54dda43e459c25592228acf15442b344138082104aa6dc55b09b553662e685faa9af198c3308594a9ab0f9c0bd836ca9a723cc497c931125d2ec65d894d3170a0df45c154d387120e0c64a4bb187160e041c38bb0a9a3019ca67c03d0119533617f82dca99716c4141548b860e1a3418a4ca38b6e522a3cbc7970f3e1e0a251c6bd09452eee6518bba8947052c25154c98aa21f1c2b1943107e5531e204861d0b2953160218096a987)) (q (ReplayFast.packedGroup 6 0x9fcb408ee305ce0b9418983151e0e395c349811d2d723c12773ceeb1e163b9cb4e8eb90b465ac401c96b7906e20d440789112d6d3baeb58969d1d7200e4b5f8e212d8220dc4078157031e3baab60ce212d3a3ae401c96c12d3a3ae42d08f070b3a3c143be86930c995b06b4e8eb904fe0adc775c3491dd55afeb3f8eeead6f056436687572d6d5af61ff85c111f95aee41a89110d8d5ae615d8e20ad035a7475c96932d325a02b5bc1e307ca0f8c1eb56b587aa3042b59c40d1ddd5a9e2d3871d0db6160c2fd4ee78d465a9c77356b1826204bc77d96ab1dcd5abe77796ad8b521032b55c3e507ce5aa60a586bd06615a9e1f283e70d3e1a84198814b1df55a963498314a7f7012c9fd56a3ad2a034a2dac5b505055a4e1f283e92d255a8616e82db0af20044141569f86f22fdab4ecca31ddd5a6e1f483e302460c4ab4cc3e507d256e2a46c6a3025e5a64193886510be203c490948d02ad5a661bf838129f3055ca7c86caad2f027c06a56958ff220ca46bc8d72ca95a4e05682daad23055ca0e87eead1f18ecb46c56f0bdd3bd626084311de95a2e01c968982ae507413f5687898252c2b42c2810d965a0e4888834ad033c1c1758e56acff16cc209567d8d461b2ab3dc129062559e634d8314acef235c25f56758b52104ab39c69b063559c61f383e92cdf019c15046bb87ba1cec48146b78d761adab36c73b0ec559ae2d9950aab9b03ccae6566982fa06eaa3ec21d022521ce3dc824910e651f246ac0ed11aa233c45d88ef08d21e1cb2b56678fc209fab32c24f032a205c4798566acc7077c3a98508ac131ee4b045553aaa60fc2b30c1c72cbf1cec1d5565d8dea0dd2b2dc7b90a2a544ab2cc7c72cad578e12995e2acaf094c2b356558dca05d41ae56538a5e07bab28c1710dbe12f2b27c839105959369f5802b065a0dc2b24d649038634f2b22c73b049214bcb22564b870605bc370835cac93070c70486351bbd591e2f38cd69a77591c69d85171845591e28a852f18355916317951a8ecf18bc3b35643830e135ab20c7392a3558fe1278198ac7b52744a9935a828b05240a2824098c314ac296851318c158ee0208092ac732e9c3168ba2ac6f18c45f95635ac6a14ac2978b74ac6b2f7c2968b7cac6711d423c56318a5614b42928c58ac5f1efcad3c24f2b4d58b61ce81b8ac570f940e98240ac53020caed55d58c260b7aa30d46105f5552e12a954aa8d314dc31687b7049251f4a34951a8bff240caea45fd8bfa15dc2ff5453848a201c4119452ac4f03241229625a8fa20140885623885a11d2b10c2532b3f567c089561f80760372b0ec0570531586e0418198ac33186c1705617849251f2b0ac7390ec55816b0281eca933149ca4c417f82fe0db2b09c8bb11e9584600180d4ac1f149c1279608ac1b061c26a5499a932545ca88560b82fa1352b01c5272c055826a898873aa2e1d823c9c8730f2555861639560aa371ee4a8d55af8816102428354858f6e091431780c7290922e6ad788b8ac0f05ec0dc8077022554aea958112ac0b208c43f56038c5e5562a34c8f50f1a51a2b00c0570b8652f247fc7dd11fd571eae38444abff211416055fd8f1a1d8aafdc047280957e601e94cd005557dea8b9512abeb010448455f3902e22241f855f18ba610b2af7c1d5048157b60bd81bcabd715e416f55e9900a570aaf3c8dd11e157961f981ef10462232af1c0ed0221578643187e2abbf073c0e8802aabbb18c433f55db82de0662aecc6b12961575e1208369061122de46e88b6abab244c33f55218bd60214a9055a38332568c08955d38c7e1ffc48755d18dde1ec2ae7c43b2b9b197c23346b78d6e1ec2ae5c65f05f557263ee8830ab8f1fa441555c5848a1974a3e55c381d60442ae0c7a7061156fe3dc9512ab7b23d448c865111de21540758657287e253415a8112ab77071c39d83acab73184c16e48c58ab62312adbc7bb110f0fcc3b18925110d56d60b1815d005556ce16383acab632414ad7c8d3097d56b60418112ab5754dc33f55a984a6020cad3c56729fe0662ad2c0471211568e40b8802ab43020c08a959f900a159aacec8551001566e11c81b8ab331d0421d84eeab2f0fc440d8198ab2b03cc23455938a5e5522a64c2470a5e5322ac8c7530a19552612480c72a22552447a821d0ca20442285c54d0a151b8e20c86e502ea12fa32ec73b038e0f7429787b90492154447788f110f2207c49283ad075607b40f787630ec2515c04f86090d4604bc064863b1216213442f88fd05a20c9c371865d1205563e0bd8370ab1b010c06f558b923e19fa87fd0ff05d64b52ac4d23d08b64372ac3c22b047206eaac2c17b06e5560e2e6958180ce5162abfc7b90a5618d4a8d557d8b9a5162abdc5af081955e60db8094aaef554c1f955758f760fcaab9c1d50a1555c60428112aadf175c216556d8392148c39c84eeaad71684175943d2ad350d431f554984925522ab3c21d2acb0b941d655598f6e5564a8855638e76508c32b82c72a67244c42a88792a660beaab0c73b0ec6088449e885505f5557e0ef87530a151a0e0a881ec8cfb1a0c3c3867caabb091caad555991e223d449289192ab1556e3e283f2aab31d8c3c6867eaaaf195caaac2c705f5554e403888caaa30954aa7c7c707e6553644688f70acd552e3e383f2aa935444a2f81eeaa8f) (q (ReplayFast.packedGroup 6 0x48fc6b2843124694fce0c584dc888704c42018ac3086248d4215846b08ca48fc0508607088622ac408800d00f6055a9e4c131005a100c13182eb0576030c13e53c388b6110a7b2c43125fd030e41b880f02ae01ec0618cc08837165c7b2841b27a249649e4915d215a50f4b5c8131005a50f441b880f02ae062c0c7934709ba12d424b86ab06664c5a20dc1310b2e00b4350841b278e492c8a7909f04c60bacb85891b093220dc41a84e7101e2444a1286cd281a078c3ab854b2785106e09885790b2e15dc0168011001e106c92b90ab22b65c2c3508131005a00440078497093212d4273842d08a64e4c9d780590142590a20dc6a1026215e42cb857708065be49f98ffd04c65c2c24b8499096a139c2168453226644f420d84db0df6181cb6a8574ae172324408883902ae021c13f564384c61a8409884030fae003440589211192055c36584970316590ab7cd6b7205e1a8409896f9092e232445f881112425094366940d03c61d5c2a69250adf35adc3508131080612d4216923100b25be4561841b2e1612642738453247a028430394bcae17232445f88111242055c365818b27fd5be6098845b247a114c27384dd0932062c464881102ad5ade350813104c60bac49d891b031620bc41a88bf1222125c3659643896a4ffe37d84e09ecb47648ed9173218a1a84a1e883512221b2c7b286fb096a136c8e84f658d4250f44178835117e244424986cd09ce1d5c3ae854323a93d3637b96429acb15e42bb846b085600642284d498142181c22d93ff0885294e01b80331fe10b3e167827e934f4ff4418428d9d8202947948e5d1d0e00e40978f5f051a0b3419b8f77134e20bc13f85a12d663dc4509c71d0efa1a4cb6d49a79c424fc442f83270ae21a7c35582991eb2015c0308e2b1e9a00ec08e84c1295e20f601080e0866f168c351827f064e0b3e42f882e859b388415582af055a3cec7b583371c550a56166882f04fe15b42b48327107a0a52166d3f110be5be2146cec114a639740528f291c420d6479d82cd2e165a4c78886a3095e3d9410784af1eca168c710826507ca0fa41f183d70f023dc417386091236280c41788fd051a31aa166c0a51e5238841ac8f3b1cba5a4c788812f1d8200e413283e507c60a1c14783491eee168c35184af04fe3d944178833041e217ca2383d706521d5c3c083a9059a0b1c1678f710fae18e44d38d651425294e0528f29025e39747108d4906b23cec529970d0d465c2a529c0a51e52388472e8d4906b23cecb498f11025e0f941f48d4d06920c8c7bb85a307d2294c1f28d4d0072388467596b72e1f0b2c1649708ae1b352471082872d6e5c2e1a48f76ad6f00e42d196b704fd3526b498d491e215c26132828b051a52f2b83c20f2e055c1608e808eabcb091caf257038246038a6b2c2470f8a57926a4c3e507ce0fa46b28d49058e33dab7fc1392dfd5c06107877f0a995bfe3558498adfb223c49b56fb8f820fc2051cce5050e31ba02dc2650146016c00656f9852a15c419340a5814a0ce476056e38d26192ab55d3f1052d029605285a3067a3ddaa0bc01901c12ec6009802101bd0cde1f383e3036e1ca41d240a586762ec4b558e211c1a39747ac8e8700725b8c19b96fb014a09fc15696f8814b1a8425681310806388413283d9105e20dc41a88bf101e244424b8499284a055c36586cd0dbe05c439c85230392090c3da8709282e24d402b889f044a1f5c05284eeadf7041401c8e5d2df6388219bc105007238847bb83371e765bee155827f106e1fccb7b96f9823a38aab7bc057031e0222b7ac57b0b12193ab79c7010d952ec671082af17621fbc01c96d386763a1a5d8ce5d07d20f8c41887dd176238acb698673023a0c6ab69ce210b860abc18f85ef2dea5b4a18cc3191ee12ec671082af0b8601dc41887dd1cba2ec42f7867302465bca5d8c23b045a0f9c1f196f51eee0d0c19b81b917623ceab7ac70106663ceab79c3e907c60c6ab78c86d10055bbe175827caddb18249ef56eb84f650d6a1a863aadd339741728f10adcf16dc9a056b180ce5b5ab4ec2a30aee5ac2b40c6b1295d388671096812d39082e10580dead9f027c0508f112d9e3d4ab72c00f05055ace7b5859d1d815a76b59969d1c415b8e1f483e306255b8634b8314adbf160432356dd8b760a8ab6dc5ad0db6162432356d9823e5b5e01e81ad011d35fe1bc8d7eadab244436555c9ab9217bab69cf77067a3ca2b4ed69d1ed55b4604f80d2ad3b5a74b388e2aad3b5a742188f4cad9f0f941f496cd8c3a02e417156b39c420f9c1f496b30aee0a8ab65c0330fdd5b2630488fcad8f003c9fa56c58b021142b61c4e918955aceb598e20ad2304bcb4856c188ca5afe082867308f9030e41788370fae203c0618158ad73231c41b56b387ce0fa4b58d3f5001e0a82b57c7e7106d5a761f383e90bae01cc154568187ce0fa4a534eef8072063cb484e818b5e1042710ce211d0254247774f0b8032037a18cc3e907c61a5c09183189e0f1bec2724f058b4e22a277fc46b1df71a6c23c4ef5814220dc3fe80d49dd711ac3204e578252023a710ce571dd63c2c2568eff1dde3becb578f052d6615ec48495f50026388477a94ae9dd75acc2d98eee9dcf01a42164ee38b66103275cc1e30a99395eb4e8eb90072098c1f483e31dd63c2c2d18ee71236) (ReplayFast.packedGroup 6 0xccc8d14627a3ba1d5c36387012c3a468a2eec41b105e501c25491d704c61a84050840311fa17048de842b08ca189c223441b85765b2a004c41b22ee1a8425491710bba22ac45394070fd21ffc3f2843122d210b425a890b08b6181c0508403001220ac2e191610fc618fc06a87571d711f8e174916305fe0b7a004c0090d8b126c313c4e70c51177622184650856178a20dc45b0c0e028415d82eb04fa20bc41b8833280e1ff4a23844301a603beb60863a818715e42cb8577218e42c48648627095220bc41a883321862444a2380c3086242ea061d3f10d8a10ac21684b5018611ac85e40c388ca22fca0386a104c6100c30388fd0186139c22380070935030e2a187570c721774363405b8af2165c2bb802d0022003c201841b00b6030c07790c72162432413186a10c4e20bc45f87e3217a181c47e85c1217610b425a849309ce13a431490c28fc7114c2738493086212d421690ba8d8b0aec17390b505be0bcc17f90b30b86015c14b462785761fba077c5790b2e15dc31391dd22ea03bc21891bc81df0aec350842b085a119425a87ef0d8a20bc8e488bf01de114a362c0a105761a843f7882f106a501c45f89110d8a124c22c84e723ae1f8c36646c58882139c274862923ad189e2bc85970aee100c31391770d4210c48b4842b085a359423284b522d6181c22d84431586229c3f489110fca20ac24985e109ce13a436291710fc71d5c2a146278c4e1f8c420d1cb08a211ac408c431237d1f8e15d82eb04fa20cca2388370ffa20bca03826308060284303845b247e204424884448c4f0aec175827d1066511c417826308061a84313881108621f8a408c60708b623f42ef863a8fc71a8415d82eb04fa20bc45f91b5085a12d424984e7198211748e286298a860f542a246278d420aec175827d106a244441788bf08a6139c24984b5085a10c48db84db0df61b2a2f1c43122d1110e0508607278503be2738492818715e42cb90192006406c7f382eb0d4250f44178837106a22fc3fe89110d9a1b2c3ab875d0e024054805833320125bfc27384530a9640440f180a108b6035202dc5790b2e15dc0168011001e04c422186a100b6030c8188fe901de232445f8811124240c435094250d9a50340f187570a9a40b2077c403092e126425a84e7085a114c81290270b820284303845b15861074a5e40c38d4204c4201826301863ffc0778497093212d4273842d08a63fcc7fa85c10c0e13a42ba8ffb12222034366942504431d5ca1740ef84c623243f288bf107224843f7891b0d9a1b2c2f186290ae9030e35080c3119222fc41c89210fde17b436540c381861a840988497093212d4273842d08a6421c84880a121421074b2140c38d4204c4b5b943d105e20dc41a88bf101e244424c94250d9a503427381e30eae152c84e405b8d4204c42bc85970aee100c43380c300b6098c15d827f105e20dc41a88bf101e1ff44888497093250940ab86cd0d9612d427381e303d2062c3ab86fb09c2114c2a593c527420bac91f405b8d4204c42cb857700b6203c463942503c607a4218922e80b7249c35086cb0df6016c40588bf2791016e49386a10d961bf438086fb00b61b343ac8757281a04c4201942502ae078c0f2818b031a08843f280ef0a9a481a077c86504d20c9c07783288443125c91784b5082e13849c540ef8bda0f7c3da88410442170c02b82970aea1f8c0778627283e3732110c84f06ba21ac437887b10b60eb430482e9013e15d416887e30b7a03c417e405b8d4204c42018edf1dba4824b6a8327065242a449386cd0d961ed439d86fb0dfa4f244648811284a055c0f381e503d206343b18943128a21b4112822100b61c041ae50a98d4204c440788c702ae125c926818b21515b56350886510be231c49086cb0df64f22917c497093212d4273842d0a8a48ba061c5770b2e030c35081312daa248449388bf101e125c0ab84b5031e10b42188333241d5b562bb859701861a8409886cb0df61c049e488c91022055c0c5833309ca04f29e4c6a10262125c25a842d09b64e2e218922c818704c420182630576030a867c4312715219e350813110ce433c15d827f105e20dc41a88bf101e244424b8499284a055c36686cb096a139c0f1818b0eae148c37d854b09c24532867d0cf279158761b082a6a7931a8409888c92792125a867c1311022055c0c7833321a13c1e2e1961c90cf1a8409884031e0e0ad415d90cb219e437c153945904d20d5c17f8327219a217c4338609124220b42f186ca9e0f1a840988f0702ae202c40688bf106a125c3f793c9896a10b421890d49e0f1a840988f0722a24364886970b04fe5bfc41b883509ce203c48894250d9a50340f187570a964532783c18b0d4204c49e488bf12423c1c36544438262165c2bb802d001e110c870900105765b5488786ab04fe20bc45f8497096a10b42189136adab04c487082bb1dde0ccc88e56b982560902221c1310b2e00b4201844324b642bc15d96b88fb74ff43ed56b9a4b6098c85780c3818609fa9e4c497215312d426e4443826215e42cb802d0022110c81982eb287a20bc41b8833117e203ca23815903c607a485493c920ba5bfc27384530a96424c3ab860708b618fa9e4d033066641bc15c903305d631da91fc0a108b61f5c03c80d28887165c2bb802d001e4f24221845b246b)))) (q (q (ReplayFast.packedGroup 6 0x143463d40efa2b20aec02a827d105e10c489b842d096a22fc09886c480ab04c4173910705c20e9c1d780ef221d014e0078011002600b400484ab095a0304098857900a6496c92a805505d2480417082df074e0ebc17982ff241647bc35585c3056a015c14b883f10c60ca202ac597246a181c22d80550fea1ffca03890f088618ec232867308f1015622d80a10212035408281e308f6153423287571a91014e0078011002600b400484ad018215e42cb857700a601549d98451086211ac9cb40ef8d560b3c194405584c604c4256802d0022100c050805505ca4b8417082df074e0ebc17f9319253e1aac02b95e10651015605084ad09564f3c9e582bb04c604c4016800f080609f44178837280e22fc3eb87f30ffa01649cb842b085a12d4263846500b24e5c0508fe11fca01e4067847103c615142a684e71d6215cc2234053801e0044009802d001212ac25680c10b2e15dc0298431057600b4175827d1066511c41b87fd105e501c00780c31f623eb49d393ad270610ac2168473099201540fe8ac280ab003c02a40c38c0e116c22180ef021101567d88fad274e4eb49c1842b085a11c42a2854d098e1de43a387b080a70aec016859705d609f44199447106e1fcc407882f117e04c425684ab0af2004422984510862014c08280c31aca4e44241867302a6078c064854d0eae15aa029c579002211442298131095a12ac01680c302a602240f181e703ca015c02a80531c42156427385971aca11b47ca8f912722209c11284f711b215343ab87790f621b7425f849b0ae61aa409ac6390cee19d448340c38ab2062c0c78d6508da4e347c99391266213dc27287e3018503062bc857727a249648ae80c121590426050845b01a5030e39387b08183003c061943d105e22fc9f88263026200b4008840301824a7402b87d7013e028496f93b108a6139c08382f3052e15c42e2849b272a12d4216410780220b7a060c00f0181030e156929d0183516417982ff013b24e496f40098af215dc00491d923b645cc80b90c50952098c175943d23aa20bc41b8833280e1fcc3fe94470186471c229845109f213dc273809d055a45f4a2c82f305fe24e48c3409d88ca43148e884a923aa501c06191c7117e224c3508ead1d523aac757859708063594237846d036a46ec33980590bba062c044810702121a743d886dd013a04d43eb849b018212e42b5863b044a1d6c3ac8603120d04d636e91d1218a3ab47548eab1d5e04e409a848b23260894413842110e223ec2b785c50ac218ec8be835f099603241b58c2e813b100c09b809d0fad177627287e30f9e1ec20daceab1d5e120c6b2846d020a46ec02c8089031613743f184b50f62126c00386268187028422d844310ce034a004c5770806002480c900320363f9c13182eb0d4212a48099015287a20bc41a88331062501c48894470fba178c061867308f2119422185dd2021030e2bc85970186116c808845308a213e40da45e3855e4014a2c82f305fe24e480345dd8b2e359480785c111fa188c2f386c6836b386470a85971aca11bc80785c10bde1bec38084e52016035e0da81a50481030e2b5863b0d865a32004c57b0af2165c2bb80c30012177442085790b2e15dc06b916b1aca178a06bc26305760bac13e882f106e20cc41887f30ffa511c3ee87e9095247148e18e971d3622fc3508403086246d4215842d08e211cc25a84c9098e231c37e8673090604ac1208e8d1d6215140f180d70c4a177c47e4eb189ce1d1c24d87b1000e00143134e8d8a8607542a646fda38a3a5c74d84851d1a1ec43d986fd0c721d5c74ac5430a9a3a3e0ea850c8dfb3a5c74d8e991d2a1a842b786030c0a17bc37d87010df93a368e28e971d363a6474a86a10e6e3a3431c856f0c0617bc37d87010dfe1bf637e84e52336241c0c581b5113e02241208005038a13bc24d48c78952471474b8e9b020a041c08484830ce61a743d887371d1a18e42b785ef00f2231a746ce971d361d5c2a1854d09f62b0e1038240918f470c74b8e9b1d323a5435084030df61c0437f86fd0bc21b0c272919b11fa15ac0da86030182090448387d7038a04d4112486788ca041423d47e985760bac13e8835122220dc3fe882f117e12a4350845308a2139c21887e90006001424d84b5085a46dc8dc84db10ce15340f18079019d219e37d87570d8d1fa615d82eb04fa20bc21884e7117e098c35084030fd21f5c24d84b5085a46dc15d82eb04fa20c43ee8833288e20dc3f984db09ba1bec0c58089020a030424186732d1d1fa615d82eb04fa10c42ac88310fba20cca2388370ffa1fcc2548007026a04dc245846b236e46e474784f909ee11bc23687e90112189c0c587e30f611fa68dc91b71d1a3a3c7488105020e042424187eb044a19cc34e88ef0f62158436e87e3099615343ab86390ade180c30285ef0dfe241a265c2570482132c69a47e389ca1bac26e4627819e02240f1818b0a9a1f2427245dda3921144218846b2379002620180a1001247748ba86a104c6106c417885f0bba15bc30591890c4e465409c83290fae0e9c02b82e305fe45fa313d1dd22ea106c41887dd106a244441793f10952475c8e982bb0d42189c7838357075e0cc2313d1dd05763acc758917f0c4e1f8c21885ef237a19cc215842d099211cc2a184830a9a0964af747e38e02) (ReplayFast.packedGroup 6 0x3aeea0384429d7338bc79f8ac31de53ade2e18057056a0a5a757c59d286510762ce827c882b107475c84149d4b1b844814e9f8c260b8274dc5c30b823a0e75d842f1d91386612a87c707e250c49b1441d883a38647454e7f836e138a70cc4cb092310c4afa8e18883b3a6c20a84cb1d26107474584911d6637562d7855b0aba1fa6b638428892315742ad842f1d061d6c70c8057056a00bc7578e9f04ca02842008dc50b32181c248882f2dde328c73f44918fae124447e441d9d2615742ad842f1d0609940508401099637142ac8eaf1d3e150c3f4877f1d663adc2cc860708b61a84ae34415883a3a9c74d84151d1537162ad855d0b861704741842f1d25105622c855b0ab2157420a8e9f09d23a947498dd508323712752c55b0aba109c21485772d8d1e8e00993f4883b3f6c752901311b21a947e787a31f6a12a420e5017835e52ea809c6a51f3d40460d69528891f123c20f87d6a01f0044170500981da5882803c55b27fd40162ad855d0b861704801cef3085e3d427c3c55b0aba3c042178f869f2f04a4a684f0d8ab61574786842f1f2d3f6e7528fda9feb04a42404fdf9c821d6c7c54fdb9f861a963cd87a90d4a3e4a7e9cf03085e3e2a752c3511d490dae3be836a9f8b156428e85291bb13eee2ad81ad09b93eb630986489f5354b433f4f9185fe0aa2752ce8b1d4a3cd62d984131e6a3e4a7b7c59d006e0a02482c92f12093d2e2ac877f0a85326e65a837b1935209e41388fb0ac1132e2658fc49db71574758c12308f5132e265818b1f253abe2ad8559094252dc00d858328ed39de3df95131be7534c3844bd785d25a5a265cf6f1d623ea42658bd70ab210547dd8df30a1e3abc2438edb1cee116c2a185451b9a0f4ca718d9a9db7156410785449d5f37cc20a8fbb1e963f7c26586211f5a1e6c3d48f91095a3b6c7574f918ab23e446e54df3882a3eec7a58fdf099618847588fa90f461e6c2ac8fd30f0612a4274875d1be510562ad8559094252dc00984149e9716cc7d68fc50826541479acbd10e42536a3adc55b0aba1d6a265cfdb099616bc7b744cb899639dca858f6e89973f6c2658f6f1e6a16b47588fa91fa6116405e855b045e08dc2ac93f52a0a004c7578211094207a4b618fba9e6b1dec2ac854289973f6c26587e91fa53b6e7e286a5835e1cb4a6d44cb899600d43528eae89973f7c2658fad0f36156c3d48fc5035e1cb426d46a59d623f7c46c8fbb09523ea43d1841c8997143c05e8eb11f52156c11782370ab23abc10881e9095e3dbc2028ca31db6168c265815b1f7620344079471106a249c79a827f0d461a94a4686cd074e3d2c3ab83f507ad3f9e17496ec9fcb156c2ac855d089e11340108589094d3f862ac855d0172187422a4fb1907250f27d6cfc51f27156c26e4f918ab215147ed8f6f1e463ea422d820f1ced3c8e2ac855d089e113476fc0110af24fd276ec7872a25221e2ad8559110d36762ad85590aba109c21485810032115268ec0f32b952f5e68e8d9d17ad3ae62ac8dc3841a15126cecf6f2bea54245e84d5784923924a894d1d9d523aac75c83770d2e156c2ae8dc31bae3f6c0918311061e347473b8d9d1aae0ba43e393d301e6197ca304eb99d623ea434b8fdb08b6048c73b4eb18ab21574226844f0af200449fa8f6e9d57157423d4ea98aba11e274bce9707e139963e195111c9354b43404be982462f861fa831c97af156c5cf855d0ab62f842ac8be917ae3994724843b1cee3f6c7d482e90c823c8a74bd543111539262ae855b17c215645f4883f1c9139962ae855b17c215645f4946d1c932f5c21d8fa8985f019c0494ac380ce00f40d58e5691b3156c2ac88d8921f1ac4a5b48d982821282463c72109bd221e205947090cf00fca6548419cca10bc72c483f8ab21574308844c8fd315643c085428eb701a421447598f761ce444346fd80e655ba362c5510a4e1b0c2b194d30e0d1aa63e787328d4b04bc351815728f60ca231dc145295d189e1c9839509c518961d382e08c47018414b460585d6246a301c87b0755178e172904e8997028409881e908b213a40ac880b280e22fc2228573093112e61d794a2891b0024206441d890a143c20e448b8e8e141220ec50509d211646e5436b8c26193a1afc3cb05c10b3e309864a83cf0bfcaea41358b060a9a060c6970c95026e308845080ab0b7c2c09458809b18742294009808e0104026804b005a004c008800f090a165c2bc85b30b5e16a402d8009095a04c40608053215e4254a398e4d1c9e400472490a31c960baca1e882f106e20cc4499407101e1ff4a2380550ae615c435284890d52030c849845308a213dc235846d08ca4224210800300be017404d81e303ce07942a682250eae04d204dc153019e062c08285dd09050156a1e88310fba20cca2388370ffa203c41788bf280e098c1758e4b1c92393c72681310806030c849845308a213dc235846d09ce422424d85c1097212dc25a88fd09b6137430186050df6062c0a981e303ce07942a687c90f621c5483782b90bde107433b87d7120e026c1124053801e0044009802d001212b4060805300aa457a0dac2ff28b103be24187570ce618e202ac485095a165c25590e1057615e402a827d105e10c489b85770856501c0778573091a1aac88784650af235948a08447014e441c17083bd0776)) (q (ReplayFast.packedGroup 6 0x1e8c2748f9f1fc2113c41f8f1d01323f2c13382e908ba03546258c45091e1fd2274c4e908b2312a3d1c55b0ab2312462d851318b91cd6b3585691ec5164e1cb81bc8ad31cd40c68593069e3b142ce8569026a00e44878f5d0262156c9f996888ad3176c6ce8fbb0ad11e6e10494c48e6b1cd42d985db0822367239ac14d1e69164e1a787350b26053479a873506923cfa2c9c5db082a367472985931cb51cd615c82bd1d8a59fc70f46ff8d5616d2365c2ff075e56042c082dc8c4f16b43098e0e8b7f00ec03397048b2711542488ebf057638a426fc03b00ce1cd225dc2ff05b511562ed8455082a3b6c72c44559de605347808f351e0206343cd855b0f52176c7c984db0e5a06dc2188e22826b12ec0c6856908aa04d401c859d09763d8c2c98f3f057209fc26f86fb29b5137e41887dd0b3a137c2ae85ef0ce63fd22c9c55b0e4239fa22ac1350b3a098c25d818d07fe137c2ad85590aba3bcc7bd84ad1eba102ca3884a1296e3cb409680210036160c34f858908aa3d5c2188e2f29720d5ca2c832710c615d417f860b1e2904d625d8593026a156c2ac8ef31eba1284a5b8f630036160c3134135847a156c3d485591de63d742059471094252dc1b8801b0269164e25d84ad1d8a0d3c7bd4569886238ba25dc18d097615eca5b95f50ad112ee209818d0ab6156425d8569829a10c471c84ad1c9e3cd471e44bb8f4612821b0c899106d06360c684bb19460d8225dc55b0aba3a0a0c6c5db031a367425d88d91dd912ee2ed818d082a21047498e310066167413184df080615a478686a109763bdc2c988fd105e3c622c9c60115861bfc7bf44bb8ab6157421784bb1baa0d8225dc5691e1a1a8420185db031a10544208e931c6200cc2ce826309be3c242c988fd105e12ec75745938c02181c5618ef88ad306342ed8d9d2a0a0d8225dc5db031a367420a884100863c241738ee502463a6a1b0c55b0aba400a0c6ce931c6200cc15d855b0aba06341b08eed095a12ac78684bb085e3bcc2d987e889773d2c7c543619c8e156c2ac840b28e2243c25094b70b7e3c34009801b0b060cdca3b83571ea23bdca8682a9280a210417982ff1f1e24e478b418d9c8e3e1c7498e3100660aec2ce827f105e20d442f88bf12223bbcb448eab1d66062c0c683610b7e15a4776859309760cdc4878f0c8b27156c66644bb91ae12ea2b4c6ab064e125cb2a86e52ced0d861b085930ad23c3446390070d95391e098812f1c8e3bb435e85be9d573bdc2038e931c620aec019859d04fe20d4488855b1dde5a24759818b09c61bec3908f0d118e1b2a749c1291d55391e2ad8559025a04c42538eec9c1f1df43244e0b84125632463c55b0ab21a843518eed28e216fa37fc60b11c23c5a352c3d501c5189601f8282881f00ec056840e8bcb12b4365426990be09a447e83290c0218922dfc55b0aba17922b4c55b118d137e2e085c30b76176c26f8f87200a3ae477b85bd1c6215a46ce8e530d4916f60db8e468ad317042e18efd1e1a16ec75c8ef709be382c2df85bd0ad215c42ad854f0ab200c47878e931e3220bc41b883510be22fc40789111c1e1bfc7768ee909411bfe09884ad092e055c24c86cb0d9a05c437f87392b61189e31382a69e330aec13f4efd8b8240140a685c31e6a3e1a774c01b054d383e1ab83611e5e04bc1934e0b8ab61574707842f1c152f46b41827e8c6f511c31b44df8b82170c26f8f868bcb3cbc2178ee889bf179426f814d17a23e4a776c55b0aba3bf42178f8289bf137c77685db0686367226fc5db09be1a946ce44df8f361ea42ed872d0bca156c0a68bd109bd17962f28f929b8b0ae413f45e59dda221c2e0875b1f063eec6e28f251e3204c42e18eb30ad2062c0ab880d101e20d44938f271e1a179413f83411d253c9e2b485712de53c962e085c3095a4014b3f8f0c9e333c3c01c8e929e1f328c8024eed9dda3e4c11e87a906e217042e185bb17a21d6ca5c8ef69ddb170c2e085db029a105476d88409d73156c2ae84269c63156c2ae8e31085e388a759c55b0aba3d042178eec9d37082404b48418ab615744204e938ab6157474d4e8b8d2e0c5a742c0ad05bd394e39090169c8f019cb1d4e2583560474a68447f8aba1a5c23f4d9d882a3b6c7294ac38ab21574057845488ff048c23f48a184a6523a2dac2670b325b22248c0450b69105620a883f09962284248841491432b0c20a88a11e463b12450c4cb1b3a105479188a111b216647f085590aba3c548028f631eba099c04f82e90c12100c71287f512163eec2a185451c5e1d5c0f1802f0c725afc06748a19e46132c2cc8fe111b20d4c78a8f5d200a3da47bd826705d21824201845d0eba1a844504d9d8996367420a4ac3882a132c7e78ac31b3b3acc6ce8f8f0862391c7dd8fca958710542658ac30923367474584911d252b0e56184151fc23f3c7ed84cb0ab215747f2844f089a00642c0857928ee104401b859d04c63d448028f5d07fe389441796ef1d5e0ae41578eb89c4b182447e86ab0d423cb41a18f7a958710547f08fcf1d0a3f8479284cb1fb6167413185590aba3f94227844d1e3200643008581080651dc78b85c1158620bc47e86a106a23c9a561c0370b3a5bbc15c8f0f006e1674b778eaf055e38945618ee49fb70bac1728f249f9f20fc20a45b78b6e104a764c1e30a89) (q (ReplayFast.packedGroup 6 0x4d7e8a9845b274d254ea4e963d12a611749af5671819214b4a9e547580c20a62341c5350d0521ae3da94748c07180c435560f8f82583a46ec51911b9599e12a8566acb71efc36f8df2aca70814130564382961292ad0d5a109ad59060b294b2ac7f1b841be95d4a2d701848b5563b8076023ab16c7b91c5d58a6129901280eb109403a561da25e10c48a753b38f421e9c9d9448f838e123ab07c7b51b7550ce01b9432a74314bc9d0560d8f8a0fc2afbc14102d557be31693ce8f2715543c955e18f7e1f046db55d58f823f6a07ac0f500e92dce12a8249049e2dca6d9c51d1b65573e2e78426a45b48b481584312495572e5e682431879571e3619376ab6318542285449815602a412047ad8f5e1eb4a6993c528915686036842aab33185c16f55978a5a3302acac0b5048155be2948e18a98b4fa4a62802aaa3f143447984852a3d553619c83c0aa8700840b5553b871254362968e18aa031cec772494987122522a7fc01908553c762a88f1d11ad536e297953b1dd1534e30b82dca9a3011404b54cb8832532c2b353ad8b8e17e20c9c52902a2092c0418561032623c410d93aca997584caca54c582be06e2a21c393288524fe123893f2dfa523a46ec5571d061d0446e494982a2093429a893f1112223440b88231291289620584071e9a2892a5dc37106de060ca2c54b98dbe1aeaa5bc60d0c9142b6136827106dd2526856819491bb23744a454a18c1a192a44cc66d1131523e3da86c30e0d064e29481510ac253fc0c95481802e0094072547b83be0f5aa3bc04302d551ce2058407099d51c64c289870b2928e651b8a390b2928b65158a2d0b2951861be8f18a8ab05ec1cd94aca8870cbcac754338b4209f2a17c5e70bda31faa15c3c318dd507e0ea84a4a7cf1ee49f3541582fa136426a53ff83aa08429f9c24916494f9e295855e9e971efc7a553d38a4a149c692473584921cd2247c48f0ac11cd62b088f1019a207c39a53c988ba448a9e2c0b105bd4f0ea57850c916f3a0c45b8e92a767143411884d69c4705bc7115331849e05bc99853ad903e15a245cc0f302ea22e29d0d5f72cd93cbe1c48f2e9173106437288b88f271cec3c953918bda10da362c24f0d8a1b0c3c58ee48a831504ab94815902a06429c6c3af05b94e2e3df8566a66354042b052e1865650ea94fc18706e94a760ba84bc904b2094a89528987321cb291fc24f04962ce2247d45f091d48d61e1833106a919e62f386788f270f7c37287932ca948be3dc85272a2522e645c8468a43b146421d935aa43709644cc52098a5e3862903c533224947be0b795a6a3ab0924aa051d18f86159a47fc7c30abd10f621e88fea393528483b51c58862486a8ded667011146e637083830e1146de699852b1a3546563e395a6a2ff4f64888517da156423c22d8ffca2d7171421041d783be075c2525169833250543835161830e0dca8a0d6ab105d188e2e28622a17b21a41ae50bb828a12927ddc7291f7542ce39485fc83e750ac22241f1875e0d520cdc1f1042607ca0cbc19b042a065a856c21b03d91d9e29796172a2e1d9a854c3af07ad405e3e09016a13b0e2c5e7509180de0a9a844cb8d19720dec650504f8bfa0e8c04a5017849a565a7c9c0ab1f25404e3df8df2a00f18bc6d2500583be0f02801c07328b13e3e0378f8e9fcb18bc3188cca9fb70fc4b7e87089f9f36b47a08df49f971b843624fc580e213242164fbb8e4216e27dac7bf1f3f093c2b34f0b801e3c2a7c9c1fb01b93e3e1b182a69f0f1d746994f83802252027bfc33b28753d767ae8c748cf31ef433c4f7b925624dc434888f06ba08541f84f63876a0b827aec41918f13cbe1268f2e9ea30e0c1c58c6c9e9709246f94f49883212fa7a0c2551e5d3cfe10780e29e6b10c49a94f2f8f8e3c9eaa6950e9e4b1c049e54f1d8e825382253c145094d37ce6f985669e331b843844905920a1c2233cc6e10cf21c2449789169e2f487422d90d29e2b02b40704f0f8ffa033a786cc7f198e18d466f4f0980d210aa783c159000e0352780c12f045d3bf600c82de9df31684b75463b921e18ea77bc24b2b413bce15896f68d8b1ed43624eef8a2a5902776c0392d211d9e3db87669dd30924b294ee58f72583a762c24b2c513afeb3894549d730fa4a214ccd8b8e333246bc24911ad1cd628b87349d6700dcb774eaf807209fa707c5ad1c1d181613186049d570f44b5a4e9b84ba58b2749c0f32b9d3a0e0e6959889db147427645638aa2158a723c2e91c8d39fe0198eae9cdf14cc7e24e5b856a3c1a72cc2472ae924c613389309237098c48d4e53807e5002727c55927cd391e04f860905a138f627884529c731bdcb064e318b8e17243d841b58b9a06d21adc6e106b538bea89961308d138a60ea85089c47021c1bf963e9c3f16142be85f49bab01c42144d9d846208a41084ccd8c1a16942ca4c5d8b9e10aa62dc06d0481312671082af05563d22561d4b5054e05e494449998aba03e41204997849a065246cc26d080e175c07348d78a2e544a463c9971332165244cc6690b29218e076865508d1210605b84f908a520fe05682e08fd31f2439547a3874206f239ac1c9091d15a612481ec89d3094cb2d448f849207ba117c6a3064d06360c683ff045e08dc2ac855d0bb615a448787351cde3ed420a8035029a3d2c1088fc303d2) (ReplayFast.packedGroup 6 0x20f6009883caf87005401180e0a7af4f5c15452b5a56a4af42189044a38b408c8e29224af83175c2155619876e5862bdfc5810af217eab42c5a32d0958160e396052b751ad635c86b50f611bbe37787b10d72135a90fc4a9243d4f862e682a68d5f4f841d646ad8d5e1ab43d85525848a031c0f74f4581e654927a1cf451e860902793c7c504aa3c9abdec6e90dce1652bddc3f1043e222440b961a9d8b09441bd95f31d89265e1288996aca30e842fe555387365612a0dc1092836110a4cbd55302251c1e0b886df0f820fc4444881711a624bc4cb9651095a1c1aa9bd537287d586e125961aaf731f341cf9688af6f1f0cb2b57b5889611d2bd9c7c90f055ec60de803d2f155ebe3de965711e623d449789190e0a5eb63c78680af571b443f457a987ce0e944a58c491d79135637584d4af4f109cae797a58ba61ec2bd1ce310be9058ea4a821082bb058c0ae83e901fe09040e895b4af434deca7391aeaf3f09b4184579d802a0074048579ba9460c22ae0c88f07dd0dd6ae08374ad6b09441f955cd8f7a5ad20c6c65f2b9a063417e579982f606e2bcbc6fd06115e5601c827f283b50740a95793a6e612ac9b357918d62127abc7c5e70e1155deabb8114af1b19540aa56df8aee5b7abc5c06901215afe66985e719a1562e3078648917b1ef4b5f40e78be617c4073418d917a21720adc18d099505563e2958b07dd00060ad800102a9413e827831caf13172c2fc57878b4a160430787250bed5abe13182ad00ae5abc13c4d578f86355abc2c131025e4bb2bc1c46d0c815e063e187b91b7d30ee294851118755dfe2f5867c9de700c477948d18a222342b07c7bf2c1d57863de95e09d67168475954438de2510a2a0c7470a81458637b9160a007175c80156b7895a5adaaebc3e92bad5df6338866506295d8e1c28d089af35d8c6bc977d1b4535e61bc83871af15df61c08d68ae43061c26e56cbad964742939d33d24220abc9394c5d88e23172342c6852e415cceb9982b90566479ab99d24b05564a525eed7332efa2f746d1577d870e0e2c5e451f185d647c2bbdc2b3057247a293ad27526860abc9094bdd870a2f722e3c5c70b5217e227ac4f503c147cebbd82eb05d247cabbdd0f905ce434a579c2c1108a2222574caf315fa121c57456f9a4ae5be48ad57798f8e32ea6d4cdab1872145c6d4481b8332206c1f6573780ce5cdabbbc5210a5a37c2bbac0b709fe0782bb9d4e726f5001e0f48159000e0342ba5cacd1c322a8a96ac68f2e9543fe87f92d4aed75dac9585757870e2fb2ba3d75923d53616bab8379070e36127d4c7c31f5223fa92ad74724aa0aec15692988ba3174415157719ade0dfc5e7552f8f8654bc33f576f8b8e5db62d585f8aed747c417490d0aeb33fb4b7f97592e095da683d82b32071413682682b320693fae7fe82b31fd55d9e5c38cb106f6325abb2cc7119020df46365763999232c41be8c96aec331c45bf838919014106bb090ab05664102bb0c2bd05624a6abafd761242e5d7c8185761aec25d7c1559040aec341b41569278aebf0adc15891eca563485c88d82e525615bfe17596feaebb427c81d82af20555d66174973e9fdb5d647f656ff855a5bfa8fdc939209543fe87f91fb05d24362badccb11c323312bacc2e905d6407a96ad2d522a20b9492651eba3d64a6c92b82ad215547ae8f59031055e41028f5c2bb23d55aaeb55955aaeaf36e41c08d6caeab32dc64f837d19b15d4e12a824917f95d460438198ae9f09241278b6eae9b31c47a08c7cae970f4418a867108f137ee2f685eb1bf55d266868e191a595aae48f96aaae8f40f481682af21495d1686e82ad21e152f603094bcae873fac1578ffcae8349642579172ae7f437415a90caa4ab494415a91e8a2e349048b884ad24a95cf69f494deae672e1c66483891961479691e82b523c947ae8f682b524ad40be1c3838119e540768f5903f205e40741599020a07f5ccc15c82ab207d5cceb99906aa3d75cf415e82b1056e47aab9ed73b23c20ad490a573b85760ab493b57398b3a16849bc57378ba25162b9ac5d1060e5162b99c2af206d5cc699484ad263d5cbe35086a320ad5cb693c82e724b95cae806907f095a41d2b94d22523c60ad48115727a09a0abc81a57258d421b32b91d21f22ce12b491457218b8e5c7e2d285f8ae3b419c90882ad24e55c6e27284db02fa135ab8cc34d037d5c5e63e9715a9c631c2b89d4e319715c46939933d056a419ab86c6d70fd15c2e1e883149bcb17b42f58de4ae0b5c1415a82bb23bd5c168ff82ad24c93fb67f682e71fd15bfe17390e2adf30b9496e45e39ffe178c81850ff85ce43fab7bd16f031e4842b79d3e9038155a61759568ac871af4b2156ef8b4209fab76c25b2d81574e30482e9013e574c06956eba0860b9c81056d5a54e0b9c906567786fa38625b9d67716e55b2e3e18e48ad930b1c87c56c78a2e372ab61c1c72bc95b060dc81bf02fa136aae5c7c32d8156ae3e1824f2b552dce5b995ca8943051425056c18c6256aab5fd1d10bce3922b5ac5e70d015aae3e2867ead2f23fca96867cad2304fc0b542f9858e0be2b47c7c32b555a363e2867aad131b5c39656838dae1cbab3bcb73049a091c5bc4881ac2e2204add5671846208e405d93e88c07180c1ad563d8af60cc2a4ec2532ce14e9e36185272c11))))) (q (q (q (ReplayFast.packedGroup 6 0x161c2bf85f685eb162c2be8646851b16042bc85f4851709bcbcf42899c72400c8b041eb8dda0dc2099d1f3257e489c1729128814b1f6c14b40a3814610bc76084971cba5a4c78882e70631028e051842f1d82383471083d907ce0fa41f180a51e520a2c6718cf3051239741469693029a3c441d482f5068e0d441048f3b1eee303415585a30d46091c13d81eb105e207442f87eb02660c9a144c42f1d820fa41f18037051250f41408f712d4a5aca144c0a51e520a240978e8707ce0a2c2178ec11c420d1c79d82cd855631b2144c82f085e3b0401b96cf07ce0a2c50483e919c6388413287d7051231b2145c0a51e52028c2178ec11c420fa419083591e760d1c1a48e87051a3ddc01c96cf123620bc1458a03051f0a1c4e7428b9c4209941f487d7051e0a2c63540a5ada60f9c0528c6d085e0b3476040a5885e3b0405282cd859a3d7a052c3e707ca5aa47ac8403085e3b0471080a5006e5b3c098826507d209e441787d7051e31aa051c42f1d82388413283e507ce0fa423f80a31d0e0a3401c96cf092e33945068287051e09e441787d7025e04c479496a91eb1028e23f8e2107ca0fa40518e21092e02947948359068e3cea23fc42f07ca0f9c678849708fe0a3224bc42f1d8202f417596e92d323dc223fc3e707ca10bc7608e21068e3cec1558c92885f0f8c1f4879d06723ca471083451e760d6424b83e507ce1eac23f9679192631b41638f112d320d3c7b8872d085e35e224bc3451c420f9c1f48f3b06723ca41ac8c8508ff388415882b31c56394c7b544558b4250d4759442f87ca528cb498f5308b6397220fc71d2a891056126825116390cde1c9958484d30e4c8b042258cbe22e20f3c7bf0bda0e041438f191be624ac10a90bc83cb311c6e9852f1b99056e024940080bb01747b4413584ce027c3eb405d80ba328c76a405f84ca52f202ecedb1ce200dc0f3805d02b61a6c2ae82691fea390202ec2691c8215642ae8f6900ba3e8c2268579082501761348e411ed201742ce81e480bb39c405082691c823da43ad8f8b07fe00dc0f3826304fa20dc02f84550fce018409a967f00ba3f5a09ac13503cb59d4265405facea105202ed7fb03ce00dc13e8835122220dc407882f117e213405083ff04c638442a7855d08aa1f9cb4581590d9a5a14030805f00ba090c0f287eb10520894477887b10e221acb2583371e66598444394931f6e3c7c24b83af083e363a134c269085e3e8a134c2691fae168c738803703ce11fc0ad82ad1e0617347b485a9115111fe050840108fe00dc0f3826304fa20bc7b487d708aa3a9c9fd841484d309a423fc55b0aba015c02c8fd284d339c42ae8269085e3e8c22d8fd50d2e11e2217cf231ed109a6738842f1f463f8478f809f121e3edc201826908aa04e423f8ea6885f39c420080a11ed209a422a842e88ff0d0c7994269806e079c131855d0fce1f7c41b87f91cfe034c0828269099510be2d984111d4d0dae094831684d31a6c24041e79ed2079c2d982691ce20bac1728fd506d63c7a134d66b03cf079c78f82e705ca11fa0f3cfd71fc23e8cb7182691ce20bac0508fd51ed2184c01c84551fc23e8c20097fb0b46098c11e855b0f521574405882f04fe3d1c781842f129e0bfc0f38f8b075e12ec00c886505421f9c1b880591c8216f47e1480b9fc23e8c200885f0fae12ec4a78f0300c2015c7ef44bb874e0ebc1948f3284d33f5cb7184551fc23e8c20097fb0b4602b47b4880b1e66238442f8269065216ecbfe83a709763c0a470c0390b4620bc13f94251e8e238478154258b4600e4417827f101608f43d485810af23d1c78182ff2b020a8c720837105763f0c265872929b13d1e15782ad099659d4720480b815a00e47f08fa308025fec2d18263110e0ebc7db82e105b618042c082ff1e065ff447e880b105e509413f81e3055a3d1abfec55b0aba17142138f8aadc75ffc26597fd0b4a184cb714bd18b462f44b9257fd9d4e3f5417597fcafff3a9c2ed84152ffb39c405697f98412048cac64f478d82390223fce7108fe3f52712c5a50d26192222ac131025e5fe20adc4cb05720aec1578f471c82056c22a8fd72ff6389409a85ed2d09389675384151c4a39c2bfdc6a30d425fe679988871f6d5fde0988499895a1a8424c57f5861a11f28a0d14104f921ce2978872a8635edca18960c8cdf0fa433787b0aa7b0924a9e41dd867a50ea0ecc1dd03b15fcebf9875e927f0df449f47058bce1c12bf9c947111e0fcabf8c5a70db507660ec802a9f831a247e057ef874206fabf6c0e70f615fae11c84d6afd308cc28657e78e8e1432ac8c1df2b211d2e3a5874f0b295f9600a802702d5550e0089542afc70bfc80157e1808a0372344c4af1d45182e34487b0814f155c2a980a70c16111abefc5810c955f4621f97d10a715f763e786eb0e555f6e020978aafb324c4bebc2f3062d5f560f180e28883155c2a984408a73154c2a885388927154c2aa86a1092514e63ae8538887f155c2a98607087d5f4e15c8eae88830284220453b83d214ea24ac5530aaa04c424a57d1a80e238abe7c14100555f3635583268117022ca5657cb8c0e111226ac6550a52355a0c6c4d909a903ce079818caf9300fc033809091331b4436a8898af830f9c37687b0809b02e4026407380e65f02be3c5f30be21652be2c6eb0e59) (ReplayFast.packedGroup 6 0x641b5849908624ba423584288933014c1b5890100a6116c97580ef016602dc0518f2d08d61324b5c847a81df0dac02980a31e5a1174978845b25d61fb407790531756126431c890188624ba231cc7ed08d6131cad884790d3a1ec224cc0a31e5a10c4974846b2f4e1a7423c40ef825211ec029812908b64bac22e92f106d612649358df32542182404f82e90b8609943f6859901463cb4232846d08d64ba41ff806117824bb46e184f901de108425a92ef090619cc34e87b11c1a4bdc3508901288e18e43ab81fd0a91383638684da81df116c02992eb08ba4bc41b58df3254218241748599112e511c0778e8c97830ffc2788e3d0b1253048c680351c1a226c5e0800c9c1b108425a849e9b87014c22d92eb08de04a404a80a31e5a370c9774df381463cb430e86411dd6210423792e90862414c9778129012a370e0d995348933014c22d92eb0fae4ba422e92f10fda0dac0518f2d093252d434e8483025210c4829449986d6014c22d92eb0fae4ba424c884d105e10c482981292f9250f490146b39082090224cc05309325604829805308b64bac3eb92e908620daa24cc05305e60bfc72392a086d7014c22e92f108b64bac9798dc3231a0dac93585cd0d3617e42bc85ab0d66480c175891b105e213445f8df308a638f4273978509324bb26f9c45b00a64bac00c80b928b24a843fbc2f31c8d1fb630c84f708a51f5e23580728be717ccbde436b80a6116c975836b08de38ac08c847c86d7014c979845d25e2116c9758e1108da0dac950804d09ee1a6c0518f2d1be617f21b5c05325e61a6c029845d25e24bcc6e1918d006a38349748e11013e116c975846d050a0b14184836b05d21fda1b5c06107fe09943eb87ed06d6414c97790b309064b8c0828ef28fef5e1427887f71c8304a424147f78fee120a71dc6b509491fde8298035020a3b2406787f70fb23bcc97190b325dd38ae029869b25e538460298efb25e5383602992f308b63bfc9754dc380a6370c9794de5816611bc2274dc380a6028c796845d25e2116c9758dc309ee37946788df3a81e4bba6f2c68b08da11e26e1c45d00a6370c9784d8f89f207e42a24cf18d3617f25d5d2ef00a754240298bab2d5a464a5d5c45b08ba2eac218805308b633c46729509231d33c6a84919099cb359423593f5190b003c00896c50855016e34d848280a7014c009890880a7339464280771946053422d845d0c4202f402996ad19e21034771890900b6363c980405399ca321422d845d19e232140a6845b0c4202f4b568053081a363e6b2890900124c2421892fa80a701dc6519301081a3b8c029890899e352bc6c784c119e237945f396ad26093796b5693129b1f4c0c5f3930a99e310c497e8be725f133962bd840c990b116c22e8baa97e31ac45f3c4f109492eae20695f5121215e482c90550022002471e90568d67169c2d492f68cf31bb4aa9438384a2031cabb42cd8dbe5e3a148c3830cf10a3e3e4868b2fd908fe1bd95da8137026c798823b047e1e74116823507ce1eac1f1828f06760ccc5f3428f81363cc405183e507ce1acc198801327ed026e710823b047e08b411a8c851d9e026c1a38f4306b20aac1478fc717560bac1738e6b2d263c6a147cc851d9e38841168235047608fc04d83471e860aac1ac8bab2d323c6c05182e52bf639aa04dc0a3051e3f1c14883ff08023e1404d8f9a85232fc47358c851d9e0a3c7e396991e360b9404f80a30b5e3a8409780391c425abc2098e3a851f2fc47358c851d9e3a8401c8e2107ca0fa4a1e82eb0b4220bc1478f1b2d9a0b7416d8f9b0c02026420082cd05220d247e6428f990a3b3c5f88e6b287a20bc42f85a105d63a8409780391c42027c49c8609059a0d247e68291051e08ba5f8c0a31d423214767803919ca0b341a48fcd1236168c417883512222fc435196931e36028c0238e21281a18247df820f2a7e03947cd809908020a42166cecf1c4208ec11f822d046a0f9c7a1835905993396b498f1b190a3b3c05182e717e1321611d823f0f3a08b411a83e70f560f8c1a7834d068a2f9a5f8d5fb1f8d2f9e7a181bd0e5e252a5e0c12d09492eae1f38c6c8523217c13286a3025e23f43eb8291045d156e2ad95d091bf1adc19848bb819a5792277c43b0e82073474184ef11be085c45d846696ef1a8409894f8963b0c14a2c4aa187620cc204dc46b01360044a024115807a5f3a087c10f042e0452465c7bd1112222c49789192f5a1c22259d5130966232c4784a0d8f76072429195e49413144c21d84ee94070944470c0ed2a56218a277d5132bce13ba443c3d1110e2c6c1e78b7717c623845f28be7061a2eac075962717a9215e429885691c32e745f1888716360f3c5bb8bd50a5a5522443c3d117ce221c1858bab173a0c445f287b70cae18bcab088e0921f0d3c3964887879e221c5bb48e187862f02443c52f17c521eebe284dd0e6121ae15182a10b023bf2432c6552d1d20a608186b52175207616d80b12b29202e1c3950e87230e448b047f987321bb439947dfae62465a3edd6431e991ea65518aa100551d6e2f482c0832f065c12695f28d9b04e4be645bd8e0244da2a7c61108a5132e2c6857f0c9d12ee3cf84d6892f1674992447f9bca33242f38cc6885f00dc1409695019d0f661c3909c87532fc41c28dbc864f18c431a8dfc8633)) (q (ReplayFast.packedGroup 6 0x1024205850d1d1a1412985c3db07c20d7c5325309aa2e5852982cad1161a2bac2028b1105ea14c43169374a43b1014204921ca6070c3c5325301870e3d0297ec5ed070258a2233c4070812102c3cf87a108cd4bee1e68a98a5f31014204895315994bce2038409231d235e3df88d6a5e30d7c4d64973880e102c36f8972a31b102420589030d761ce48c652eb804a005c08b80e0a5d30b1c44048bd8cae22f295fc65f29954ace1be8f40a5430c3c52e529f870e49fe1888028a4d70f3c01449e1880e102c36f86e113c10436400810ca49f101420384092691447607680eb22392b5e203840b14ee3d3456b522788624d2a4b9c6e112e5480e203840b13d63d344ec44e9880e102c36f86e109d12bbe5778f4d14f947ce11881bca327101c204919188f2120c8c7c0f908e9463657d9591153144fe32a8657223b2b747e18a5ca1f3538c0144f0383923c0a85ec47712f603245664929887624a285dd21925660b9488e509d818e5792546c30f012108de11b87b090c30bac88b46cd8dda0dba24dc3590d9a21849fe8a8c888f15542a9849a801b00344558446a0b3098c2d086072c9e0a02554c8a902522aa44545055880a4dc2829d36f26b2116c8914ff5a6d64d6422c91228417009400b820a9fc304a44544fcd80661684a1a827c9f8f1ee4a6d4f7193d610644f248a98afa10142c284071152472255fc6570caa29347e18ac09573195c32a8ae11f86299255ac79f0f2a1cba557c7c92d052a9e2a6895295471f0cbdb86551c912a362e2947494930fac18e4a15a4fe4dc24dbd71b28e525ce5458f4d15ed0c6e4ff89d513f2508c4e8402992e626dc1af8a49004a162c20280170812102c16f8a1500522abcac88a8d1546039416380cd21f100a61af8a4906362a9c55a8973136e0924014801f004a005c28b856111de22d47e3431b956a25cc4db824906360d7c524847715722a8c46ac6572b951ea628988b688cf5fac23a431b86be0c6c014801f004a005c3d48467157e3f3446a8aa71f7e08cc7b88fdf8812102cbf34f718a8a25ce23383d5157d235655a897304a60d7c52484090816285406595c31ee2200416388b5151a3a4c46a4fcd9fbe1a5c7e64fdf804a005c0704fc79d261ea2233cfc708ce2a8a7e3caa3156a14ac3dc8fc72a32157a7e3c40908161cec7e344ed8a5e09243dc84ed2bce544a7ebc69705e90d7e7e1835f061e11e27eac5eb0d013f4e26e87e309ad3f36202840912a62a8a76ec65111ea544a55ec365054d2ab6b9f82bb2e8929c6203840b02de05c44f0ca811e9a2bc24dec62f2cd926c62f48d56915b1efc2af435f86be0c347e18480914314a4288895b1f4625da413c827160e1f0c58648278f7a1efc58244e993623d344de448b8812102c245446188c214d42978ae688c326ec29389c286bf0d7c33384e886bf2ad4450850f12e62a8c1298461157e1ee4a8988f1124a102c204835f155e5644546966d08cf18d450a4461881610241af8aaf2b222a341ee85591142143c4b982531f862a9c55184e901da155c1f487cb1c9e1d1c4db87b1038e118455e87bf1e222852230d7c10dd629c45568175104d0d7e450850f12e6094c7e18aa7154603b421d835f0c42119c23080cb1429119e45688b1116a23d476e846686bf3f0c5538aa3087625cc012858b080a005c2048a1501c253d40658f17227e0b9c31a90fd06be2afa450caa309d2009400b80e1080a102434b895289d327847e18aa7157225cc4508abf1f9a13a455a4fcd810a25ca450c973010a2ae47e18aa701da228455a4aa9803e005c04848a191422abc12981130ca223d4a88851115512286204840b0a821d1c4db85050a1e2a8c55a80c9114119fe316867e9f8719c47e14fc7951a1ce446ad591155d13a607682530226194447a951109d2585c2878aaf1f4626da371c41911aa1b8a7e1c4070812040c23a4fbf880e102433284749f6f10142048419243a2bba7d1c1d52b5d3e6e298851916013e2e9b98f85a0f210c49a74f77880a10244a98ac49e3f15f42c5840508123c7c5624f71abc6567468e4f6b8206502a11ec3990dda0f9c1b8836f047a060cb9a87b09ed31bb41b794f729753d7e9b2957b27753d66316952e9ea7095cb154f179e2e489a7a3c25727fd3d0e29a8c4c9e770e5497047a382fa13643d14f338f6213f471d4f31849e09545e74f2d8db21cc2794c3731e4b174c37b8ee69e3f192c4a94f1b872e53520f3c6e103cd3c460e3852d019a54f2781c2490a2e209262ac5130a5a149462a4eff8a5e0924a8d4edb89ba1cca76ac5d30dd63b9a767c52b0a4a3352764c60d0c1e1ec2760c52719953a9e36c85b89d43052ca104e878f4e1e643994e71ae72489c2cc92249cd71b4436a85949cbb492c380924e9c7b3c949e347f98fa21fe2715c25702ba06f2708c0a101a52f2e599837d1661221e4438bca9be7123448444d382fa1bac26c84d29b8703b4a9c96132f6d2f9e2e68b14978317ac3e195369757094c9c54b1582f64242480c901165e021c58a4901810a020c5bf46b38dee4a7a31cc4f12c85126612e979886d70d2c1a0943a81df051427884a117ce13142c486b280a7014c07792ee824f11ac6ea40ef80a6116c97580ef016602dc00c801101463cb41b59053024e09040d18e56824f049c0d98f8286d7014c22d92eb01de) (q (ReplayFast.packedGroup 6 0x10244a983cd2901118624584d5039a2a5c28c86af08c2121a2ffc631141d121e202840b26c9118626a81cd09162a5c28c848f0f7a121c2ff83df0dc21184318852088c3102423093aa8d5f15f42c5864a88c3154c275843b15223f0c2308a448bff101c2058a951e9a29b22a0c5250a322bea290c3cb141d147e202937489d31b0caf744d59442123c27487c109aa2bb42058409039a2a4cac88ae50a3e0f344dd451f8392148445d44e989aa2bb40e68a93078e00a226ac1cd1526123c3da86af08161024ac88ae50a3e2b9c26a930911ad13560e68a93079226ea230c6570bfd073627481cd091e1ed423084d515ce14ac2a086af8c6a28822a0cae7137649acb36951726c5135623081cd0b1e15f426a86db091e1014361853126ee118426a854d039a123c361858f0afa1b6c2028409041e3f5c277d37d26c2116c89544618a8213a424781cd138626ec36184610f6a1cec27793a70ec2084c35744ef89d2123c0e689c3137613bc1af89ad058e26a22a0c48f039a2b14566926b09df1cec12a93a688cf195ca7041cd89aa2b4c26a8407081607347a68af7091e2bb42338b0111a22c2a233c4d515da13a44e48741080e102c0e68f4d15ee15542a0848f12e60f742338b0b15c61efc2af88ef11f6240c447865f14d213bc1af47418a1e3e8c7cd41cd89aa2a2c27489c90a82123c4b983dd039a3e8c585850f0aa21efc2338ae30abe23bc47d8903111e197c45b8a6888cf135427489c90812102c747846709b62aa20e6c4d51616135458081cd151613a44e48541091e2bb428888ad11de23ec43c83ad0e82223c45bc35f06fa543a3a0ca69058e28f22a0c40908161cdc3a08e8f160113bea87838713fd13a626a84e90e7613ba274c4d503c615042b183dd091e009400b897315a62c043a08b0b0f7e235c78e88ef0ca6236c7418ae325e6120c06f869709d1158e2b185370a662bb22b1cad30a6a2b122a0c4d526261cdc26a84ef83c615f4012858b002e13bc06f864f09d313540f1854d091e101420492f909d23dda277c4d503c615342be858b09de0c44327948100524be4a778f7689df13540f1854d091e101420482f529024be478f84e992a609249d38ad289ab22dc24784ef1fbe0714245850f0ac613a44ad8e1f0a82209c2058e4f290215f42c58405081253d432588dd061653cc26a897f019a3c5c1fa8aad025240fa4bfcacd15822934567865f13611356247858f0afa162c2c28a21145a28d450d85e909a923762c7857d0b16161401483872bca538c46e974a92b7163c2be858b0b0a0c4401487c112b522de27488b7091d256eaf294e3159a23760668a2c916f278c4f887bf1e222742274c56309de122c287840b1c9e123c4e189a30f7e13a42af88f311ea24bc48c88b7138a17b494f8708916f13a42f48709287e0e1c978456389de122c287840b1c9e123c2b189c312b61efc129951311f6223c1e880291016268a2b1c8b70ac623745664563891e25fc3e0856292ff0f4401484ef0916143c7ef81c5091e25fc4bd8e19070e257a4bfc58f0afa162c2c2949d213a28b245bc4ef1fbe07142478ae7158a25d43df949c8a271014204935a89df123c277851315ca2bec5148ac90f7e149445b897704a624a42b38a5911f626dc1af48b7862243e2289c8b70a26158a494c2531756032caf44513a9c614442898ac4916f13bc5738acd0a3225fc494847715ba22dc95049b7911e5ad24bfcae706be297401283a70b160b8c56685190b1e15f42028585002e22dc56e847712f628b407080cb2d9124a64bd848f080e102c1288aa909b63d34540963f0bda27c246ec3d114c919fe243929c8ac70f4401444ef8906150433f88dd0ac613bc32a865f14c113be41384ef15ca2bec57e852511fe23d448c95dd1451241e203840b0dbe1b8457748dd8aae209c1ee848f080e102c5628acd159e2afc56488d10a221d04563890711fd158e2a0867f0aae209c1ee848f080e102c1af88dd158a2b345678abf1592234412a85110e822b1c2b189079e9a23bc7528a7291bb0d7c2a0867f104e241c2778afb15fa0954ae58a2889df237428984ee91bb0f7424789e111ba2b9a483c78d0caa2c1457e8255039a282233fc82707ba123c56a8add15be2b642a888d10a221d0456b855f0dc223dc4838657149e59dc1af4541880e102c97987a7138d123e24785411539123e49484090816564424785432609123e1e6848e8a832c1c5688929161a2bac29288ff11de236c55c8827091e4c2c2a884070812102c33f8b110a822bfc3a08bbb12062bd436e89b68cff2c1c5688929161a2bac29288ff11ea246455c88270cfd24a6203897f091e102c4948aff08123a3c3cf89c7ae363f82494cb0715a225fc23b8ae115d61494188802926c623bc45a8e932605123e4bf8ad115d6123c2a28aff125211dc90e8ae09253271c4948b0704922bac5688525161a159447d888f07a25574014448f8812102cac88a9d14722c1c4e3824915d62b44292848e9473271c568858f0afa162c2c280cd14712996a77802892532c1c4e3824912fe2bac56885250b1e15f42c585850812102c588854d0f7248bc98288ef08ee236c570892915fe564454e8f11147125fe4bf9359160e2b44575852504a6158447a86510196570c5328fc32bc62b829acc58f0afa162c2c28a38a627) (ReplayFast.packedGroup 6 0x102c927934b26a24d5435082b50b86166c4f289e3087a17ba2b1d285086249ea290c99f010e27e2275c4eb0ac6260a247c0df072a123a275c0870106257a247c48f09d6147e4fc899f039a007c20280170126021c82f44eb891e148406f84eb03de53cc7e194bf080e102c7a6851f0a82021c2b1c08512b113aea5f840708163d340e6858f0afa162c2c282391f7e147c2b188c712b2265404284ea8ac7021c2a0c1cd080a417a28fd4bf039a101c4c1895f1ee2147a290c48f0a42101c23b81cd003e005c4c38a2513a2286c049808709d5148606f86ed0f9e101c2058f4d091e2aa4290869b0e59148600b801f012653d42038477039a037c012858b080a1c7418782df29e640747b891c502464aa417291128a3f020c8304513839a4652275c41920c113a612a92be896f5bac836448f89d2037c33c839b29e2123c0e68405081612dc19e87de89d3037c26ac33b29e112de0e68f4115cd123e1af94f289175544582431b839a1014205931e839b122c247831b01be007c2028017080e102c0e684d313e22bc41bc8a810cf253cc7e1830f15ba02444bd8419010a41c20e6c48b039a2672247c58f0afa162c2c2848f091628b2247c48f096e122c58544b78afa16142fc848b06360ddc06f89f106f22a0437684b0891f15f42c587570c92122c18d87bb0afa16142fc83db039a037c203840b13e2267458284d30bd644fc3178af1277a5a347ec9393122612dc8c6448baaa20c6a243c52f1aad0c6e18d835f039a0ddc00f857d0b0a005ca7985f9090e024c4c194f52039121e00f8017286e037ca7a835f29e619e420584d30afa0c6c2c285f906ee00942c58405203a27544f589d9044a279416f831713a2048c97994a102650c6e014835f003e005c188809129e60c6c4af94f5091d0c6e00b80df00520c4400f809106be53cc012858b080a102c18d84d30cf253d416f848f13d627c44ec89d10dc627947df92eb0d2e04ca18dc35f005253cc00b83770622007c04881cd130653d424541cd839a19cc27584e9049e474447a891909aa0ddc00f857d0b0a121c15385f906be00a41e894f5203a0c6a275c4d51152062c203840b09d5073626a88a90316101c20581cd09d73d3426e41cd839a121c01441cd839a0c44542837f13f113a6540837f13e1135609481cc89631f24b44448786f60e144ec42e381da567a0e6c025039a162c24382e3003e005c0c5808f080a12c44ed895f13aa274404182c7208912c6243831729ea53cc00f80170316023c247c37709171a6c80e4487803e005c0c5808f039a3f0c1af83eb06f60e14a55920312be10640418a0313f200942c5840705c253d44e89047204a0b9c34b908688c33fb42f142fd90ea20c217ac8051121082e14282fc839b07341bd838513b20ddc203840b1e9a037c19586cd0316005c61784dd115107be3768372839b0f0c01440df81be073454783cb03de123c10586c305e9082e06f8acd04160bd606f8ad28417082c06f81cd0812102c54795911591082e24781ef0a4e22b447889250f7e1ce43b041ef958a037e26a81ef01be13540e6848f0b1e15f420284090816082c36d85130a86564454f86c326c1082e0e684d501be0bd42898521080a1024205935726c212b48d3820b224203341e583d513690bd606f877f0a25037e26a80df03df143c2a0848b090d037e0e684090816037cac88a9905ea102c2049591039a393c4da82491fbe071424787bf0abe23c440f840b081256444da8a0f019a07ba17ac48f039a102c20480df2b2213542c7857d080e1b6c9898a9f0f3e1b0cb8d905481bf0bd423084d5039a12c454c84e901be0f342a240df88ee00942028017079a270c06f90bd240d13a626a848f0b1e15f420286db0a86571c58544b185ea118423b84b10a8615f4012858b080a005c204864f01c2254a258c3cb05ea11dc7e181cd091e25b45228929141d11860e6846109622a44274848f09aa163c2be840509d61b6cae38ae289d707341e58a908963073421d8a9709d629f42b1851f137e0f2c247890705ea1354580893f00520c44258451f839a2a5c2be858b14520f34580864f0c6a147a2b1c1cd09d22a5a275c43b09d513a627485448963123c3df855f11ea19444bb84b1145113ae203840b1e9a073454b8563079a150c27545638a8a13ae26a8405080e136c7db934c8963032caf1446195f610ec56e42f589aa073424784070812102c17a8a9b2b222bf42a98519104e2c142588ae91e9a2a141ef86e10abe23bc23084eb1206194c8c9446189aa0bd42058409039a2a6cac88afd0a321184202935b09d30f342a144b185ea2c14413846109aa102c20481cd1536564457e8519091e13a42af88f3119a12c2274c6c3079a2c3a230c2f5160a0bd42058409039a2a6cac88afd138a135428c840b0812564457e873514690bd60e684090816118428782f50ac61514ac885ff09d1158e17a81cd0ac618c41e68a0e8ac70bd4230850f08f207342b18fa925f5158e7e1848f227e195cb4b85e913a913a62038409081656447ef8a9904663ea4329865508ea2a4217ac4d5091e163c2be84050db60bd427486c30c5a4df2105c123041513a623081cd0812102c54f95910a85118626a848f0b1e15f423086db05ea121c274851f0c6228f2243c5630a621d044e444618afa162c3258461080a)))) (q (q (ReplayFast.packedGroup 6 0x1c1693c9345055e485a360c5eb00f119fe135826f08c1138635984e08cd72ab4ba18fe88cb70aac95845698c6218b451d42cb820619c4145402794b60b2c013954f148d0b2e0138a4704aa296a164c52d29c5009e50089d3059226241658a3f0ad2009c135826f06fe0fd41e7865b0e6a51dc85d465b859628fc164898906fe196c1e789ab07a2299c0b783c3148609b41a88a5102a214d48bc82ad0cd5196e1e789ab059226242b4826b24320d443a0916485970fd4138826d0d662954366836f0dba19fc164898914c605c42b483c314861cec3da82cb14be196c3af8a008cb715a44a1892f0e090b2e16489890ad20c444b189d3049602041c59168859309c413682c91e3628fa164c5690786290c135802304da005416583a307a20f3c53389ab14021cec0e3878f2cc256ec360896301ba031c3b08823128a1d7c52f89d305920d6486582e70cb61d92360c3c314860f4453382cb07460f3c4d5878f2cc22804135857f00461634136858704de0c444e98a5f0c9218bcbaf86c1256217e41ac85eb25351e3e1e18a43079e26ac0e383d114ce1cec500856910fe21e4411893d0ec2258c1888a5f0ebf1edc317875e8ec3031c7748a5a85970fd44e98a630ad209ac2c6826f07020b2452f83190bd2485495793471c1e4d141738a0085930f0c521895704e209ac011826d04de00541888a0112c60f3c4d580dd018e439c87b910921a20b2c1648323064209dc13a97088e83054452845698ad20f3c4d546bb8d3617da2b4c5690cff0f44533456983c619fc2b486ba8e6b09c413583548d771afc138826b2fca0e7c1aa45698cfe0f0c52181c70d7e09c413583a314a214d41aa8a01029a15a441189450d5e297c18886bb12c517fe26c85fe8d77071c52d8a4b0f725272357c7b7137915a62b48a5a8cff298c3618a508cd7090c40a94ea8813077c204465b8a6a2942327c66b0611191e3e089968bff1bacb05817d04ba0c441d197b128b511a616386572a6619ea147c017051d106620c88b5119e11a43c78f4885eb0bd4b2c45e38f7e3c622c7c4c10df9162e15a82bb23cd161617f83148afb1c3438c87b08a8302bcac645219e4a561228fc7a70f321caa289c6e90bb113ae020809089d33d7c8a2845b273112fe15a917a891f005c3a687512f8d122eb97905d0d56426a02fc5c500bd122628e85350a523812243c103074603e4189440b8492091c1228b5e881309c413787530781101e2978762880b143428387470a990d7e00b823901fa04040e08115037907366678c01196a482466a413789ca38e206fc311074901e63e28e9680531694323401f867a1cb200bc57d0b0a007c00b858f0b1628b2012ce572039007e00b8079003e281432b955100520f3c1e889d1135228f42f58486803f55441af4017804a10240c58017003e024c2be858500f219cc2fc94f5039a037c2028407238a27c489f8137010e17ac091906b1ffa0e7c175815500511026012899d00f219cc0e680df0afa10142c285f913e217ac1d09324804b55441af802900f219cc18b80250b160b7c2be94f5080a0f44324812302650ff6908933f05ce4ab218dc7c32cc904de53881cd12f64474041824b2b4501f6218931a80f30ff409b807d00f2123c204831b2aa225ea18dc477061e0c6c244828708151226aa88a5c8817554452e81cd01be101c2058add1e8a216440b886d2caa2bc426986eb09ae26740b6824d03311026014835f003e16141538405002e0c444b4809112ca0a1c81c43fd826e01f400f848f0b0a0a9c06f857d12fa17e41fe848b00520e8ca7a812920390ff62478a8500f2267c28f816f07fa00a42898b0487fb0e7c06f431baaa22a0209bc017003e0414048807d00f2123c2c282a7026e22a406f8729080a41ec81c82af29ea408a09bc079002e007c08280910a8101f603c801f091e005c4fc89d900fa257c04880df026e260c4f8955100520e8c2a04137839a05bcb0d824b10321944089947f01d23efc4f2407d861e275403e898302de07344f8919524fd01f623b89e50cbe037c20584d3117227aa03cc48f01be102c18d84d309d227e44ec89eb13d227c403c8477061e279411289d480f305d4372855507be25540e683fd0812102c4af86e300fa01e412989e51f863efc4ea80e90466278c292856111e623bc47888d310da1fac49284bf097a19fc1ae81370b8a12244f695910a1a3f7c4ed873713fe072c3dc86bb0fce515c32d882a89d30c6c00f848f0b0a0a9c27484eb0bfe0734042852112f625d4143896506be386428788a089d702144b444e981be0c6c20584d3091e13ac23b830f062200a42ff85e3150229e453b8a410f8e13a22ffc3a101bd178e00f8585054e0c3c2038477039a1484156828714ae293c20c94f5241d13ae03b801f091e1614153857d080a101c2fc8563055a53d48e2443d8a4a386218dc48f039a101420384eb087a147c98d801f0b0a0a9c18785210bfe01dc18d88a9039a037c2028431264a1c742f193288a4307342029270887b13ac03b88a901be1ca4390801f091e161415381cd080a101c205852108ee0c3c2b185ff130627c44ec89e313d2149421e933108625dca2ffc08713160a1c4c645e3839a260c4f889d913c627a429284ad266110f603b88a901be1ca4203801f091e161415384050ac6099439086fb07fa) (q (ReplayFast.packedGroup 6 0x96c1e783d107f60c444d28a3b14621cec32b87b70516288c2aa86e512060b8e477961714550a2e37587a309b20d4439741ed83da0c4401283d11462024c32a826d07ea49e42b48a1683db0094049802705e60c5450884cb134a091c1f6888510aa1d820e4c02707920f2c20483c3134a28ec5138a11048e39642918a0d0eb2072444688851046227c42a81ed2ada3d1401a941a84e300941368271140e1acc5118093004e0bcc00e801505c60a2c32d8a3707160c6433f831312c202341fa86b1810240da33fc0250716132c18889a51422090c3838a1c8633009451b8093004e0bcc1368a31062a0c642f483f524ed0b8e2c8857f0b1a161c503828b28e1024e0728027050e0094135826d01260b8c80e465b84e209b41ca86cc8127007400a80930516281a072c69b0afe0392171c02504da09c40138287140e1acc511828b130a05c41bb83f5072a284451b824d0d621b7c15a95d4851709c4136839329a900961718123004e0bcc32d83f5062a0b8c012826b04da09bc46e828b050e17dc136826f12aa255a145c39307420ddc013828b150e29bc3e083ef110a215468e847714e9196e33f82e28cab15fc2c683d106221922145c027058e29ac14583c908120f0c4d78a7b127a29ba171c025004e0bcc135802304de005418983c307ea0f3c32a80dd05c60a1c4b38a6b135e0b1c06390cd055643da171c023002a009c1798313079e03741fa83c304d609b4137865b12b223348ef90cb058e0b8a32dc26b04da09bc2fb826d04de196c4aac2e705d6438a33fc8dd025219fa2fbd0cb0bee47b246ec02705e623741fa96e091bb009c1798e8b025209ac2bf826d0b0e500c80e467f824609ac136975f12b609bc33f88dd0562241e86585f785d2477a072c5870bf10096012802705e60394b3c428b94d60f2c54440e5803a005472b83cf07ea0f441e180e5004a2564013827104d615fc13685872ebe0a2c18885f70d9a241c1438a830c5e2a22483c02704d609b413791e123be0b1c483428b804e09ac011826d04de005406e828b0cfe237416382b123bd03960128959004e0bcc00e801501ca0c4c04683f512b503960128959004e0bcc011801512aa04744ad83f5062a132c072495b84d609b4137975f05ce256c15682b72e59256e136826f20860aac81a4955804a25644aa81290cfd256601382f30b1a1a4cb858e248cb709ac137865b12af09b4137894292ab09b413782ad2dfe250e93382e521e524feb829727203d009601382f3004a0fd41898123004a009c17983f5062a09ac136826f127e5d6434b91ea927f009c17983f52cf524f61238523141a0ba43ac481b849a206a483ca6b06fe263a012c26d003a09ac00a802491bb09ac137976a91af0d24bee48d18bda3d2a467ce211dae0acc75e48cd84da09bc46682b9055643c41729264919b09b413788cd05ca497415792ae919b439c1579118846f08d411b48278492209a463c2491f8d22ee37092fc847b1f4411e42cd8f7a0b3245cc24f178122de12a9430915b16746e24815902a40fa3d6c3030f592066127881891531f1cb334499828e2a821cbc397093122862ce97d2811705e4045441584aa1052448c6e72f5521d63e3978090b302b4b0c40ff802e0bcc01380fe800f00d4003482b8b465ada412c2491049209e3dc93a08d07090c34147ad8c2e1eb240cc5250ac11ac61c490168c771ac431d4815856e5cea3c7c5332eed1d063e094608997048c3a083d504d609b413784cb0d3604a4ba3474187aa28ec515831114221d04a714765849215923b0cf4508ee28621ccc27104da0e64366465584e209b478d42e39366031c4b5428b92d6282c4c780810cfd04461799444804f0a2c0888ab107a20a2c0888ab1004e0b2c56d830b12f203b4515830d160619545849485079e2702088c02705960a2c56d801d04d609b400a8761061e1a6c4bc89ef01da094417180bd02221944048888b203a0ddc1f642e38eca0a2c13680270ec20c3c4f7869b05c60074135826f002a0244bac4765851609b40138761061e27bc34d8697003a09ac00a809123d51d86171802705960a2c56d827104da2c0c32a8a490252048c4f78761049a266c3b2815506ee0de4a6a8a7e8ecb0a2c4f7826b0afe09b42c3826f0bf25d623b0c7c5004e0b2c1458adb0caa0b8c135826d04de556cb55888b2eb224643b242e394560a2e3b0802705c603dc145865306160c3c3c78a3114221f0caa5888b12323f523c7c761004e0b8c07b828b04da09bc0918129061e09ac2bf858d0b0e17e4bac91eb25aa19223b0c02705c60c2caa889dc85c70b8c4ae82530f1e553c4ee42e3804e0b2c138801d04d609b400a876105c6023440a901d06ee3d044b78aa51322094c040947f1006205c0cc816f02e229bc3598aaa902b1d8440a42e38ec20b8c40ac5db0d36554401382cb12de2a945518ab685c70b8c135826d2f3a0e8480e47b5ae6649ca35dc2b123cd0b8e35d876104e209b417189dd13f63d04797837706fa2604a6a89d68d7715fc2c386ba85c71d8401382cb04d609b4bce901d06ee3d044b78aa51576094c3df808505c51e3e4e68027061a25744fa87b50f1d06360be818c8ec31d8401347b587a62684aa4852913cd1e3e4e689fd2c06279a3b0c30d0ec11d962ed86808ec30b2c24047418a4e287239ac0ed132d) (ReplayFast.packedGroup 6 0x29f61278b1694f71d6420c471b8b021c6a53cca3f214129de26e87c92f8929d631a8a4c94e71ad4538c145295d29be3bc87b094db18d4b1b4a6ba32e4c8c257932894d346bc806843123491bc637a86f10125299e1708a658b120cc2531c6190f61298630e94a312c207c238dc5890df11c3e387871b0f61297e257937494bb00840c44a5b876a02d474f4a59876a090252bc3cb294529563b787770f61265638a87270f61183ea5289950c1e2902528c3e902ea27ba07fc22b047203fc0dc44cd80e21332527c46b28d529369bc8f3520f9292e358872c9493067c0d48240948f16c47d64a458baa2af2521c0c7186d29065188648947f063c8e94a3d8dee061c4e08408947710142a24a398e024b5a0c0c2a70e0e06041204a378f3e1e543964a35808e3c52518c6b103d928b62d7864a945713242144a29836206841204a27834606cc1204a258e0e0902511c121022e0902510ca2121be166486e4a218b3a16848ad4a1d82ea513250dcb9517262e6c1128b9e94332d145a1837d169d285e8548354942307a441b8035101e1ff47834a0f8b463aba506cc6d18ea31e41128c6a941700dc708455985d615620f9c60703e5282605b80b3136527f64fe8a09226a0b949614a0985ce0bac87d4a078a0208da502c3bf05c1280e57983f0940334dc6948cef044a33fa247c3e5091e1ec24ffc0a10ab127f686a923305d247d24fdd1fd21b60ba492944cd899a57c24fcc0b708a527d6115959a93e30f9c0bd824085f3195c17c40ff82be059c07f49ef84b603dc12049ed88921d3cbf4847493d70e4cb2049e9abea54240dd49e781fe0c224f2c2ff11b9278e037806b04811fc61c788770fe1278634d8129209d27761dd824083eb07d412049db8dd6136439749d9a35a46a425491b28a2f145c70c49d7816a09024eac6ed251121ce39d887293a71694138958a92835bdc815405d80ba25022e7c05d0b9d182e02e860a851f0174147457d80ba15f24e8c05d1d91273602e8f329393017471d49c780ba3d4a00bc05d002d271602e940e81af017406b481d80ba207246fc05d11bd03be02e80ee8cdf017433744a180ba1282377c05d0ddd270e02e97a282bb01740ae49c180ba512235ac05d0d691ab602e86ac937f0174bd349bd80ba4f5a4ddc05d2a6126de02e9786936b0174be049b380ba509a4d8c05d158526be02e8e308bbb01742ee46b780ba1ada4d6c05d2c55051602e81448633017418c49ab80ba575a4d4c05d2999268e02e944a92a301744a849a180ba52d24cfc05d1d7d1c9602e872483db01740f6499d80ba50624cdc05d2659265602e94128277017409d47b180ba1ec2120c05d0481264612b8d9d0379129e02e86b5094d263e902835923cd10ae02e89410855145e6308516930304a44c0498d8d365942079c28701e518a61e182dc8ab350f401b96a28a37160c2bd85f8800b0014bca405d8a3601742ac86289317093c36f8e7686531aac19449898d4216d24c3c02105c1261600782a693070f4c18e4981835602524bfc5e70bd6301a4bec123062d25ce1c38d7e8a37146c1ea897292f70dec6bb455d8076505c048451b8aba15644bd8dd91bc6146c6e6497b92f6149c2888ddc8a2f145c6298515189525ee6e985151b95145e28b852f1bb925ce2ae855912e625de4bb85292d8d25de6258511188d25d62c4857b0c951576754855d0ab225d422686971d6225da4bac69712e925e6007941692eb25d44bb89791eea115c7ab49798af2542a4bbc9771cf211647d5497788ba115c73349758ab21574a368f231eea117473049738ab225cc62b8c4d0a32317a4b9c5591cde1e3c6e6496f92121034007945c821b092c08648298ce215741f4882892db0ae415b917c92d71e9c3cc866d0cd225a64b0872e919f312446749678f7256a20eec34903b9101e3db862f080d1a56372929c8c171a543054965879e0c524b1c52b1c31258636c86d30125257e8018e38812f081404b495d831e2dda17dc2fb0f1a56ca4adc0c72c49202632b88088aff0ba492d401592b600744e6826b0afe09bc00a869727ea5f0c099495bafae009a4acc81f2a49255e00e89cc928301c462d493d8192514a2b2c52b0ac9237605c861d05bd2336080802a913f0e4caf648998f821d041be86e11ef510663d387990e59043607681710106106408648098a563d623f5c8092b991d862e685f88b9f173cbd24017802e38aa3acc0171cd517ce00b85f2822b005c08a474b802e1d2a0ecc01703b11c1e00b95de81cf005c07346b1802e5ef20aec01702b919fe00b88988cab005cb794595802e5cf22c6c0172ce115a600b94c48997005c6664409802e59321f0c0172b690c6600b95f885c7005ca6b4271802e25020f6c01728f1072600b94668303005c9f54175802e4fa206ec017030100ae00b802a8127005c2ca402582e24652011c45b24f900760498025004e0bcc00e826d002a09c40e4831312c20fd40118a3702ea2614046837f0d61008e01281c912c2009c1798313079e2694011801501ba0fd4138809304da0e0487380c9142d05d601281c912c2009c1798313079e269412283c31416071c1e88a3b01d60fe41fa83fb04e20f841458a230aaa05d43f582e2839309c40498025004e0f842c8857f0b1a161c08281c9141607b41bb837f07020de4a388a371422))) (q (ReplayFast.packedGroup 6 0xcac1e04d2985ce0bac8814137826e138a68ec1fb07620f5a574d1e5204d1956574865492bb00c44ae4ccd858e32a2661c547159f0f5c1998ace997f05d4015813b0379325e30d82dc990b4c9c88882e9254d2dbe6258461056e0ac4483975e80bf0ffc02f4b05a1420adc9264a8397122e145c594ef16dd243ebab8bcc8877543cb7e85e2877f3fbc81082eb20d90cd6175932681bf048c1df869b01be0cd43e7868f136a243c1ca8a3706d60d0421d490f8f9e26d41ca8a371dc604ca21dd4f10dda0e5476d43bf866a037c3e7830f0d1e2b0c4da433582460cd2079c43b01e50cd634d83350252328c23b80df0f9e0c3c08c83110d1e04ac64283bf04d210a43758345121d0efe65186412d420efc1f2834f069a0d141e583c92f8a15344a9955f160a129caa88d9b2e562a0cbd04c8581be0d141a7873097370af415b96f91593437417491fe8ddf0d24395433581be1f3c23b8335061e04a408c869b06221a3c095846121fe04ccb4e95091dc65d1c5648b9b08621bba5cdcb9b1ce63b5c1728f2097370e844ca84dd081a24246f9857b00262e6c26284a50a0209025cdd14724860b949674ac986aa1cb451b97c50f561b9c4df849913fa090421881432df2237c1e58ac90c6a2c3e66d8b07aaa232f2564cc97197e32241128cc28ddf25bc4fe433581be1f3c23b830f0252046434d868f02561bbc19a43bf960e0f9451583bf137e15f44ca97c4945701745158240952b28dcbe289be8ddf2b0c5cd8b311782542477183e5075e26541aa43358f9e2b0c5cd8b3117820f941da82410f621bac77187310742041e52e82df0af24fd400780130311037e23b830f0d361a3c34e810701be04ac08c81290246328c37781870dee2a54134807306e60cd43594a95952a5a82377cca308520d34a0484e32391037e08380df068a1bba3eccd65190a0a0a214c427085215dcb7246ef825604a41a696c084d32a3c95a82e91499037e13483110246037c272894b066f4ab499f82e9222d09a6083812b023204a41878269068a5a841f297192d8201245248283016a57aa134c10708ee190465183110252048c4a580df161e45fc564905e820f04ac34e868f06221a6c08c8129061e048c23b87d907ce041c69486ef00e609a468e83368ddf04a40918477061e046434d83110d1e1a7409587d9020e34a44f890ff09b605ec1f386f71e9a1bbc3d88149199934a627290fe9a3b1e7c4df4ae187ce510c26d86f722c21ec40398ccc820f041c4eec9dd07ce2b0c1da8acc9593021c5ec8f4117912a561f381870dee09041df87b093bb0f9c16e881d0c362b22083c3e7020e27c40bd9491103a277426d41078c822b840838a95178127761f389dc94f329e468e949f05d6250268ed02b05d63fe254ad2e109c6109c6248bdd0792302431a8a9512da33fe92582bd20552a561e58a949813428486793c695c319041f38ae1181227760c389dd28753026271905317ba3122570c64107ce0b7416d881d0b0200640c3945909c640748298b0c8fb30c4434d8129061e048c23b810515c230241d281332d3a5d1ca8493d508c231840c5840d121225bc2cb8579002227f4228843100b25be404487d9106209fcac44ccd8462135c28084a498c33314aa88cb09813048c625894b0266302426d90fe98b7329465e837d19c1312e9588c4b05d247c2625d0d105ce43da624d33f10c24842570c12b0d3a1a3c188869b023204a4187812308ee2b82604c12902fa5424a6f4b0f929645fc5864ae197362c3c1d28b311812041c57083e517830b7476f82da95c32b0c57087b0820f15dc2c0810695c32b845e04c098b1215ec0834bc185ba20742c48b9f82fa1be2587cb9b161e2cc4484804b2d812c4680e88cf16212e6e5618b0707ca173c58383b508552cc68e28a4d05d62a3a587cac312962c3c80e97a9162326841514b0f8c822c348bf890900220b7c2bc840c961b2e1c6628cc91e5e32c2585c339068a0dc2584c25b15c6537a583c2dd05b61604a7f4b059aee375c6ac82251b8d2c0e4e08e0a9603550c70546f18de2563a57fd54d07ad2bf605a8f62937b35c4bcc89bc95f7528c2864107820e4fd257bc02105b52bd630f809295e308b411d81b895af2b5c1eb4aef816a0b82576c5a515a52bae2d2864a95d3010c0df41818b9a278c0c049c38b4e1db44e14ae7815e11d2572d45f033526f62e689bc95c7059c2b44ae1876a231437c4adf86560f5a56ec7a70f321cba56dcea128751d361f287b113361d3252cca5910392b665138f8295af0ccc1e04ad58efa16b4569c9d10c912b46a7b872d0dda0aa2561c61b15852b3e3a9900494bb006452e4acd84822b261b387b0958f003c0704ac5a8761bf2561c3b705b92b0635a94ae957f453c55ec70122a527563e889d495771f44a7b4ab980ba10b255bc9e305412ac612c8210955b26844de4a6f8ee229ba555c79f07660dc2554c39512c21cb2552d2d507ad2a8e0fe895295431bb41ca84b0953f1f244da4a9995322c4a54ecbff110232a254dc3932b1d2a661bd8b30952f0dec6524a95981232f45c88ce119b654ec6654a9393420a9a548c249048a2ce2547d11f224e10c47f84a8b86ca1ec2544d7852f291d363a680928ab7156c3798092950f1394542d7c509b92a0e218934b26aa12a49a74a81ac3a3fe253fc0451e29) (q (ReplayFast.packedGroup 6 0x1b7c64e4ae18a6614dc6fc4a85a1b2116c91c4a2b85c62bd24ffc45b13fd286e2938da49403093c5e449a18a5626824eed37729d227624dfd631137d27260a289c8937f0794293852918a526863dc951927cd266e29585251b61156e2ad87b093172c5412d89e313de51624afc35507960cc24a4c9e328b123e673b8d2c919f34642958d08912313cc2a147a9870a0de45ca46dd870a3d022c5cf411a7d145e7a08ba082d32e9c2958b9882c305840b4802a88ef5d742c59295055a492a188c7c107dd0c3e0b3815f0055037e04f8558804b0c4406f84a70f521a6c34e812b0d1e04640948477004a0c4418780df0dba145c1f3817b2f3227c4a56813b15c1145e36285168dbb1b7426c889129e20cecbcc48919122328c1a7872d0dd20a8c44c8d0f2aa20de467c48999cce4c923d4c69b0d3a04ac094802506220c3c06f84a70f5213a428b8899200613942a58ca32391226680e91611946138c99047a98dba1ea4376872d067a5c840f547a98f522246467901d16222adc1518a370eda0ee4a4481d507ad1ea61a78a848dbb1cc4354949b069e1bb458846c5a05e345c1bc8cfc8cbf400c794454ba4224cf415d906689d313a468b8385174913a61c3838b172d129e63e8c732e2e14ac2968c8307aa2fda227cc7116fe0dec63641db856e0aac81d41079a12554468f40f38cc2198c4b08418804b037c188830f004a1f2c27481db08ee1a5c094868f0d360ddc1a38349079603cc28b839309c903ce1bb83a1154203cc3a389950f06143c47c81071cf23852079c0f31e82339c6808d0b1a221ea4684428f850a0a8c112ce211341076e06f8311061e076c12d847702520ddc1a383a1072659a411241db89d200943e58311061e037c5b984770d2e04a409181190d1e04ac34d828f074a0d2419983e712be113c99b8747094e076c60491c91be64ed48a1845d0a39076e6ea81da889f0e941f3834506ee143c3b88a6f11f226fc2a58365210640ac81d82af1eb90a3e1bb8957051e0d24b8697dd0f2e143c50d88f9089e3604689454b8f061ec428786dd1316575470c8d3e89d30f54012428f87ce1bb414787e911221db436a82e3153d123e2c085890df2266a112c4e919da33e469a82251a4d0096012837706220c3c06f848f0726145e2748d1319da31f467c8d3f050e17b444c44e99e8233cc68b8c7103ce339a247c3a10049113e70c8d0e81e7347c6768c7d19f2349c0798d3887cb173c55c41dba006597421341079c3239bc5d0816f19f100961bb8311061e037c01283a5020e0464347812b0d3a277456786c50a2e2522083c311004a0ccc1a383a502520ddc272825907ce0c4418780df12be11dc34b812302321a3c34e869b020e07f40ea81db094e25bc6f98e8b1812450c22e93b483b72a8c7454107842239cc28788f8804b04a41bb80df12ae0c4418787cf03b6328c22783d7072a0f94247969d08ee048c08c868f0256041c38a8995133624341dc844d0a96090401284c51be63a2c73584e90f1e14c461140259402286c0128d3b1a3e14dc60e4025a4aa23e463e8c71004a31e2083c1db089e04ac347811908ee037c4ab831107ae123c1f2839506921f3c1bb830f0e565f743cf8a01020e077c2a584a71be63a2c73585312769041e1eb83e515ae041c120444f889e076c65187cf02520ddc18880df04b211dc09181190d1e1a6c32f8ee30e2a542420689091d1615e400884511c360ccc5154e1b9c6208da515d3d50422143c47c8e7322fa390c70d8e4b1c4e38cc71085c30d46100482c48f991ae38645d0808718f9235e5cb808718e1197e34d847706220c3c06f88d70cbd113eabd81db8f9e037c4ab8311061e1a5c47c834507ae0d241ca83e5091e16e40ed871508ee0464347812b132a1d341dc8a2b156e144a0edc0df12ae0c4447c83d7091e0d243e7830f0e5611dc091879f1d0623745678ad703b6113a741c54d1fea3a2a47cc6970252037c4ab8311061e0964741834908ee048c08c868f09ba3a2c5518729068e0d141ca85b9009e028c3948995158623e2551d46b154523e61208a2b156e037428988f901753a2e6928d091a3e53f468d465f86ee0e541e4865f1e82343e6878cf319ce08946854e83825211dc34d88d70f9e1bbc3cf87ab137e4722247c7cf0d1a1c4c2474e73848208440b6850f1ce51e4e27b85428cbf33b4693865f0f2525266a08ba11a7e34b44a48c1c92bf257c35946c59a26345c5cb8d190d8a343273ccb971a1a05446084e77a7a646da3c9cd411a2633b463e8d3519f234143dd82870f2539ce7398e6f1a261ee468c498b9a26343c68b898b172d39ce7378d132b4e2e5a737ce1910362e82735cd2d0a2e3432733d271056a417a702c52b1c0939860ec89f88eab13dc3aa4d73997a0dfc6b94dc5a0d24d0c15d92129b0338ec5db8dc51b01395eae487ee9c7705bc40d4e39971632dc1bd8c9e9c630ee41eb81d5290d38ae6cd8c55aaa2373254dc3d706562a6a28ec9771bb2373428e8c4c92ef31544bb4c019c562ffc2928c009c5714a4acb4e1f996e33646558c030f825b0a708c6ad0db5381629b8c0281bf1a5c06f46f38de617626eed271241a0abc9924dcb85660ae48f14dc7a54e4444172920c9b8b05c440d4d7f806646f26bbcc0717f60df45fe4d37a30e4b7c25792d89287250c8f643c187ae) (ReplayFast.packedGroup 6 0x21862168019158d1bd61868f568cdf19bc651869b0dea21845578697067209a456293e29f47453c17492d290c31a5c4304f5f85660ac484f4f49857a0ac494a48618dea1a6c3378ca326423d24430890f05620d3c1a68a3d171e38f489182e925713d26651932123920ce464d8a3f92960dbc266836c947b527c51f818f05d2461237ac69b0cde328c012801501364d040228577027a1bd47a483131296472414d8a3d0df93d26012830d079e3c2ca2c4a3daca628f267fd3c7057a428237ac66f268204f434d8ca319fe47243478ef7079e0c4c4a586f506113bde01280e299ff009453f490fa1423fe4174904a90c3498c94b82e921dd19be3378aaf10c21a5c87f454b8a9633fc15c8f4890c319bc557869b1ebe0c4c18286970cce009404d83fd1296594c07181fb028e08244d5818706aa1bf4b3591c88cdf009433786290d3611dc430890f0d2e554465d8b8516661efc77b462981361f4c18686290d2e1a3c87f8ac307f20f0c3d8881d1f371334540922d05d63022314c30d0d265efc31490fe8cdf00947af83130cce19bc51a847b1eeb040c184466f9ebe0c4c333869b0d3a21844a591c922c21bd418480ad158e174c42c866e958f0094563842c96272c4c59e838916653d7e0128efd879e038a37ad161047251bc37a83729a3b3dd47f582bd056243c264dc30d17370f0cb504aaf85fe0c4c1e182dd19360b6a511cb9b189521ae08b835489eb0bfc435405d8032006c27a805c893300640f089e2876306d417f8efc81b350441aa8add156a173424c80d9155e01ac0378f0b14460ec468e86b79ebe1f4435b46178e2e3e6c4ce89af0c2e25827cdc5a9285258627bdc5ab0ec115fe870857f24013d8e15b82b123d139ae7358f629eef048c51a4e6b8b4e1c2c38b86d715a506062fe8e6f1cf200a206dcbdb0c5e2f7a06cc3cf12ca083c10281fb063a0c1406d80d903012abe7548e6b27c112661e88aaf153e0c7437390910932288a7bad1191fde0ad48734f71a00e36827b1cadd0b913d7e3e883f9136a2c060a183308243078402e41178412010c580816b022e048409d4e6b8fa239aa7acc3d110430c7441083129eaf0f0c16d49458efa5b6a410c11906111b3e1a887308d931cc436b864c83371edc31780cd0a6e066c410882312322514afe867a8adb1b3c2b686c89ea721dc1c74f4b861a400a7a4c2b7213d3d163188dcc9e6b55445c246bb860656620edc1db0d753cce8bc82ad20153ca632b8d5697372e6c23044cfa8424f8c26784d10baa4242792c6eb0d513c8e0128f219202419a430c13d24221a5c990933f2a16218278fc3e307d20c4a78ecf1f03b60adc15c8f1d213d3c7e81582bd0562492c8f38f1d8b4e1d8278dc62f0cf93c462d497889def020c77b902b05d6428235dc6bb20553286650862f1949172673785a50c9217e42e48a5481ef03dc9e24f0d8d360c7218acfe51e190c4e18980250629319e2c48c669e13591c66c4e979d2e10b2783c2af04f51e3e3c78c568d5f24943574edb8f861edc6fc4e97a912173a177c0cd05dd143610381fd048107660ec850c99fb1db44d749dda11218bc54b4147840a07ec12041438286051a4ecc9dd13b212bc67e47ab9db62e123cec7ab0f3a1cb26e0cdc11d2d3ba685c91b108b6469a3b4c5ad13a21da43244edf940e272230aca6308a50a3630a86190e4a0a3276dcf4117153b5e3e4872c9d931d642a34a638c2a298a75fc1e92c213af630a861913293ac63b6872a9d5326d45494ce99a3e34845cc88b919d13a969ee91108047008c8744ea18c3628126e0c5ed1b8236f274bcdc119713a4e0f894a29d171e34adb4e838cae3ea273cc6b1155d39ce23596c51e112ef61c28379177938564db8aea952f2a5c57a47a997325d8c639444f8f52113a31cc6f52b010f66a1d86391e990ea61d48b8d1c2a32e21d4c3d9075139be2c085790bf11ea63d48cf306fe2e5a735cadf06a9399e01b80392171176696a85d903d9392e63185eb18052b5e96a8ad69c8734b47a08d0c8e571e7c3ca872a9c6722e467d4e279a462e646848f2f1a3d2ed665a8f41199d17ce2f98bb51ad60dfc443483b90765d9a710c6572b55319e2bd864892ff25fc63385ed1809386e6038cd919c222046574e15871233726e0c5eb0bce32ea570c5772fbd2576256895c85170e84145435f84560d7a0aec25702b927be2968ae093db0094a5046698cd227b24f5c3e913dd19160bd89ea8c8713c42bc8453004215ec25242658c8a190c0128015012508961428224801b100400640a584ca02925bbc4ad16ed36ee09484769aaf14b46ab445585d611520b1c25702c526de30689b6881342b420443c1a8f60f026d8cd1f1e823422632c53118c936064df8ae118ad35ce1c58b6089d313a4bb04d11a6d64dc425791aa9a1f201c4244a2b804a0054515497392e635ac1c08dae976712641aa496992d2331241dc83b176534066dd8d9f0a6236aa615d60f0f723702487c90f185533f6255936899371604620c01928b1243e4878385071636e2615ccb719b20e245c54a9da6be4f2a4bdc97b17b1051e0a3824092d32a7466545f399362e222f8c5f10f9e17cc4b44bb397920de45d94bb5870a0de45da4bd38f9e1cb25cacc41070230aa588cca719260df46574af59ae62f4a54bca9717211b7e123963f2baa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31f4638843d18ed016e02d809b045a172202dc05b0d3633c404d81bf02b6176c35881db0476268ca2a808b27c2263c364830902ca43fc63e8c7f17ee31cc7948c6a93471ac418e831704ba19c40e08be7061108ee02d869b19e2026c0df815b0d62076c11d9455011652b49f0817d131e1b2487f83091419263e091823b80b61a6c678809b0d620c7418b825d266607040bc93e10d920c2202dc09b292208b402d825b04761cbc34d8cf10d92022c0df86b104de3bec23a80b915c508ee34d809b02fa516ca56831c845b08b411d81c08dc731f46368c79165e1b8c63a498b8f3e1b9c515486b84de010c056969302ea268a41fc3fb15861ec2358c22b2a3919be5e58b3c85b305940df41db83b6026c0df86cf0d61076e04d82d91e3e5244337809b037e056c0ed42d98d623c7c04d81bf2922097499987d105b21cc4a4d83531362407216cc09b04ba06fc99981c102f20b62397c5cb1571172634986850b911b2656e85a727591ac604d81bf069a33c42a540d981b23fba337c5cd13163c32280ccf706f23432219d1f921ae0ba492242d982b64f840ed428985b20c2206cd1190576434204dc09b01b20cdc14487310d7e1b5c2808c7d16fe31fc63b8c830f86093c293922f11e622743378c711c323b8c12791c9082e12cc0c784328cdf1cc436b8c830d7e0f3c5fb88732855140614480d90e620d3c2a5428981b2026c14484e92e9a152c651932085130cdc06c809b0a0231f45bf8c7f190215443e185e71f3e4cf484f88ef1ea224041e183d1061631bc6418c6b0512195ca5c8c788c2f19c47b581032f35140619b80d90136152c7088ca32642185c2f5909f12020c2c280461797460e2c6a1433781b2026c19b87cf1d0e526c4da8f23089e009406c83370d521ba43e78e87293626d439886d70ce6026c18683cf054638441e185d3939631f44e78b2f17ee320cae28c6e866f009404d833709d23c8219bc02501b2026c18683370a9638446518501a006472219bc90118fa2dfc597923f190231ac7da80eb2a2906063e48ea91041036606c86930b4a026c4ab818081b3176c04d89570d3617f473780d9194616a42fc8e790b9a076c63e8b7f18fe320c12787c30ace23d448c867d022f18b463940d98d36146c73785fd0136255c02d81191df625ac2808337280216ac00880130bf21ac473c85cd0b96045c23a882108a60b8448683c90e2e15342e99663295e021c06c9066866f0cdc04390768a03026c63f8c7326de18b464183d1094d0cde2fe8b7f17462e640ed93210b9a140478e844f066e2ad454f45d3974205a49b545018fa20c2ca5386ed29760cf43974337960a18b45d383851a310a4e76f8240822f1f441a7872e81b31bac8b0872f0fa2113a04dc3370cde026c364809b066e19bc08b409b81b2328c19b866f01361cc42a586d70a02312487f8aaf067a0d443668a7917062e345c8862f252e0d64987409b81b216a465183370cde026c14990ff0ba62b7473785f929f6172c23c84111d2611d22e9c26f0c2d0ea64d780928527541c06c41db83b65c7206cc66f01b20a4c3648336852719bc19b80d9022f026c73540d9866e0a4c55780d90e6214041a790fe81b30a4c557866f0b9a0364bb690fe81b30a4c2e683370cde026c06c86d90bf10366136811701b10a4e19b866f05261cc4280834f0e621b5c9908e11067a448c9b786cd05d6263c6504293866e19bc04d9321052609ac2d5834f06722ad43668e6f0bf239e44d787d126de277494082b120ed0a4e1498adb26dd0a4e33783370136504473783a905264284173904b10b23a1441f8303133a0ebc43542938cde4c84a0883a91cde076c019936f05ce5bbc95c882f25023a1441f93f100ae0bcc1d7829306b24bba1d4d41124410cde19b957b066e32a4337809b075247249f186fd054a1bdc52a864c87530ea419b8ca90cde4c848e49463121e252c1b9846b1fea2f721b9d161084e37542e98372921f0f4432644cf819a032c59043a9824619bc19b831d0c9a0f4cb814337995219bc1d48ca3099e33fc51f8aaf121e0cdc1a68a3d171a2e3c2f3936c947f0ea4651936f19520ea465184cf19fe3bf4990866f0672448c8e482e91c360c2c51f4e1b869e0c4c4b283d107865a8470d8a3994724b4a77ecca9099e33fc1d4866f063a328c9b7866f07a20c5267fce11155e243c19b82bd1f4633fa708ce112e21133e09183a9194632a433784cf0cde0c5c18e83a914fe19bc1e797e101520c2433884809c233d7c7a4903a875332a4337850121fe31245578e1107520c4c17989a70c622f72708ce110a0243fc654809b0616097c1fd83c315862074a698f9b0f61384628090ff155e0b146248ca90a9619bc04d8317063a0bcc18183fb079e0f441e189a71dfa386c55f85b31c212afe72e82eb157d3bf687f8aaf062e0bcc4d38adba2460bac9104501824619bc77e831c899f0c741e783f907860fec18b8307060a2abc04d91c927c61bf4a1d84cf15b6061c37b85011355269e9e390a1252e493420d89a71d6d32a633785fc928319c47ba450193821ec428081e08cdf19bc34d87311dc62502563cb8719963314660950119512506337869b0e622b1c1a786a90dd21b9c79687310d2e448c2a590ff298e0d44829936f05d625045c34ac78d3619bc796950b0cde1aa437586e92392) (ReplayFast.packedGroup 6 0x19bc0638d76867f166483d82b1250903fe77b869b004a03fc19f8b3f072e24a655f87ab9696032460e4397951e11ec2358aa6867f03fc70d8ef70d36007c012830d067e18a480e8d1d069a0d3c1cb89290f562d2a494c085019241fc83d870118411eae5a08b4f03ce2d0a314cb2f17ee320c63e8ca118d503fe4948e1b1dee1a6c00f80250626199c54883d701fe0ebca6a87ab0c512a466bc8adf29a924a670d8ef70d3600941868ac7099e2a442a689289523332c59a8bff198a32245488ae4967f34946098d1f2992342254bcb67018e313219fc2fd18e653541cb833f203924a654b8ce1167e32444948cda958f407464d8ac692b7094c4ad4629804a35dc337862918b6031c67e4e6b8672535272ec9bf1e86378a70dcef7004a386c71cc69b1131386e2a6871b1c2331cc6bdc4cf222135ce78f8a4899ff0c4c347830899fb35dc33797550816256c463c21d118d33d6189868f01fd333612e96c0885711cc2154ca999fa107a650c0eb2c4d31d63dc882486fb344c69f837d19f1275e05889d681ff03fc18446378c6e20ca624c2e921e92f2e8b084da93832704ac64bbd949a2a3c22e8f8a96270f5411646c58d8a2c4a5c7c4c313992e363ef8addae560ac48bd4ac7a08234741748ada94f7293495a82e72389290e237824090f71db42be4101804a0054330866314f5007e34d8add0f9e040436686ed003d040678f8100866f14342a6418594862d6a080c69b15ba040419b818510f51eae55a8d1c8ac70ac42b141858d362b74012801501e61afc36b834f203a38e40c2822d0be6149c12996090e6e15f402d43378d2e2b7434d83370f5525a66448ccd12d11eae3e78b8c866f1a6c01283c307a20f3c33986bf069e40742e9854d01c62b1c267895308f611ac5474101866e2b7434d887b0d362b74012801501e61afc36b834f203a016c2be87370f5600940808b0f176a3b9465b8c9f15871eec76243378d2e0cdc1e183d115ba0f3c186869b0f9e2b0c5434b8d950e0cda5c1c0250ce6407462585d29587009400a80f30ce60d3c2be901d158627742e94b299b4a35ec1bd8bde92f725ec6cf4b219a323d046a04b1f9b4a3d046f1487b8f9e21ea54cc7bb2fe5262e374898a899f133c5ff80c71669061654c8b3280eb061403a4b1781062e12582d16109b91b2630486c895f702a4573410196663d0459c4075820201d257acb451e822d2a03ed32500fa417a572c0eb12b52b76272833695b7413415e82b124c902ce059824095a7336c7a08cbc957f554451f4ab581960334595955116492a5e31a8a799c0a455a51fcc1101922d1251ec9d91c5528e60228f9329a22bfa506c6350e7626824eed6d5264d26c605780e0934f00643f6498fa64a417c15d920c90d733046628cb129de2ffa38dd3272646117488846c98b4250d4140449f8d6a127a362c6c5070a35ca362cb17070e2c7a32ac00f0859172600d85451582101225ed509037d10f600d8498871f1b14bb24373a85e32042f58d42822f31fc08b8c8285fb348c639838119e90b661c782fd04fd08b657a8bbd152d076e7b597f48383070406680cb1651070662380c716c9026e1128948811701cc1b9405b813606fc02d86cf013608b40ed94ad0382022c3b7877702fa096c02d81bf29223a0421e408b85b2070402d809b045a076c012808b295a319cb6f87d502f605f437c8ad3085a16bc8e441db85b2076c18e443d87ca472216cc1db121e07020edc6970383026c16c809b00b6263c21e81db0136070418e94ad02f612f463e8c8118fe31c4636837d1e4d12f60e0809b087a0c740df834d097a048c87f44bd83820c4c1798027013610f418e94ad02f606fc1a6805b03b617242c286c8838310f40ed809b037e05340e08c7d190231fc5fb8249097a2cbc18588bd18d512f6bdb88f1103e12f41e88c82897b092429783fda9d650aa0e0c3d1038210f40ed83fd19b2301c66e8ce1090b51a466443fd813606fc1a6805b06a20ff472e8e3d05ce28e21fdc6712f2e3daa0e0c09b04ba07040b6945b2666076c0df814d29220fec63e8c8117ee31b463c87bf04921b84242830b11ba2b0c78185672a3e31ea242c6e10f7e2fdc0a68b2f17563c0c4798c7b11a612f42428655078e1d1c57d465597ee0924162814d190614bcb02942a87f7026c13785c928b64ccc21e805b045a076c0df865506160fec1e394d305ba1c6c41f43fb813606fc0ed822d00b610f4a2d825d04de172432a830b15860feca4883e5062a302232ac3d1069a0d4432a8cd9180e337459e959319c119566248abf1c79172635881bf10d602b412d8654887b026c0df816500b6026c0df86cf0b92026c0df834d087a00940ed809b037e053487f8c7d19022cbc5fb8c73175603242968ae48b93016c04d81bf0d9e026c2e489a706260bfc0ed81bf06765354314809b0b92269c18982ff037e0bcc19d94d5069a10f402d81db0d91269e332822d0d620974186883f038223744d1c4cd08e917262e4805b0e621b8c04d498f8e621b8e1a881be8b93026c0df834d0b921b8c21e81db21fe129a371c09b037e0d342e4831305fe0bcc21e805b0136076c0df833b29aa18a4364cc492eaa269c1a89551157e32ea314cc7d190231c49598c6c8b93026c0df834d0136076c012945b26661b8c314843d813606fc1048ef68477)) (q (ReplayFast.packedGroup 6 0x350225fd72b097e5e82581c69717c12b9e255931e881315442aa85571bd50a7e14f8408955303fc85282b9205926f6ac189bc8cb7196c5544ae58b3a3c1a4ffc2eb13fd19b63e19526884719b421142898d3642ca07dc0fb05112b76287895294c309bc5304aa383f62a8a3ecc46b0fb1270e3ba89c2937b2bc44de4aa98dda2aa256dcd852ea92b1e1bd8e3a957f2c540dc44899a76122460e4ab78fbe5e84159917a930f430c8ac84ad228925ce35d87b0916f304460e8c1f116e2c8a435c8af12e6261c43545178a2e2e5a553c0c918e5153e6d78f411bed10a6bd0972305765caa059c4290166153a54ace071e8236f2548c25327e52a262368b8e8f1f1e3c83c4a7fa26245542188ffa87030e1c1c08b5294870204ad340bb83a202ea51cc93d111913ae03384ea8ba34f8c7b585d0943f2764149c4c509860a4a052c0a101490fde1fb87d4943700cc0444977887a516228ecce119b214bc603451992ee146428e45d1a0060a842e8806b08e904d60308134919b03f446646f38ba611d2211c4230de5080e4208a4283f3080c0fc824093f3168cb5d82809383170c8a0449f8982127a457c8af2445261e15d878e92e741e491182bb26e5247e35a94b0915f487c914486ba6ce12a49bd478fa0ea12a483f45638ac6583228ec9770f1e1472432c6fd23911e767a08c368a33147428c853318bd1b4e2928a1a8d6f32cc127886489c313841d2467daf1a37a20f2cd8103c918a680182a3156e17442ea823104663b7c26b45d382925dd2231c8af08c51726064810e8ac7247c33e45078c222102266c3a12a5110a630889f8852f25049f18f6a83833fa415e90dc83530a6c0bd815d2965048683e845d1fe103fe15b82bd24a1025e0fb8d70803f1a5c04b834d0d3603fc3e782970e5a0484012801501e6007c02d84d9038235c44fa81a908520f5c3cb84cd094e00941eb87971e7e09a4a51847508f513363e7872d0dd21e7454a842d08d61722214c0970672007c4fa8d7101fe1a6c3e782970e5a1b9c51b879d004a0054079805b09b21bec0c581e304ae29c41f28429151e293453483bd006a167c5bb84cd0002203c493967d25d91336b95922729cd10a602280e115ce11ea0d4c0ff0d360a5c51b80970242009400f805b09b207041e583c9147206a425384cf151d0ef683f935508624dea16bcc57018e2daa14bc34f012d06a6214846b154e21aa04bc1210d3603fc012801501e61f3c00f805b09b2070433c86fb1ce23a9c78f8cf506260bcc18083bd0e5a292c37482890c3a0b5c253809706aa06a40cf816513822b8c1eb80510eae133c63084ef1e2e294c13f882f106a4fc448886c70ae21a8c14b90e4812f237c009801b028610b404b8b30877b136436b857d0c360ef42668a490a0302d450244cd83160edcb0c885907ae528c01081e31582318478b8a891dd10ef630d83bd130e237a090c69b01fe00943e7801f00b613640e0867307c609741e783d10786174c0908c9b069e0d3451b8d7107ca3bdc1344121803e03fc0e0869b00b6009400a83cf0ce60f441e185d304ba0c341f180f3024228dc266819f1606207409944cd87860f8c4fa86b706a9048600f80ff0d36016c0128015079e19cc0e083d10786174c12e830d07c603cc3e784d90e1a1b4c1a8883f1ae227d474d8a7b14e2049c2028120867f0acc15e903c83831a5c00f80ff0d36016c26c8f1f203a009426687cf0cf21bec0c59041067e141c39686e70dd218a41898cf5060229fc68e81c104ae59040b283c914e205dc7e28b8d066229a42b1803520fe2ddca46905683831a6c80e834d004a005400f869b01fe03cc3e7862919ea4074283872d14fe347437484cd00b6136478f867903822b74560801b085a158cbb441c1804a0704280462981fe1a6c3e785070e5a1b9c01284cd003e016c26c8f1f203a19cc12e83cf07a20f0c64d834d15b627d41338a71171a3bdc5638c171a5a2d246998d03143e5712283c69b069e4072266c697003e03fc02d84d90c521a6c3e78f1f069a0d3c6b88a37099a095c1f2807c899b133428380251c7235ec25346298a0e1a6c80e84cd264e483488882eb094d133634d80ff0f9e007c12e84cd069a0d3c4b981b8899b0f3c00f85070d3603fc02d901d0d1e0c343e78025099a067c12e830d07c60f441e1881d1705133602d825d07c606e4266872d107e21ec625862918e5141e77b8209003e3bdc12b80ff0d36016c26c8f1f0f9e35c44fa850719fe01f442c83e48a0f007c77b94b302f205dc6b880ff0d36016c26c8f1f0f9e0f4c107868f00fa2b040938507152125ce39684cd899a01f207fc01f01fe05944b94a918fa60f1474b4973803e03fc44cc2572d810e5e6628ec1198106165488d7681ff1a5c02d8bcb004a11ec34d8ae501fe061477b8397151e24a46bc439788d6254c6bc40ff803e03fca6a916109b60cec0df40ff81fe143c02d84db0efe1dc434d8185004a2b943e583cb072e407478f8973069a2b7434784c30f61061634d802515ca3bdc888807d030a1c6c44c8abe830b143c23d846b27b20612572c3d101fd24a655a8928872f0e5c70f97530ac223c440f8b1123aa35da0c2c1851a12386468f4185952e38640c24adf97fa03245994abf804a384207fc69701fd2a465ca838706f230c2090ce970032006c0904397871e) (q (ReplayFast.packedGroup 6 0x27143a387490932135415340b3804a037c326808901be3a041a680e51e3e0464524809d004a02cc26c87c908321bf448f842907a23404253886b0a0d02ce04480df1d020d340728f1f023229240cf809d04b6009426d847901ea0f441898f6b016613fc7a6807d1a020e3a07ac4db054a131c52a40df81ca3c7c08c8089149203d4a848e8d069a04140ab84d90dfa037c5268a8f1af611747c24157804a04140ab8c5f1b01055e26d93e32006131c1858a9a81eb039478f81190112292404e8489069a542413680f50f9228dc0c040f5aa1216e426d80f52876055c7a692d525c21bca0abc26d0fae0a942eb88d90c3e0cbc04940f5aa12009408293e30ba204cc06f8a8f1b1e0dcc3ca40e59e3e04640448a49038a067c0a6809d004a055c19f846702b639bc0728e25091225047468313097e5d7cb2489bf02ce14d407a8c131a421f0c412453598963d8c23044bf804a3a344a08e6f02ce0f0c4b480f592a611ac07a8e608913009423c4467867e02740ab8089004a11e44a0834d0c9a40740998c8318e631f45fb8c7f18d6092440441e799d633dc0f38d30876740740998c8318ee31f45fb853518e90cfea8480888563458433c84da830310642dc87831b1e187c5254157804a0f4496a88208113027412d81b902f25e64012808902ae39bc9f086851eb238920abc09d04b606e404496c102f2009420c8a370302193207fc33f214a0ac494c4089813a096cb6086fb037205f40bc81772f323c7c08c818b004a041407f851b27c252bc0ab8ca32ede16ac14189c506122084016873707d60f441e18089076634b46978c171a56340c67b8d3319d6154476d961707ba1b9423343b38a9a07942a740898fbe45ecb95805705621fc40444157813a096c0dc817d02ee009407f851b295e3c7cb60979906aa257c19883b307860eec4e285470b8e2764099850681ff096cb6081b902fa05e40bb8d712f32009420c8a370302055c58a93e30b062aeca578aff07ae0eec2a38c5f094e141c2448dc501fe425480a4157804a096c0dc81792d82106451b81810df605f40bb8d712f323c7c0c5810510420fac3e883c315820f9446f8355194609a41de8a4d151e29a40ab859f08ba00d45bb854d26c9055e03e8a8f14d24ad401a96d102ae1fec25f8f5283033c7c1e881808c9f140c30a45d38cfe21ea2a7d12525760ba49ba45079a5a554468644298a0e58ca1ddc54d2cc50c463ca8a8e839b1f8412d818b004a10342bd8a7118be24ea0a1c0b502860eec53341afa946077c026409d834a0e7418989eb07260e8478f809d035e0c0c1da8afd07ae528c2c0858914de1be42638586835f096c1ce8025013a069418989eb07263c7c66183cb25aa1dc43bc882115264f8c00d849909f2161a04ec349068a06941ce831313d60a241c983a1035e0ddc012809d09ea296c05a83b515fa58641eb94a30c021e0c3ab87b30852073472184a706e619ac8f5845d2ad65d020e6c02508520734188866b23d61b7c175974086230c447a0852917f910a6012810524aa2e3454a8310839b153c7e785e711960fbc65a8dab1ad630e437088d0813b0d241a281a5073a0c4c4f5828902320e4c1d08f1f035e0ddc012809d039a0c1c2148e430c9e0fdc2e9464f835e1ddc2e9c25b09b6261450f4429a7c6261468041cd8c420d241a28377004a193c1848941145a4b545528c67159e075c4ec81cd0cfa495204ec1af068a0d240d2839d062627ac179825b051204641c983a11e3e0ddc012897f1c86129c4fe93e3060e02741eb83f7159e0ee44e48a930852003c484409d87961e5c012810506e65c6c69b809d0ba62e3425790c522e624e48ec49fd868a0c2492a92d5159e12224bfc02508c22b2421889fd27c60c2436f92d5161e0c446e0920912fd2a2e1838a8a9b0b36cc61e467d9f9e19f46d44587804a0c4c7b58478824f05e4093842d0b0e16323f0ca8f238a4ad449c8a4c84f709ec3f08a1a9b030dcc6bdca8f0f2a037a4b4c96918e5055e5348a8f256a09a4b6887fb101a5e140ab4d77a4be0ba49434d3ba7de4fe417492bc9a530aac94240dfa38a4ad454780df149934068e292b505ca2a3a67ed3f9224e33d622d935c99671bf418489412b9d32867b88d089937449c3cad37908ba4dca3b4c79f0f2a1da253eca7d24e9317e5648461086227f2532c3af14ca4e3262dd34320d210c49974c3187ea0c4a04ec09d24b12f862ce859b0b32496a5c6cb8d22a91416b3194a305c21d3c2824bcb8eba574a5c6d251279a27fc9d44a959e82370249dcb8d1eba24ea188ccd9196e335c18885e71195192e2d7864b29422b84a028611001e588a4c2c02515c22614a0246df8bda17ac54a45e38bc61b7caf097788bc71b7cba98f411b82178c65d46df99b2300c65b8cd70bce1b7a5cbcf411e112e36a178c8095935be45c68ac8972b16bc16742ef8c6a0bba04ed15d013a4f425c6cd292df10b2668b8c211a460b2469f493ba72a4e148dd893b246129f692882ab2531105620a8a7c8bc7159cb2d88f3193a24bc2f14b5d882a2d741258b5e97070b9c8834b5d882a29f45e64b498f72159a28acb5d16be14545b148cf9e82233a4cdd07d20e6116c7f8467d9e8219f2369cd0113361b4c6cd4b4182d22e82369c6d31a0129f61298a7c967f150c7468e9509824f0a588ce770a62) (ReplayFast.packedGroup 6 0x115c8ad425b987636120c4c0710311079e3188dbe839f4f1c214914e839b093c46a41a5983a5544608419f964218b40cf81a48377001427241a59f520554689419f82aa233c68941818b16345a06dc005004a29b4002802501b505de37587e882c7447c9a4845b26a503ee2628a7081bf592470c8ca0812f170c14c4089800a00945d18d3d1a863cbc68a40059e3e0012039c3e103790016094807300b60094b28800480e7009400285fd0a3601cc12d87290e3a1c44391809702322924120817702f227c49f083c9079e0cc418983552ede0224184402787a60c4a002c129024601cc0b280272fde01cc1e7802502c635c423c825b03725e6401384d906260014651840d0aee2ae4848858714c22502002c07302c600946b88ab108f25df4a31825b2f32009c0f1818b020a037c3bf834f0afa150c73884f70ba240746308f1713363ba40028d7e81bf096c01384d902c627d40dc80731ae22ac401284792efa060418982cb05e6518c0bc81e3020a28dc07d83c907aa150c74a87d92946112c2b4802d149a2a3c95a82690c12027c06f82d081f728dc165825b037205e40398d711562013c2dc8a5101f61f242a1844b1d2903ee51b8ea901f6292a0c0c0ef14e211d42c18fc482c70e84013c07304b6009c0dd81bf07ea05ec0b194952b0e59a401283c9068a0d24a31831305e6060420689090aee15e40088ab921220b844a08477039906060128073004e096c0dd81bf07aa0fdc1a483f502ee59a423c977d158228540c0936c804f096cb608025073a01cc1ea834527aa0d2412d83c90c8a06941bb864d09663d1c10881d1039e0c4c013840d1be6165c2bc857b05c24f6c252819f052e079c4b78c5f06e5009e12d807304220c4c17980271e8e009432687d5009e1c1c23c882909b60a944ec8425062238aa259c07304b600940fe899908f1128617980270a2603ec4b0449986da18e4ac7446795de0c221ddc5a12ad23aca039cf1f02520eec039805a885310a492543bb87ea119c12d807313d20c4c0be8239081a15ec53882310aee2ae47c7857912120044012847912823dac170804d07960eea245cb1111f1119e0948467004a5942233c3f508cd12262e7842c88cf0d141a3837700e6096cb3481bb02f65fbc01285e310ca36ea214c9ff274508de3c782b7115d055eaf08cdd0f86336205bc46d016e055c11b43b38e4e1c5423a8995016e193a19fc4fb0a890cbe05097ca854b370436f8b9683cf4ee48a3845d2779067e01285fd020a11fc8a392cf27724efc5e593bc830337ecb5f40ff98962b2415982b90bed01ce094807281eb1f6ca1d40b598ee079c6964073824601ca04ec7730ed608da03ad019057645d2039c07500e60464012809d033e03fc3888723016a0f8c07a40b59e3e0c4c7378a49060602d450287b081ff00942fe409d80ea01cc1378119013a096c01281b91ae22bc4b60817d0e5e1c74388872301125ab423c804f0b2a02e423a8f6b03e2534a059c6312d2d0226bb794010f620044b0c407580e6046478f80750112296c5244089813a096c0dc817700e65e6403a802501660b3c32689750b5a257a03ac089069e02241a6809d023201cc03a84d901120a9412d979909ea328c78f8025065e15341eb833f0fb2060407f8d1c867f557c4a984a114790cbe04e807300ea136404482a504b635c451b8f1f0f920f9452b8586854b0c2c5cd40ff877a29a4526807d01fe1d7425781e918b106062538b0f149a18bc0b3ccd72aa232e2044c0751e3e01cc08c808902ce292405a86bb1d4215f20b3cf1f00ea136408c825b011218ec35f807304de02740129799037235c427a901d02ce3b8c0278595017210142a2895318e62ffc6638cc50ece174c665416780e613d438684d91e3e37540b3830b107e0f0ca6941679e3e09bc18983030afa144c30d8960811301d426c86fb1e3e01cc08c809d04b600940828089033e29240d780f50b0a407433c81432a1239c405a826f03160ed457e8c6107ae2b8c2c48f1709de52c43ab805114a609fc41b88350fe6244450d848b0d8d03d612d830b14b1022603a809d146e106426c8f1f00e6046412d80251ae211e4044830b0fa223741f28474811328dc78f8a170f921cb41f285870dd2298203acf1f00e6046404e808905fe5bb40cf8a49016a09bc012847909b601d4584408980e63c7c08c809d04b60222059c5b1059d0226b60819f14b101ce012808900e61c742fe40738112009403989451e3e1c643868ad480e7022478f8119013a02cc1a99505149204cc03980f4824f26fc5888d1e81eb009435f814d01ea0d4c04e807d238a0ae415b907a80e70d4ca828133038a053435f8025024e01cc235854d01ea254c07289bf1a3d01ce03983b2824f1b5c1a98133029a1afc01284db01ea40749f18343287503d663b8c7d17ee31fc12485290f8612ca059c089069e02ca06fcf0f109d02ce044809d04b606e4b608f1f1dc6037c0be804f18be255c2ca858d0912112c28c85450ba602cc072caa91b89037e0be8127069e013a059cc8318ee31f45fb8c7909da31ea044cf1f02320224524802501ca02cc2fe876101be03d20abc50308a503d62e687111e3e027412d80f502ae0c2c1e1897682af522c71889c481eb077c1eb833b0616563ca5340df804a17f42e68f1f0232096c09d83d12916)))) (q (q (ReplayFast.packedGroup 6 0x1bc0f58cf081a715a4905858b26320bac01982ff0a9e4a94427884d013e1ff441780d3010a3aca2c6c58d07ea59ca2c6c5692416162c98c8033020a15a490582eb0b1a034c3fa884d1862153e17982ff0a9d1636050809f260e2794952458b8b9a1a4cb8f4587807e50da2b4cca325ed153e72392a48a8f3cfc3c080250c9914de0948b028857081421581468a6b00ec7c98e0b015226cc7c143a98b4e1c74bf887730ed61ab41d44511ae565c8c156917a89f7020c59a44ed881a24242bb865489c316a43b040fb81f6090226aca370f05134e01b8ef5059112fe11c89a2854b0a94233c69709050f9693a977b14f907861e181e0854b04a402d86970c9a119c1898f1f0256046409485af0b5a16942bc82a50e565c343e486eb23920f9457e8cb2854b1a5c1bb84670b5e1694152936c8977344c6cf80cd187912ce1a3821088cf04a40aec3f500b5023601e815d011910be12993e483a708cc0e98466885314dc2968d4082bb06740ae4417807e5e2a1c4c403131106960028482831b1a445754127804a025203ccc1d034a049c5b880051646094c03c8c23169223d43288389085e307a03cc389183e049c5b880051646094c03c89a517ee10a40c68c11061a302c0758417184211fe5d588f50ca255c20c6c42917ee22a47a088ef070e236c0c68c2088532fdc60683d118220de47a0438988520e24610812716e20014591825323a223ec4478bf710160f44608442998460e24610812716e200145918bf70bd25ebc3618c168713049c5b880051646094c8e888fb111e23d432888ef10f219cc1c48c0d08523044b4f88b688530f44611842918250e263e1812716e20014591825300f205ec1cd94f1063e0e2412e87d1136a1cdc5558c0f07560cec10e96068713049c5b8800516465ad4608418d824e2dc4a788079153e1d243a38c17181e306cb2185111776134c60c4127824e307c60e838918461ee41278f9f11f6223c23f8bf711720b340c68c0a88ff049c24143a38f720e8c4b34127983a0e2461187b91f3e23d432880251646020c1278bf70dba3044186812688f723d410f954687e32a7c07389d4871330741c48c110dba2fda1c4cbf707122c8c60e8079134a02041f88c210906105c606816f1c460dfc40991ef10d21e141ae8287061a302a20bc7cd136a039c55043f187160e245918081183a1efcb1783a3843e58821c4c3d1183a009460f87c31f3e23ec447824f18222fdc166c38507e105c60b89750831b0c2c6084127a7ca302a080c24b01061f041c497bb132d01e603c868f183d01e60808c210ca6573448e88f700f22c8cbdb8c1c80f3040461085e70ca600145b88127182209341c48078824f040461086532b9a245c49785e70f7a00145b891b9181a21145fb808707161d6c166828507223062080cc1d134a0404287818d183e049c33186610f5e1e843d387590c165eca0c6c47f16e2001459182530f32194c3d389a507460634b6585db0e661cb426c867f1832370c60a43a388fe2dc40028b2304a6194c1bb83a318221b045fb418d8202049e0938c16820311fc5b880051646194c0808c1f08f63992080c47f16e2063461184170f8e30441d1868d0201105e23f8b71000a2c8c3328c1501da199c60582530ca61e9c95f8e2f1832105ca0a418d88fe2dc40028b230cca305407686671816094c32987b92c5a4afc20b818d183111fe60e8c1709762c8c259847f183d12ee5fb8025183e1f0c3298f9f0bd63922259c7c30ca65edc47788f5116a194448c86810966302c3388c15201210c443144b3849e03acad6447f983a093c0128665164630540768bf70102044c32888f51032304a23dc5eb17ed10be1868bf7181603acab844298c5a14ac2149559164510a60028b71049e009460f830b1012302a212c7bf0f72351a211c005004a33a21fbc9b714810cd6906833522210f86b0c89728773184470743b7a16a431c17390b086eb0dd46cf824d17b10dd612a8a0086cb093c45e4315a6d64f249b74311900a043a165c09500b505160a28bf0859300dc13e429788f2009423d4189899206220f3c1b72a510246009801b012107467b58475046608ac11c84bb1559073e211874a833f020c28b41579ee218d40f34117955e11da06fc315022d022616481e306ee00140128105079e0d1419983d507920e940918c3102321f540e7850f0a1a0d9c1b180df02ae19ac8f5845b01120c0ca5187b115d258642d082eb013210ba044c3092eb2194c0cf808882af0ddc06f80250faa055c2538315161e074418187b10e6e1d8c4d089472b8232da0e8c00509c243fa06fc005004a2c3406f91ea839f0b241ea83cf023230c41a283c9000a0e94091833306ee0b2c0e78ab103aa07446ce80250faa00141d28377020a0dd41b28615052e009415242cb9562075400280251c4e2c341658aaf24aa47ac6ed862f163d0b2e012847f15910b26199834506ee001416583d107960e9409182c9039f2abca5186b3000a009408284e3054a073a164c2cb02460f441a28377004a0b241528ac885930014012808905920dcc3de88cb07de235c272909e852f0a5c5c642cb800a00941fa8c31023204ac1d283d707ee0b2c18183b5076e2b32165c02507ee0fd41eb812b08f225041b18a8b0772266214cc99b05763c5a14bc29708b211749d74297a27a) (ReplayFast.packedGroup 6 0x29ba06dc0db000a0094b1c41f38b4207ca11ac23304690b3612682cc87f7040c1fd40d3823e034a035c06b163912fe3d384be882b03f4bda41ff882a2d720ddc025037507d60ff969b03e91bc612a8b73000a2a42372cb8f1581189e3ba8ca88c270f8c41f458b96fe0014597447b88f658ba1f4c4cf00f22a9c59742cf930e0b3c01984ab22950b3e25484af217d0a968b882a522ee12ac92342a5895212bc8b641bb83760a9416741bb837619341e586270c9a1bc43098aeb0b161f24be286e507d2001474f812b0ba51bc632686e506060fa43b789948dcb30c430982df0dca56e452386df0c4e0014aa181f08dcb56e41e383128dbf0f5432646c797ba2a8441d41e1879e0782360c4dd0ff1067e0cf8af4806312b401846bb9a52489235bce5d03c91a3634687c50f76379a346cda10f6e3692187c30f299d1a0665183548a470d540f896a8806700cc8d943bb88d60a5a019d6ad006657d480d41f388b6028475981f30c0e116c17584d30a460eea102c59d1156501c41c890b083a17aca284033806655ec8ee4033806643248ed8ca322ee0bac2cc802f1cfe20bc41b8833280e1ff4a2384310d0246fa019d1db2dce45dc0238033024626c451a95fb2396462c8ee82e71cfe20bc42697d8806746cc35b82052316328c8bb86c1203600cc21897e3237d0816360901b0d36476c34690c92dce45dc0198431237e0814801468d8d2e477434d91db0c121a3417486c70d2e4774360901b0ce63f34218845b0d7646fa363cca322ed1a3635b86c120360aec34691768d8357d48d946bb99ca472a102c6b7004a038c2ae83051d6a051c10281fb20360bfc1398667086246fc2eb93e31f1e26ac1aa46b78d36476a11ec5cd04da08f2359c067286d1a4e4e2872500b51a3665191b28cff00ec4d8467d82465f22019c033219256948d94033a30219f44088033056a10744199447106e1ff441794070b3a19fc8ee91b30d03339406191ca8cff55ec8d9467d8cfa432417582e523ba462c34b8613145a46ca33ec67d0cc2477233ec12305ce462c51a91b28cc31a5c326812313065c0a32ad12d1fee10c48a3464f8cca1772322d3b31d1e11d43cf97ea8c774514260914c8c73116c8e141cf839e156a1b7d2e10dfa0dba0c1c18306d9182e3e78ad08bef4ca499184a9263d17a667f831c8bcb1694b6f85e50be904964e484a5024a02422f2c7230e222bb22f1cdcb1bb908d6118823514b111a600280250bc62e1217cc03705ca5b42176c7b70c5e1cec163846905720acc176885705f1178e65c86b7196d174e52e89d68b9f1a842f245c78f820e1c7ed4595810e09343e285eb15e60b322b4c0eb08fd1116a4d8e871d510886a1e88370ffa20bca0380370c0e0284222956b01aa139c1104537845608e40de42d19946007a09fd2b7027e328c8fb413f827e14dc964413fa56e04fc930856920920b446f992c48ad3019c020943685a310c416892c08a6f4adc09f9261004a138209fc129050a04148248537255604fc96692b70ad220dc3f98ef32a0a460a2b4c2ad0b66542c87e8eb30b2914de01285370ad24b2229bd049256e4b1c29b8595aaf64b2a2c6c71f0bf915a685992c68a9f17f4a6c801e827f001408292ab04fe20dc3f9882f27e2498477991830a9e4b2472d835706b24adc951804b027e5a449fa83c92c79153e955810504fe20dc3f992611de6460c9fd92b684ff168c01982b704fd00c601882bb17a114de21892c10a6e0d1c8c14537ab4a43f41a492cd10564b14276c4c109d90fde26094ae85a3163c963427982525e2a04cc569241602649378279055e4c5c156905d05562784973427984f24bda151c69b1c8109e613c95a5221d09e613c95f520b909e62b4920b05a209e44179407006e20dc3fe8833288e0fdc98c85a101864c1c67282a325fd0fdeabd92f6854710c4b56931684f315a490582a3262e1a6c1fb910f1d664c6413c92a50c2628b497b42798ad2482c1fb910f006e0b9413c43f785464c5ca8392f685470a8c97b82d18ad2482c168910f05ca0bac95293190d2e2e52168c5692416048c51a92a505ce57ec98c42a38ad2482c04c8ae524dd07ae01e81ad2bed034e01d8f14813314dc98b809901a6278482e40d383d63cdc13683070a6e4c5c2e68099047a4c64069910f17d214dc34d9316847b1a4c2d283f729c9026629b93170b9a07ac17f92a5060e0bcc79b823d221e0a8c82e805b01324c6434994e513a6271204cc56924164b9c15b80330b420b9c304827d105e213416880992ff20d52151c23d09be443a11ec1eb05fe4a94179854f20ba019c11e82a3263108f629b93172a4604a42e6869329ca0c744e9823c8a9f14dc98b81eb060e3cdc03b805b19e2271406993190d26274a069c537262e014c069453783d60bfc9528569241614dc172854f221d14de2b4920b0a6e41740f582ff254a0bcc73f882f109a24c4983843125ee339497f45378a6e019c0f582ff254a0bcc151453780ce4c6429b94370ad200f41aa42a3a86e15a4905803b1272443a0f5c1eb262e0a8ca9481eb262e09b480192ff08624174ac0966f0aee160437881b72621162e3768ed68a9f569497b42a3a0ba400c7b241eb83d6443c34d897c83d755f4037958320ba17341518f3701a6014c98c869329ca38540f540d38b9a034c151957d0b1a)) (q (ReplayFast.packedGroup 6 0x23c440f8191019a47547ff86350786365a0c8cc690c6a153485340b38bd602ca0b4c029004e07141858005004a14ac296816907a258d463488b9185105a60148027026e071418583c507a6149401283270a56149400280251bfa1f0cbbf891d122623dc42a91d11f3e085c5e39557175d00a60138137038a0c2c0028025005206440b4852b07a6324466f81cd17210646014802507a6037a0b4c029078a009c09b81c5061605a46438a0d07a632420b4c0271d0600a41e28027026e07140128cad141a0f4c66f4029804e04dc0e2830b000a0094014974f11aa3014066852d0ac223c440f91d5078632b2014c005004a2e045fc8c8d049e033429686310ac2118c4784027826e05740e281230252001401280291716335c318816903ba009c60180cd22a23ffc144911b031e066c1e88cda804f0c2c645802519ae0f146559563004e336a0b4c30b026e00a40128cd7191605a41e28cab2ac60f4c66d416985220f8c002825f0616048c08c81c502ba04dc014802519ae05a43188c8b1c96033488282c707860642148c3e3000a097c1858123023207140ae81370052009466b81690fa218c414883c51c9603341e38cdb0a9a29e2148c8dd103a325ca6984bf0f6107760e28137004a00a466b863102ba048c185915b019a300c0ee9379078a2f020eec029038a04dc0ae802519ae18c4091915b019a300c1858c8b25ba0b1c1e28caa82d3322c32b8631171633c466c85e70522456c9e38c9f019a138c0c38c03135a07746554029826e05740e2811902460c2c12f8005004a0f8c0b48beb175a17ac318977f122e244c4368855005233c45f6915b278e1d0c06684e3176e2de40c389ad1786077640e82c725b900a609b800502d20c2c5d68005004a2fac1e883cf17de0f0cab1802882d304dc0e2808702d217ac318977f122e227421b41698252048c0e2815d026e021c01283d1079e592463180cd1ffd04de0ae81c5024604a41858005004a05a4678837303ba34fc63e8ba10716021c1c8917d213e11ac09b41dd82d20c2c012810503ba162c6358c7f06ca32020eec02502d20dcc678815d038a048c094830b000a108c1bd81dd010e45f484f83bb026d108e1858005004a14ac296807907a6108c5a0416987ea05a21c8c005004a34f46768ba119f217ac043872f1086211442a8869122e1c9a1bdc02503ba093c2b088f3102e388c7198ce283bb00140128ba3172623fca96866c82d307140ee87d1061600940b483d1079e0f0c03c824308520dec2b088f311de205c43c8e230722108e67788b91a890e46a348d0719f621ccb3086bf063e3da21bdd6491a8234f4682873b0f6e1d8ca41977e82d30c2c002802517422e8c5c9866d0bd6195c48e8d5711ee01e447f83d302d10bb67718a8683bb0c2c01281dd07a2037a0eec025020a162c63e8c6b1c4231fa0aec0250c9a1f34570971f025200141fa815d0efa2a1a0e2c025121e077418581c5025200941fa83d1079e0f0c1bd82ed1bce36346ef8c4f25d2356a176c2ed184a352c6ae96451ab10bb604388b92c92378c6c582ed20d90dee002802517b22ea45ed8b750cae17ac12496ca83bb0c2c0e28025198e07741e88fe483df2abc80e41dd800a00946628c89170e388466341c5884631ca0c8c1ef005300946c983d11b2a1edc31781910616353c32b8cab0fa2097c61a80051786021c2f5867b122e247442288230e5e359c0e286c1025239bc02d802905ba1c747b48339024611820e2c7d107c60e440ee94f7129207143418d9083df06440028bc3186a090c0128d931b125574444881703de359c0b7837b0ecd07be6558385010e165440d828502da07ba0c8cc3506ee0fd46c48395000a2f0c6b3816f1956090c0128d932c1a222440b80870eb606423b3c1950eb705446c8472f86fe0a1c1604727a6761e14a1f47198b06510c153401b8036004ca1b464388a2117413d8df319ca4e3c9c2850b8c861032228c4510e3112d62d088c9117e20e4490875b050111463b9827b19ca44cc13986212bea3ff402c8ee31be62424206915d228e004400985790af6190c22894af22aa119425a8727141e246c285866a8e4f20bc41a8893122215c621085712819142e4f28ac884f7188413d845b0e4e09cc39791270ece2b246f98909081a451c00880130af215ec252961905c22bf41e583c90a151d9e13d845b0e5e449c39387670ee754248624767a29e1034afa8ee3121237cc14b85770af63ff48ae800f0026451c23294af123612d4260882f22663dac449805908421714a2c90f08eb718d4b92472fae0e09ec22b937308b656948aa472784f6115c393937319464942393c72704f6116cb8391268e4f09ec22d95a50e33328c86e427b8e3244f467a827b194648f213dc72f266a1c6489e845d2752188467a8fa50b420bac9d19509081a57d48e38297121237cc2bd908f12da063c009939b094a52bc27984c109864e0402c827b020a120c33287268e5f0d1c38c913d19ea328c8e3872f0e3244f467a923d05d637cc9cd95f5211e4e8c2068ee3052e242426e85772762119400784b50982246c9c08f6b105e016444984210b8a5164947472f800a1c6489e845d275233d47d293a3081a24246f98297090615ec009939b0cca52bc25284c309e61c9e34e87b08e4b1a3c2414719ab4a4d72379c54d0fc6) (q (ReplayFast.packedGroup 6 0x5ab47ee419185d606442ab8e7f105e501c21884431f2a33947d74191832239320e4c5c10aae1554157806104fa0d842104191abea3de20aec03b023e26c209fcf4d03a104de45d8d1281770f3c189402985ba04dc33685810b1205ec5cf401d825202ec0028377003a00a480e813f2082009c3ec829b089d04fe01281bb0b6227b40c84029804e00a401286de805302ec27a93e3003a0ddc0918005089e00a40ae401d8176048c0028025004e113c00e85850ec253b427085a502650076012837700b6009c28d80050176252c38e801d027e06ec1b28820827f00941bb8123004e39bc00280bb089e1f6409f81c92ebe0a6e3178b12839350041e4900e827f2084bb78b6e8177009c05d40fb813e028409f40bb8fe20c4c14e829b06ee016c07d8fc5085a131c585801d0fe20c4c14e829b01f610b412c8123023200942c287d7017607241bb805b1f8a090424e81f7009d127607d87f106260a7414d842d024600942c28f1107aa0ddc02d84c7000a00943268a2309d21ea4193848b01c903ee08c837700b6096400284dd01ea3d3424e81d501f51fc6002837722c21f8626e805a8fb300140129771000a00941c2837917710f160ea825702fa171c10184730c890a2e53d8f87149907e638095c9115905e601c941d050103f60028015001e00640bc81f9143901ce12b8005002a08e403180fd00e5087e002801508e601a41f141998106092c47988f5102e19440cc821f05150e6e6af839b2aa2354a1cdc2cd16a2357c67583c51a9a0f3c1e88c27073635821e2c2cd16a20f141e38c271ac2031c463895a8737031c1cd437384a20dca166c7d9059a333c0028b89049a0094668955b111a23dc45442cd804a1f6400282cd17ca1b746fa42cd800a1f643f082cd070a55445f147e184aa09345f142cd8fb258344458919111a23dc16688a91e8a5dfa166c7d918ee009469787c5000a2e74166888d11ee22a469647db8d261b023ecc0270fb200144438dab049e00946d68d9b0c62474447a89192efe32d23ecc0271a191f56317952e8b1b1a6c2c647cd876e0ba417591628f7b474c86082eb22dd1aee92081e922d916de15282cf05ca0bac2db45e38f0a58622dbd18925b612ac9684023804604a423343918bc63772011c1e70d7600fc3de85b700461c6c8bf9529072221042bc828280471aec2db87bd007e54a41c881a303660a0c2bc80230566326c67e8203052d008e94390e90046117442092828f7b04743dbc0ab28811aee0f387b72bea178e2f186ba8f6f079cafa8ddc8f631ec43db455d823a15723d8c2ab05724a6a3cac7b105560ae487840ab815202ac3ca47b7a4ae0acc8f647b1a1ba0acc86542919e3e0a42379cf1f0de5022678f808884bf3c7c12f47af9e3e28a23d2cf1f160108f678f823c839f3c7c0e741259e3e04923cbcf1f2435193e78f864e8ba73c7c2e947959e3e2b622f2cf1f0bc91e3e78f8a088a6b3c7c29a442b9e3e10aa3c2cf1f13ad0ea678f83a8888b3c7c22243e19e3e0f82244cf1f0911051678f814483a33c7c0e843b39e3e0eca0a1cf1f02851e0678f8a8a85273c7c149477f9e3e2a22314cf1f0c51127e78f849e866f3c7c19b41f99e3e07e2372cf1f0dc9080e78f82028c4f3c7c313409b9e3e026a3bccf1f158110f678f843c80bb3c7c02e46159e3e1852286cf1f0a190a3678f828c8eeb3c7c75e47699e3e1da20a3cf1f028d176678f85d88ee73c7c53147679e3e3aa23b1cf1f15a91d6e78f8a548ab73c7c2ad47439e3e2962397cf1f197d1c9e78f8a6e8e1f3c7c4e146cb9e3e289a360cf1f15251afe78f870e8d6b3c7c4ca46ad9e3e28c2349cf1f13c515f678f857c8d073c7c4e8467b9e3e273233ccf1f1389035e78f80d68cdb3c7c40e46579e3e237a077cf1f01dd184e78f86b48c1f3c7c35645dd9e3e26ea2e7cf1f1331171e78f88c48b2b3c7c4d7458b9e3e177218ccf1f063114ae78f89a88a4b3c7c4a841ed9e3e07b20e4cf1f0391140e78f899c82773c7c09d44cb9e3e1ec2120cf1f048112fe183973687f73c7c53940fb9e3e03ea1cdc52f0492585ca2f9540865b08e4ad0428b849656b2035c17b0cf253c41cd8005065a12fc3e8825d05160cf419d89d515763a6c4de806b0d9650b418389ab061a26d40f0850307f6120225fd4f1067a1bb41cd8005063a1a6c5e9423f849a08fa14fc5d5053d118e78f8692886f2f240408cb082d73c7c01e8319034e05aa214c24f04863132211c59d13810f9eb06950f1bbd0f8e78f82571449005e0bd801687233c7c00281b313750e2e75d882e86f73c7c348860e862f0c4c013831686e717b42e3436589961062193c4c10776027451b8ed71d29054e41a89110b9d028e0978152813b3b8c14b847108e60c9c70684db09ba1bf404e8721034a007c0518a26864f0a5c23984710776130426484c7013a28ec28687a50efe3a5204ec09d1d190a4626d84dd052e0694332857c84bf26bc399421789825a020f7c085010e2c620eeceeb09dd022601285fd01110736002808907c60f9c1d241c584a21b842e3419b8b62030630880c08323009c4104169825250b4739415d83de288a09bd4d30c2502ce0028a86804f009c14b4029994609a2013c3d1038a057409b8027005205a41e780b3024604a4002802503222fcc50683c317890646043824f0ac2) (ReplayFast.packedGroup 6 0x394465196ad2bea395473a8e13083620bc45f84311cc62424206800f0aee10b4bfb8e69098239b206ed5a501250306a8480938006024c0c880c101ba07ac0fa8e5f1ee63d9c2578e89069a3b0c0e7882f04fe05020e7d407039e3d5422b843e83eb03740608003012606442a985511cbe3dcc7b3875d03ea238c10441f58006397c0c880931ee603047b3875d01ba154c2a881f504135f5429e41f58322024c7b980c11ece07d47aa80031cbe03744748927039e064444980931ee603047b381f51eaa07ac2ab85511d1208247a7846b1bd108262ab855500b215c20f5c0dd0182000c04981911cbe3dcc7b38e2d03d607d433f8f5483eb115cbe841eb9c5a03047b380031cbe03740c884af09523d847448f5b2dae07ac032806303e9073e104854081bb000c0918e5e814f02bc05680a68183030410797030183397c001c19106f60f140608ca301ba08a42338003039e0dea114c50f0a165ab420695f512123e9c2bd8e35002652bc21882f909820e2a06ec0c1078a000c1bd819101ba3e6424988c9107254246518e990c0a3b2a06ec0c119ca5ab4afa8df31f72127471b40c1878a000c0c8837b0b3e154c2aa85511eaa0a6c7ad84030d42124c46488c10fca214444a829708d63d3c29d8ef10182013457c8dff1e263d343048e470aea0bccb6e40c1878a3d540c8837b05363d6c14b846b1e9e11b423780030926230c47283611ece230444a80c10aaa154427c844b07ee393c6e68def18ae3d3406480dd16d608a400286f309a1037629d8ef104d61a4c12093e101ba3db401f84f287ef15446e68df90c6a34b214dc00306f60a6c7b381cf88ba073a14dc3c51eaa000c2a9855109e237c2060c1911d860dec00183c51eaa03041fb8f5b08ba3d9c17584f105350fde01b84b5092503060608f5b09263ec446440c181823d9c29c8fb111d50f16001837b08b6073e2a88dcc8007064400181cf078a3f04a848f66878b073c1bd8191078a0e2e2ab8f61194654242858ed11d463e741c58604878b3d846f98fb2839f06441bd859f0aae073c1e283f7052e14fc7ad84ad1d1215642ad8f551a920bac270455b852e154c2a8846f08da363c6f18dd91ae6393c379455986f60a5c204846f08da363c6b9820d0de514fe29f840909e211bc2a2820701dd14fe2ab853f018213047aa8f4f0886352445182e9112a3c4c29d8aaf1de114fe2aa85511bad14ee2ab855522d50fde0e780031ecd0f160e780031ece0dec3ab85550aa20a5c2a183f709e211b427b8449078a375c31a8d34878b1d5c2a68543052e15441e2858b2c910fde3ab854d1d1a150c14b81910d86073c1bd85550aa20fdc2048dd71bc2191426c8891098a193c3cb84828813116c7aa43f78eae3a3414b847307ee1b2ca9443f7852e11cc3ab854d1d1a073c20483f70b963f142864409852e11cc2c784c109ba035c00f81a487ef0a5c23987570a9a3a3474a83f7099214321fbc4dd09b6035c51b41cf80060dec65184090eae119c20696ad121257d46f9857b0026073c29f882f287a3b341fb853a8a7f57d42ab9407088638d47cc8fa70862224459f82f8839f33942858f811f7210c40e744678aae3b4ca1e882f280e110c29f44099946000c0c8837b0b3e155c23384091da60bac6a4853f9f423394b5695f51f123f442188e3e8813328c20696ad0a162424afa857b002652bc26084090a773b6476384311c3910262cf855705d635247d384091ef9119e1bd81910b3e328ca84855708ce12b476696ad05d62424afa8fb91a92073c7cc8ce5093b10c47c044679be63a72001c191095212bc23380031eb6542474e44678d1254247b0400386f611740c8875d0b3e155c001849d194654247488e7d19ca119a24ec5550aa23d3c2608dd680071274744800309c30d34761400388ba1d7417580370f22155c10c82230aaa50f4ab5882f106615bc2b98893288e27e4210856b000601643f58558893b5424b5695f51d5a10c470b44679d320bac6a44409886238d21bdc0931ee63f24049840d2d5a2424afa8df30af63f640098e451f7a52bc26084311f190d96260846b08110d8622e853885f33df42858f8885bb0bac73f40c18aa615442788dd8814f3c4c0538f5481271a5cabd8467032203041b286611cbe0b7474494631ece116422088ab114e228c3ff88390fca239c44a82f901263d6c254849281270dec04942f984de09ac00a8f131d86041417c409386c23d3c7b3849d09c2024a1bdc5a50b623db47618037115a05061a38f3c8127050425283611e9e024c3a5860d2ae60dec0f5851b9eda13ce2188e2c89c3155c2aa85bb0842014402c94a91c5912762a985510b1215ec35c849d1c5a06b40f581e30a7e1d5c32486870b1512762bd85570aaa10c402c8f6d08421a442e284278ec23bc21b0d68709820d842c185890af6164421384710d5a136a233d57b1ec10d96abd80c11ea90d86b7a968685bb55ec0608f5503221984abd82dd095e0d8216ece5f05ba229c220845906c10b7672f88e705ba0d86a328f6685bb154c2a884590a7506360dd8466818318440c680c10b5e3db406085af1aca1a5c7a784311c8238b214dc5530aa234e20e7c48d1c6d04fe2ad81cf09ee1d2c27985d7027d06460c88fe32af63de20c8c1911dc2328c7bc41d1807e1aca0c8cf790322569473d41918322))))) (q (q (q (ReplayFast.packedGroup 6 0xa466278c4d2c06311a145cc4f0bce01e41e183d11866314c39d8f1b122a24943af86c3188d09fe129830d17fe15a4612426baaa231320cbc7c1032d099611391f2845b28dc4da421f84ba05ec2c941eb91de23d443c865128fa0eb20b0cd3d2aa2345209fc297004e5df2079c4c509b9029e1888baa80db0a5c2a1874f027e1372015c69b043e569401280e3079e25e401587cf002a03cc189826504d6111401287b7002a087c07995a50d2e09942be870d0056038c1e7831304d62abc36c8491014e1f3c0f1883d12f20a5c57d8f6b02c21fb410486e5053a0cf40f58e7129ba01f4116818b14f601b4534422d907608b453a844e84d7009400a80f3003e1284a204265804a25e43e78731023e1edc00f421f8d361f3c34b802501c625e41cf83a12a520d141bb802b002a0a5c3928afb062603840b08f6b008e472439087150d6a0ef430a96190fda1d1c27e8a7b13b20a2cba441eb94f6141a055c72d146e1bb414740718b824212036d78502f100ae34d802500e202ac3e7806d043e3174ad2801504ca007c258872d0dfa175c7a5858f0db213243a681eb005509963e7806d18ba087c2658025072a0e7c9f188590bd20c4c114c103052d01c603687cf043e1a6c37786a880db0094038806d028e3c2a111c68f0995087e3cf86eb09110866b3f8730842f09943c1420f80c611d2047c5a1141e1d7431b4019802200643c7808e8413132c3a586148403583c38441fb950a49320fac4a9095600ca08dcf83007658ec7c9811b0a5507ae26b84730659073e14b86690a890726112945883230c0416d418f8562227a096c821025a0c4a046c08d0625000e001890482ff000c48141018202344a032c065299d05d634982a6825b1e041d2411f946e1d9a060c4e30595029e01280150da21b5417182230eda1b5401280150da20b8c2be87cf004a005417184cb0dd226d434b80a71456009433f805a814f1ba40128a35015a25e4a208f91003d024e15d900a8057051c1eb400d83f610aa001c00d039e000a006c02b001a000ca838f4e800700ac006800303ea08a4053820900061554096809301823db47618f3d1ece0aec08f8f5b0982085c2c784a31de205fc79583591939047e0498f6d014e082476182bb0b3a08a479e811f0006024c7448f6d014e0824761841b105e22fc0c881ea823f063c09884ab2d15029e104802b001a000c09681752cfe3d3c761811f00d2072405396d9036e22ac7448f3d107222847b64175801a000cb358e2c815702ac08f8015039200ec0ba41f5acd63d3a053c00d023e00540e4803b014e05d60ba961f043e0a5a0e4c0692c7500ae015812d81263d82015c20f01263d5401581c91ee6000c2d3812d1ece115c21f88a3112a1a6c29d8426825b000cb80800c80570034015866101263dca015c00d04d6047c10780931eda3d542cc812d0a76080477881b71e7a5f240158ec2825b225c45281f5087d00ae15c800d023e02ac00a803b00ce5ac4b1d802b1d12062c096979503c62ec2107c20f043209ae049851a8433000c38e96a704320094387421980065a9c352800c841f057400641f5801a000c22b81f4840314ec778800d1eda10c42df8e2c83eb5c047b341eb86863caa0e4ca130005053e2788de50289050631396a681bb021c662408b8f56347a03dc2010481003604980dd000600347b3808b1eda169c34d87611de2053c7aa81eb1146225429d8f4f0b965db42fa8ec30e2e1c2c03d8f7302821a0c712414f8d36000c0a783b91ee5053e34d80030b4e17e434d80030b4e1d8477885fd0b963d3c29d889b1072000c38f8f3d069e3b0c17582ab2865022e13f8f731ec20374001808b106a0724716814f1d660ae40f38f3c839320d400182dd029d022e3f281f51eaa09fc7b98f61001a3d9c06e8003011638b4094820f1e9e0d3c76181c92af23cf20e4c5c10b3211742ab8555006e0bac15c841d039220bc41b8ef111261ff4b5884211d7e3a22107c27f04520862045c0030aae10c47a7846b0fae0d947788f5b056a09ac74483491e7a022c1a1820f193107d613f843903e909fe7b080030b5a1a5c0a08769296e15f4b6d426b89561252114c3490005088e3b686be843308640fac0dd03ea3dca10ccf3d0006155c2a8846b0fae022c7788d7d067a083e1ac8f2a801b000c0068f730ef6193400686971ee5003606e800d004a07d410c8ec3006e1684175820f1c5a50b4111846d2b61088e012942d0fda05a47a7800304463db40e4869d1ec23bc426582910dee267a111c5a70d32140c2ca85fa8433037400681f5004a000c1078e2d06965f2479e8ef10d363db415997c91de2000c1a58f3d007e0d04048978b1e562fc47a7849b1eb5083e0018025002a083c7b6868b0d32183c7b083a90b02107a107c43107763d3a0fac00300f6053e1a78ec2801b003414b407b9eaa10240fa400d81ba000c2ab85530aa2120c0828005041e3d5420480a10886181c5658bd903ea22ac76187ff025238b4017807b01a200340a783531d11083e002800308da3d84272857d0ed61e4a104c34f000507d62ab8443280e242c45588390ffe1e4410c82230f1216841758eb314165484a2841eb88b211020e7c5cb1e0a000a0c8c6ab0272111a0a0c77d000503760018ee31cbd030604e800281273b8c001c5530322000c04980dd0182) (ReplayFast.packedGroup 6 0x20ec5ef86ed136a1ccc5e986d917aa1374036852706d603921bdcf4117b10dc6afa84bc85370cc4afa829b18c2016ca848ccd09c90a6eb56869d2bea1a3c1b883310536016c27295f52a1224242068297037e27d400780130aee11d426d877f1e9a0a9a1b8c02506e10cc6b5695f506f63b8cad28ca32a120004abd840d121215e42bd800f0022004c1bf87d106aa0cc4083832b05c2317a198c355066207c462f810686ff28dc20c89b5023e407491a8c6086f75ab4771873086e30004bed805a815b008405689e681c7047407141e593de31940f24343a2ae0b9496d430f958a1b32184c79f06760dc20cec01906f65424017ca53204600bc869401986f64044094801506f60c2400c819d00ce0c3a184c37f025200544b5802d068506761bf819d0e6204a400a83090c3a17c4241430986fe0674094801508de25ac18487310d360c5a0cec35106f501960ce806486ff26041bdd3d52bea0da673390d3006a459a133c6670cc6199462095b082b3215443c81c681f733145ec83851b3d0346068957b06d103466e3834f19460dfc1bd834d012603440f4932281a30da41a686971946066c1bf837b04ce024c01a93dd06720f440ac831d020a03ec068426786f60da42d8834d01261a5c651837f14d6066c43396df0c921804141805b0bca0ce4007803520be4c94994931d254e4b8c2cd84010142099c351812f2a0658041ab82a724e10566049803514d61fec4068159025e4b8a1bfd46506d10dee1b4957b22210de609585ce86d332146518c4a86cb57fc47943619a2a00945a243538332595a1a5ccf91e8233ca0a9c153141d0d0ea1b820f80d2083a024c049000a06fc13285dc809300fc02481be866f172c7e241f78192032c03c41db8de2102c61e413d83b6419c09e84132641076e03b805a836b2b9c99140438d36010c5f3863d00df54a402d40438b9a18f4021806f1ef6107c153836906a9010e34d85fd0d362f9c037957d060e17347cb863d00b63f140ad82f3036a118c4e981f70086048c4d881db063907de9fd920d22224c9c49c92a680f707dc03d41ef83de13ec5c3432d9b3a52ca104c7230e22082217dc7cd076e45d4172918885bb114c3f684fd0a0a3ae2102c27b279905260a4941e83eb07d49e084af239d033e1cb808f9d9e336c2988cce800f4e1c9de843121310006ad280011212003c206896f0aee3f1421684c7000e19942398336800f13b404780012af637ccb5693bd2bea42646519245083620dc3fe9149121200b4007800725a20b9404f8483020a001406781e318ba1bca003cca3011e13b4b5695f5121200446f9957b081a15e49de9099248a106c41793f105be0bcc17f8eb725250006abd96ad2a1213b40478ee3040a37cc9e093bd000257d484c40019946491415d8ca3248a45248e784af03d2283c41b880f0ffa0004672939d08b2020c003420589da023c6f993ba811f57d47718ca32b4a37ccb56896f08ca10342bb8909001e10b4260832d098e3f1400885790b2e5424310808f21ae33942398471246e0cdc22d82a50d764904040875d1a92374c21983cd05c1023e7718ca32b4a37ccb56896f08ca10342bb8909001e10b4260832d098e3f14a8493d519ca11cc238833705f6023c17582052736422c8e0939905ba12bc508408f85f6451c31d82cf011d0cde3938336840b0bac221845b115620e4102860523990cb692393bf2296426c16e8ce5105e3aec9cf431181721414026408f9946435c8a590bf1fee33943ae82bb083644e441a86071222023c2f3856c85f70bec22b845d19ca44e217dd14508b633949cc42f985ce1b2213fc66f070209fa17bc3d106250b1e1ef83db07ba358a15fc43d054d0a6e00f8ca320390a4626c94ae851725544a1427f967a2d841bc8b5683e7168417584d28127465c049957b2345024e8cb809319464592049c27f012607cc8d085990126465cafa803705d6402c73f882f106e20cca0387fd288e030c8cd850b1be6467213fd6ad232d07ceb8390b68127465c65191972af6468c8b2827f216e467c04981f3233633948cc96ad234257d4218900a8127024c34d828a81274684afa8092851716a43b096751e650446a2781111c8d09fead29196801b3f14006426b8f8e30aa073c7c90f06135400a80e7063907b62938bd4838f071c16382fa82df0c3446e410b81d60a1cb2a887110de201c423885b02160afc17282f6810309ac040816f164e0094145416f989a020413f828a810302041bb8c4d0f3a02041cf8c50810309ac1888b75189a0be4627808106162ffc45c8c2481032c9c62682f9189e0c445ba8081185a05bc3e18bff06fe290a040c07918a209ac04086cd189a0be4627831116ea10a48e888f5123207b4612830b164e0a441e88c5283db313417c8c4f0f863144a1f85db067a2752040c26b0536313417c8c4f06222dd421491d111ea19441358bff18a21f4437687c313720204ade947f021e309462280bd0ce20a744da80790522314cbdc81ed04e20bfca9485ab08c10c46002848305f309ac5ff8311189a0094593825305f2159c5a4878718a60c3403c8c2501d64f9440083c710aa555461942f98622009459388f50ca20be40894311804a021459342f981d60c34612426b84d630da171c5c303f10b2e0738678856b04a403e42ab92325dfa14dc027164d)) (q (ReplayFast.packedGroup 6 0x4f944018651102e23d46e683a31756388c6e98dd11aea1b5c1cc410b9b92042c6ba42938526021c0428b1a85272cdc0418b88816302c405c847484eb38646014167800a1f8a05ec167017a0f3c60240bd99a2335c2948275167609144fb89f30ac223c440f829307860f4465680bd19bd0a4e668829319ad05ce1d08172852714a4b89427782ca264213ac275004e32e213ad55119ad09ae30d8500849308540e5421b852659ba10ac57f05d62e0a109c7d12f89080612e834d0091072eafa937c81c3038439881c6838304ac15f88208353070415c82b71ff90586228915a82a334840b08d2f0a6634f40e581a91746054412183d10786351468395bf28be53aa0b0c079079e05820d4c005063a06a41e78078835306a46a283d102c106a669e961711f6223c72c8d15000a06a45a641e59dba17220e5d4e31a29071679d83d6835328cc51795c50786341a0b9c7c90dae276a09bc9bf03ca1ada062cbbd18e5023e06283d5011d031660080c50a66333a090c347011103166008c02817f31f4287971507a231dc03c8c7d1906585c478881f11de21e447988d3004e2cbc12489cb139e02fc5bf825d018a05341e18c6f0e761974b3093a729320c7c0e384ad29e21e8c636869518f10316124850f07f902fe03c8c832c2e23c440f82490a1e05441fe40bd8a5e5714063954080ff019c2f4405f824241e2001c39307420e741bb800500065d340d4805f00fe2d2c5a7843b168501fe7a08d3f038a33e202fcb4519e604dc68b400387920e4c1bb800504d6000c3e0805f07de22244978f4116722d542f6874080bf000c135839306ee0944b7d8889125e3d0402f86e106e6333ca4783d519b5017e12896fb110a21e44468807111221147a08d67193e17b404283730c8e0b0c087878b2acd000e1358393073a0ddc002800300be32540428b5280bf00140b286e100be2ccc5af8b5912e217b403f87bf20263c6410a8213126a24ac49688f710d221e4429855f02e60d741ad850f055a0c8c1ea8b630a2a1cec7a383ad017a5c3c31982f080bf021465b8253196a3f2c1ea8cbc800709ac1c9839d06ee0d0c65b8d6d0bda1b8400182c1108e24cc05f400384d60e741c983431ada32dc2f68d8900060c84199827480070d0c1ce83931ada32dc5598d89000a2d7c001820103222634142837704d617b4062821b0dc20e7413b86012e12072c02f4277868a00141708aef285a035c23b420186860e741c98d6d196e0a1c6aa826b0bda36240028b5f06ee095c34f832304021e9413ac98d261a06dc82d420182060802001c343073a0e4c6b68cb7050e35541428377000a2d7c13585ed018a086c6c48941000608061008da6818b031413a810f1a1e0b0a10dc5ed04ee0b0c1de8848840303b4191873d0402086c08982150c05086e40088790755080610d821306b65bc4a3f400386860e7414283931ada32dc1438d551282369c13586e10bda2acc6c482c706ee08040e597090e7e19641ea960f000508061ce8343196e0e4c6b68d89000a09ac2f686e116be0ddc02fc05f017f0f54100405f926a24dc4978883100e212c21a810f058602fc02f873f05cd0d0e1358393073a0ddc00287bf06862ccc5a985ed1e3224d41dec88327210d0e05380cb196222ec6b4426b87420e7400281c706862d84042826b16c2043c0658da284d736e40028b610ca223d4b2b83d504d50d0e0e38377068602147a08b6c86870ddc7a08b6d04a20fb44468807021e032c6f042e7900621f4ab2810e82e70c840b9835a83535d342f68180821b27ec1a182e705d64402070ce3d027902be33389e6815316f489940459dee0f54a618ca3015e0d140128ef712f24d042bb804501c202a41e78f150bd20a9c33e9411067250ec430807c815f0d14012804501c202a477b83cf1e2a17a433e849112f24d042bb82a7062606a434780af282200ac05e8bdd09d21b1419c943b10c22bec52683bd04f618d43808ded17ea043470143cd8b560d14651854e84bf094c23f41f388b607ca039c0730d6108d6374825e815b0044056419181620642113c2270469050e1198142824b184c092422188b608821d9c23307650dbe3d8870486570cac1b743c78f9213521ccc39907e10abe1578422816f1dcc05b429382f61262136c29307f506a613681a88287089c0a1436d86560db21e2c9d905990ee62be86da876f5e4c8d743a999aa2cdc3dc93ec872f3b9c1c0c6fd003d0dfe0fb8b4f019a2cb21b5ce8b2d55071e66c8c8106d6071c28e8ce1180e0dfc66e8025167a256cb0b821d12b223c21bfc1c719c20dac2428c06838f32041b58c0706fe071c66e836b180e0e04aa48b3c8703071c66e836b180e0e0447d87648703223caae80271975071e0128b3d199232041b58c070a5a538c65d893d10ba21fc1868c8f01d6071c1e38cae86d70f3c65d838106d633821c5c30305c21d14265438187a6554465d437f8a52334a1b5ccd329fa33620f6c7b92cad01b60f6806d1792538c5ec41ed86d62f7c0f68bd880db2f641b58bdf00da2f6c5cc80271632580c5ea437b849214bc31787d50f1a3bfa1b5c3d117922f545ec94ef07aa0202036c025163201b41868ba901d607bc1e7808107862e645df92e502b22002036cbd9179201b45ee8f4080db009434d8725012a2e1c5ec8bc913261f3c1bd83770d8e) (q (ReplayFast.packedGroup 6 0xd3c03d40f7898a09040a4858903a501ee1a68ab6803b04a4021805b000a1394079801d04b200c401281411cde04fc39180f70cf209b4135824100f61f7c16640f3803a010c0918027025200c400280d101be417a021c3cf07920f541a38043068a04b400e803102520014012806d06ea0254079812b2c92378c6cf8ddf1b164dbc1b5873b0512143c54c8a5f00b904ae3468f9f1e8223c46d08da51b0e1b4c35740f39a12347ca7e8d2480870d1c1a2812d00620094079828902460f2408c831720a616341448031034a007412c8129004a528c14693db0482010c4a0844d09e2144416640f382460d14096803102520a2c1e78349039a03cc12c8211025a04a41e481cd079e0f5408c824107760a5c0128317294600c4094977d12823e3c2c0858323921d5435a40f3825a00c455181fd149e5df41d981a4816704ac0798aa101660f443e492d50dae00c4002802502961e7c51b8749025a0d147dd8821062e09bc1c585d90f0a13242e9414b87a24b5405980f307aa1b5c35a8005004a20840dd86f3078d03ce3e483d125aa19e43a48711016604ac96a802510420c5ca51838b0f0a0cdc8c840b381e64b5405983d1094e19e43a280250762048c1388f7b006204ca079c7c90dae0014079812d150d03ce0958123154202cc1e887c90dae04a400293e309ba2a1c3148377068a0bfc62f974c81674b540598031068a0b3438a87290f921b5c0948119025609b4393886a81671f2496a86d7006204a408c812b04da0b3405986790ee206540ad83c481671f2436b80b280f708c40b6814d0256048c0138031000a13742648187052e0834259807b033603ca06dc4a701b602f207cc35503e22bdc53240df810e145a06dc62f161d029600284e500b501d600280251e6236fc7778db480bb01d48ec405784e60bac2308aaf2e8500c677180f9025205d40a5812d19465ab41ca81230062015c23b969d27c60bfc1798c09045e021c06d405781f204a401296ad1946052c0ba812300620a5c0ce8027017a04b41bb974d01be0c4c87f8c0922a24f1c85082f3155e0ccc1a3846b0bbe474c94b930f274a015c09780a480630e54395851f0252009c0968377052e00943ab87e902ee1f24bd986e9068e0f2c1ea8117017a5d3463086310f7a30249e390a1249a4f2c0958031091201749db41178252009423b81170ba2291409581c109f21a4a0bac0f9025a5ab409495090399052e00284e501f20e5407c8001004e0a5c012812b06265df47b583b30d6a1dd40a5882101720b720a5c29902e903e6094805b000a13747718001052e03e465196ad000a00940a5830b1ed619c421c84e50fc62a1c484840d06623b5c3d9800f002215dc2bc84530426023c06f845f116622c444788f50abe2e2c65b8cdb049a55d2109c129203a04ac17f82a728763d3427f89aa8297052c77196ad000a00942728909081a1064109800f002215dc2bc82df055220820a5cee300020a5c07c96ad000a50ec0c38f4d02961af427284a5083211d427f8378853315dc206428b853208de13d93788387161480e4195846e17da09dc9430516241a086c1af01a103ce002802500da0dd40ca881711120f9c6cf831b1b4101ee0868119069a048c094816500f603cc156410d827e463c01283d50c9a0074a848119004e0d3412c813b0246059427287e30e4619ec18881c3012a31cc594897b0a4e04320e1c0250c9a048c013813302a2122c0e19374855b00941ea864d003a0ddca84816506a2139451b84191c52463c0268c5f018904e609c8328854b04743cd4287a9120ee212ad7c5295d092e58b8b328387070c31695511a31036e00280db00d908f691d925308b6436a0cdcea50e361a5ca1c8ea504961c6c34b847d08d6066c11e898f011e316a125cea504960094235847884970094752871b28720ad211ec129047a120a0d5c1ab299d08f634b871a814b100405241a9ab4a45f4855845d214a142c6f9909681b306a406c41ab834e00f40d581ad000a00543c7846f0e5d08be81590a123f63fe2105c20b0b1a0504037420b854605042c686e283af094412a8b4a836b06d4049418d831a0342096c12d160505560348488825b04640138155004a06ec4108347069208f4a3180050c9a1ddc3b7875b025a1c540bb81a50c9611e20d2cd11059905563068027004a1a1432980052a520ddc3108a2d034a05440aa8c7111ae17ac83d41a5804a183451681a5004e0c4c183977d0ca60d141bb862103ae02f40aa846883af1a140029529037624fc33582e52e51069601286df0a8e57ec01287990f4e1d8c0138aa5034a4b541a38c6703ae0f120d2c0270f4206ec56b410b8e0210c4800400b90be08bc351800b11f9041615282eb059d02566608c551b3604141bb810b004a0c3414d8b650736373404280eb085e2004328885511ea069403680951f3e007c3c3820a834b3304085802516ca021462a8d9b1b9a0c341cd842f0ca223d4400885504a603ac23f8dd100d635d414396570f0e2532085c1a51b9e37343e18cc10bd631546cd8d1b00da093c7cf96cb11e20f3c1e8878d124a02042038dd2820b0414036800509063304082806d000a2d940428c551b36346c186839b1b9a03ac129847f1ba217fc035810a820b31546cd8105004e2d92082cc551b36330404381050496120c186868f0736) (ReplayFast.packedGroup 6 0x15740938043036604f2021c069052e19940938025002a1a5c048813d0346010c08188cd007e312c0c883c3062501a60938069035a04f2034c29700e6049c34b807b002200fc62584732c3201a40be85c7037a1d0c57e83b5098e0c3429283d680d301a434e848880f70094bc5407380e6049c34b808918960a5c05280112c3211cc03f866502ca099434e807a814b01cc0348297024e009400a870708e601fa044c073004a105a03fc6cb027901ce0938257052e04f40d180d10cca02c4021810307920b6a021c241021a11d2011c69b003357d414b81270032008c0d181b3008615140398449040501ce01287cf0e4a008c0938019008615142a687470afa1a5c26589b500f606b414b820f08ea161c11985b9080a148c4c54043852e049c011801907aa3a3436581030175008e00c81270f9e009439282970d521cc4a4d82351daa008c29b84750242095c0a7802507aa00542a1866912c1008e3988f2502ca576408c401980460064367402380461f3c0158127003209dc3548ed50dce1bb4a4d87311e4a009439282970d2e19cc132853708ea50b4048899f295e4dbc284804d0a32114c1a78133249218041f28ef88033008c093809509b206b43e7802b004a1c9414b86970df619cc0488779014a0edc4ec870d0086083c2c38e710032537415c8073046611d477385bb00b101ce0c580770d96040c59a8cc519120bd416c404388de02dc3654023824e0094392829700e609742ff802300fe11bc02181a301121b2a021c297004a1c9403981270bfe01fc2358023061a01acb37825d0056080400c802b0e621a5c14b86fb02de11bc0a28121041a43fc02140238d2e01cc186812700d60094b3780910bfe00ac3928297062a00ac34b895308d6144c23787cf004a01dc0d680230d961de404780b70f3e1c3437389d9042e333c1d48c7680e7049c3e7802b004a1c9414b8073035a068c26c81b300fe11bc365808904da02dc3cf870d0dd21b9c4ec82170a0e03bc55a8137224903be03587cf004a0f24a51899f0bd1022614b846f08d603bc10181cf07aa3a3203fc02b0df61a5c339820f046e45fc2c380191e2e0ae402c85bb072e3dacac0808880e7049c0128725052e00543548ed500fe02c409181291ed611d416f807306be073a094d4a307920482091c02b01fb1a5c18a407fa9361f3c11a87311e4a049c01580250e4a0a5c34b807f062a1aa476a80250f9e1c9414b81270a6e11d409080fd088a17a2090c54509e20466a4d87cf046a1cc401280150a8a19a43ac854c80ff00540b2803d2bb201fc10789530c3e0764764407f835611bc03f40a594d65a040da4043a442448c34b8e710ce60e4413e882f10621f740529351250a4d9c95e91af07fe010a08bcd1316961cd469340fb9a12348c9808d1e81ef2ccca718b3881e72d1c0428c7281b714341eb40bd848e0fca059c165065902962f780898b82170c93d408789ee152203dc4cb098e055202cc59d1cad010e0988134800f168c0a940058742001400387312a0a16cc20981be800f00142d4841100850016b568ee32af6328cad2800503161bec20c8297033a57d4484840d001e004c0048331090600042cb857b052219cc3e78007023e407432a807b0c8606a492193392522016417582d90b8a45041f582f3062501ee03d932b24564e24171928a80f710c42e0902920ca07e484d4043837e59d410c403185d60882013c2d507c1007600e8349017900760438129004e02cc03d801d052e4b54018804308d602243b884632391022601881230629021e09480a500f604a4090407b804e4b54094812d0eb6059c02d401d804e4b540188129017a0d1c04480b3003a1c4c39381a4803b021c05e8129068e02241ca802701663ac403d97b30dd20d141bb802707960f4496a801d052e045cbad40bd800a009c09480bc810f009c0028129010e02f602d80b309c9021e013850f006204a41a380890166069203dc02701661fa203ac701038d010e018812320a5009e01280750086382400e8c63000a2fac12180271b6e1eec1f98889102e02f41c2808702e2380403d823f038a360a03dc005004a2fac05e8087070a04a470385fd0bda065c835814d025a022203ac043003a009c0028b7302520094326964900ea01ec65b8bcd0976021c0918ffe80f71f141f9888b12325dfc66d8e0506d501d65b980fb198a367c2f585628087009c01280db00f60074079837b0a5e538c05e80432c2e23cc40b8e231ade585c47888530a5e538c1bd800516e600946d0815705de55fc03a82c50e6e0f02079c00516e60094aa88bfd187e18bc0408565055623d203dc01d000a009c583807b01e62df436e8c4281e700740138b07000a2dcc06d802510ea159c47a88fb1232223caae81572efd036e06d8c8301e6009c68c40f3800a1b745d340db803a01e4b0b88fb111e39640138d0900f20094a348150819f209cb0b88f1103e14bc8ea82e9110101ee01295511b7d010e002802516f62faca648bce803b010c01383d5003a009406d404380860f5403d801d004e009405e8cb719b60934067836a80f7010c1ea801d049e009c01280bd2d1e5544587878d134232c2021c01d00f60074021407b804e001479a4043800a2e2a00ec043004e03cc094805b04b200c4002802509ba00740e18119062e161418182cd01ee)))) (q (q (ReplayFast.packedGroup 6 0x7400a4019aa5200fc72981b7003201a201fc03f00920d147298f2d050501261a2834d03a20074024833919460fe4a6a831d000e0e3c9904099803a0c7204bc6eb064d02460118380811b0dfc26781f7019a0e1c5924025804a1a92044c1ff03022bd428b819f020201fe23d8fb480f756947f7407382f6005cb204069803a120a032ca7709c9015612d8da880871e4c2be40338e8a1d441eb4029823a14d200bc0070046005c1e78029024e059412b8033031e0df2019c023079e005c0038029024e34fc68987c1004a2d2c34b80772bea04f408b8997034603a407587b71a3e271c676917f0776185a014c127004a001c01180290ce60f3c1b0801702ca095c7a0818f143100a60038023079e00a41c78023024e095c0b2801722c2136c44f40298046049c0038253002e0f3c03b81811e8200a43df8bab0a420f2480488f51a16194430b811301d6339a014c1811e8233cc45d974c802f0f3c01280150d2e019c25f8313060a049c38c801703461b2c1f189c703aa010401f80290f9e01ac34d83d51d4e047c14382a6805300941e78007050a01dc01480332e9a3d045a28d170bda0d945d540339a7e344c63e87c10bda075c5014029824e009400a8067079e0c4c182801703460f8c003804100761b2c0fe8033005231f2019c697094e041caa88cf1193617b468b40299a7e0e1c6894017824e095c1e78313004a0054033808d037a005c34d8b150baa1aa409e8055071d006609381ad0366074401f8007004a00641a78625194650b40488417286e17742bb85790af6018c735802515fa17a405781e1079e1f4c34780290df2130c05a89d9156e02fa014ca072e35001e34d801900ca157434d81270d2e00a40d181b300d22b243c286f5000e049c039802900ca157434d8697008606cc0d6806915920294012827f00660d52034c025007e189465185dd0af22bf469d402980aa1a6c0398029038e1ed4093804300e60094a16855d002a00fc651834d04022874034407380aa049ca6a833900e500a6093869b00ca0094048942d0aba005434b807b061a09741008ac9044e0c6429b802880f70094a1680650d36010c093801500ee09fc56d8007014e492c063803f069a28740c24065824e015403f8089004a50b403d80230aba010c00a8065007e328c19c8201143a53540344065824e0154032807f01120094048942d00e6025a044c025007a069cbc580890bb9025e1aa81f114cd00a63e9830d04ba00a416f85c7091d01fe0118043024e1a6c02a855d00f6025c3808697004a071c03f80fe812f01ec032855d00aa049c34b8025049201fe1a682010a6e17a203dc0650aba015402181270d2e009403f807b0396092401f8339286e535404c80630bd20f3c1e883c3012e0acc1ac8bfb193e32940678c92812f3124934407b8d2e010c02a855d004601ec03f8701038e0acc6bb90e880ff049c0d681b300ca009403f86cb0bba064401f81f080ff019457e85790b1218940398bb280f7049c0d681b300ca0094020807b194601cc2ee81430d0101ee651869b004601942ae805500861a5c07f807504910196011834f0aba1a5c03d8007004a50b41a780730aba010c04b830d04fe00ce1a7967f21a6032c6bc40078aba010c093869704c609cc039800700ca167415c803306a20bec3de81a3036659fc3d685e306d215f43f788390366068c3c2807f012f3d5c189407f838e0b140128077061a0c0413f8adb0d961784aa88bab04a62bf41da89df194e07ac300873d105900ce02180650572001c13980730aba1a5c012807f00660bec1aa80f903e21c043338091038e1f3c32b407f808601942ae869b024e1a5c0d68731057203840e382eb1579019600382730aba015434d8127004a005434b8ac900fe059401e8065034e057c3c2816b2f1602261da82270c2e0a5a03fd0c505d64762003c27300e6157402a869b0086049c0c58697029a025c175836f000e2b24044833d262a04bcb3f8e7100fe5a2a044c69706aa03e40a183010d960382003c27300aa1a5c34d809705d60dbc1728039029a01cc02186730b3a02240e5870103f2001c2e192930a46499a044c043114220c43ee883510ee20dc407882f10be4fc42ce827300aa1a5c34d809705d60dbc0398127031619cc19e80a30b8617bc38180892cfe4bd2051c2730d2e0bac1b7818b24da3bb4b3f807e812f09cc039855d00aa1a6c02186970f2a025c878813b014659fc87440a3829a09cc87a85230e02001c87640978d2e1a6c2ae82731442010c02a8795007201cc09386730146170c0fc8097067a457c8a98215014b068c0d98143075e06441204097829a09cc1aa967f012d028e34b869b0aba09cc03981271592028c0a183af03221b2c8a740a38d2e1a6c2ae82731442010c02a8795029a049c1aa967f224e025e75788310fba20d443b8837101e20bc42f93f1031619cc2e185ef0e06442c044c039025e028c1ac8295012e0c941c680f102b2221405e407f8d2e09cc73882eb06de3abc41b8835101e21dc1758697250e0bac01c818b0d2e009497a80a306b2031c1c694ef16a901eeb3f813280e7049c0bd80552b0a0db403987a70a420644a518475052d01ce34b8055024e157415890fe80d309fc0c280c72245015603388ed004a13ac012806900ce0bfca16805480d31a5c0e881328087) (q (ReplayFast.packedGroup 6 0x4a9a005c85f109a0574888803704c6030417988dd254e027c30482d30016100c37f400b86a24ca49ef800b0642031a060c03712724a9c4f294a3017249c41d3914102720144077931e80f704fc993920d00f63aca050c04b005a0154037920d092e4c74050911101824a9c06682810072034a066c04b222220bc066970281a700a404940cd809600b402a806f002e213449882f312c90306971806f241a125c152840f0126078c09781790316046a050c04b005a015409f9327263a181c20092e300de483424b932504c63ce401b93d90142033495380d3105e20dc41994070ffa511c22180c101aa0424a28863f01da1ce412281130cee19d4470880102fe170435388fc81a748347598aaf072103360258055241a04fc9938497287a20bc419884d288e0442063d31f264605a4278931b07fe17043f388fd00c21a8c93893292cde0f64bc840998b8209e498d407b8d660e42037c06f0cc20632037c33501a6277202ac0190059012eafa802da0be00b4abd906c805b417c0168ca32041011e1798938805b02640258fef006e18841398047005a168482f906f00f6024c48d882f106e20cca0387fd288e031c835881500de410c49c8fe705e641a480190610b820e2402a406f8c4209cc023802d00de031eb56905e80f7417c837804b1fde18841398047005a168413193fb20d620547b7882f067601bc82890430d46182449c82f320065af4830404bab4a417a023d05f077e3ddc25b402da0be01ec0238eb3106e1ff4016904320be012c04980c720d200d622e8034818f417c7598833288e20dc3fe882f280e00dc2d0848d00ab031c832402d805a011e484905e805b1684139905f005a012c023827d1fde20bca038099091a015483240c78a16030c831405586aa590c27380c120c6015432040c188b60cba02ac4650886015204ccee320bd01be5578814806b07a401a8bd680ab0ebca519062809f01a404c806f07a21f4c14b830d0cca013c12e817b00d601cc0dc801b000e57d432f9703027e136c07a854d0dee3d3448686e504da254c07489691a3e00fc12f8d22809f1f4c02a82970cca0c3404c806f2a522c1480182ed01821bb439689b50056137407a943b082a1d3c1a0865b009e0a7a060c09909ca01be10f806e81333dfc06380990181031e034802300d61f8204cc4db266600f4a1b86b30676060a02fc05f057a066a048d08d1ff2116c850407f84f605841028459275d019614d801e809301a40248091004a36946cf80650102585c47a86511962021403f810e80cb0244024802b052e1f3c012806504ae05941d0833100e6005c059801f1ae2150c2e884f70fb502466cf80491b46019465880851176029c0348d6900fe04f4040407f8092031c684406580da01246cf8253026e01946d18bdd00fd019609b806d0092367c1299529004a36943dc813503da40241bb883b11de23d46cc83310dda21e43288113043a03ac6a88069003e0a740328f6b061e0cac18f965f1b0d01963e786ed0ee61a6c32d4025804a1a6c04c402580661b5c39884cd068a0e840bb802507aa01b405681f715021bf43358a8280af1b5c3e4869b150d015634d8068804b026402a8033004a020c0c583d52a523fe40fb81190115015602a8193006604fc041818b0dae1bec3ab95292142428c2b68923288e02643ab8673004a3fe406480c70ad50156aa88033027e020c1ea818b1d562ff4a94806f21420d1404c902b004a1a6c02b4033806601541e8809925aa0f5403c83d1027e1b5c0988aa1094e019407383770742037c28b834b02022b1c0c98d1280cb04c401283d50ee21c9c35a858b0dd60014048810700460434547405580660f441ea813f0dae1f2402a80cd2a5213743f1814b004a0bdc333813109961c9c5e98747068a0d1c0328105098a178c62f4105820a07d48eb93bb095a4f3a032c49f0992178c2db405587a202640b983a1027e009417b80070cce04c40028091003e2abc1344033827e052c012814d05ee199c0198131074205cc0358007000a024413484f5003d00cea94814b004a0f2c1e883d5027e1b5c33381311542162c032812b0be61dc40198747068a2ed4230894f24aa19ac02a9551025905361e8850682970f4404c41438f42050a0a0c2b90281052600c83cc828f072c8574145957e007a08fc7cf023d050e30c82dc8283166c0fc4137886e012209ac083074503c634e8222814703c437880a3026902be09b80811a46031c057413f8d2e01a209ec39300e501c603890a48147094405140adae06000c5f4802b0d3a30c41fa9703074a08a45f48c310cce0fd40a3836306ce048c05683e0811b09ec9e3401d803a0232044c01d011103ce00e80f281ef007407b413b803a092a09bc01d06fd04d600e81da802b00541044111803a0442098c0150595046e00e811a81cf007407340c1803a0302096c01d05ad022e00e808a825700741494129803a0fa2093c01d0e49048e00e85e8824300740ff411d803a133a08cc01d152d045e00e8ade822b007451f410d803a24a2080c01d15e903fe00e81ee81f30074a1640f1803a102a077c0150229034600e8900819f007424040cd803a098205ec01d165d02ee00e8b32816f00745a240b5803a2d3a058c01d16cd02be00e8b68814b007459c40a3803a2caa024c01d16b500fe00e8b46802b) (ReplayFast.packedGroup 6 0x421a00ac009000e002a008c00d0d2e011c818400b801a1a5c04840098d3600ac0038015003e0eec00e800900561f4c186804f0015002614b80090056001c02d801507760074332800d020e01f4547810d0d3a0f540088055008628da00ec02b000e0054014801d0012041c68f83d11cee3e2a014c015052e001c004800d0d2e11ac0624015801200fc00a83cf094d005601f8297194600ac0038665203a152ca848ee3002a081c0fe86930052047cb604015852e328c0158007203a1994004800d01661a74020969d061a113c00a40419dc608b4272403f80560a6c65180070012003434b803f0082036480e854b2a120134000850b0a9a24247a687cb0ee2003c3604041852e00ac14d808f08d6010201fc02b007e0dc4022803e809b039422e805d03d201e2022c00509b501060038009001a04a405f8a7e807f00ac00387e0805700ac1d0839f072a0ddc0048101004a145c59081351a262b0c67c403d87da22344038f411036525c0584035809202047a08cc501620214033402b80561a6c1bb8007001200f4068808907a200d4020803f1a7e17b463e403f884a00fc05a8353174900fe01f85ed0179010600686970352058201fd65706a623cc5bf889d272100f600483f5020e0024001807907ea1a6c0158377000e003434b823b007a54340458d3f0bda058201ec0b71a2e045404285ed1ff900d66918d1f007e01b40cc8baa80570a5c34d846b000e00348e48a8f09ca00241bb83f5000636c40fb81008047023c00d8117019209d200ec00d0d2e017c64d4011803e08941e78011002a01544da844e802b00b406f974c8023059412b81448013001c0048697001a007400380230056016c651801f04ce004400686970fae002413440118b9a50042d58011002900ae0048007005605240118007001200ac651801f0fae003434b82688057003434b801c804700d434b8009001a0d1400ec69b0071002600e80230c82528c026875303be11bc34d89e501e200240158007068a0f2423b811c8057035c38a84e48013001c1688065203a002200ec0230c82001ca51804d0ea6077c237978311ba0ddc02d830d003a19e44f282d1203a0f2408e401d800e0ddc02d84e51ae6226408e801d015e0e1c0244023a946008c003837713ca0b4400f95091dc607c2011c8dd061a00ac02480071dd6008c7a08cc4805700ac0038eeb0047003434d89e5004619aa015c0071dd6003434d80090047328c54740098d36023c003800d0d2e00e405c864113ca528c46e804d1dd611bc0b781df0286006400d80cb150229fc484840d0a16002432780d72229006e05d8e190149006600686971661005e1fa974c80170a3c4d382a0800f01dc01a800b006a0a5c3328023000e005c0158041007a006400d8077008a0c343e9804f2cde0f0c32b835504160142022c063006a008c0038017008a344c03b8d17016e0454053404580ee005c01a80070046018c0378073070e0112039c7c7014601dc03c80b50a5a0792037c0350046005c03180071a7e028c1c387c1011e03dc6018a3907e5018e01a806300ee002a031c017010200d4011800705fa013c024809529de37841c38cc4806b13341fa8063002e020403b803500cf01246f08cc501621f041c180fa806b0fd40318049002e02041bb803480c7003400b802b00821a5c03181e720a5018e14b86652a5211bc34e87af00c613fc0924063aa520a5c0f380170056010407c8e73034206c403181cf0405018e00680fc80c3003434b816280571a6ca1b8067003201dc484802b000e008c028c391008b071c09480bd014e31f2015c297286e018c01580672a521ebc1fa81af024500ae332820e801b15740064017aa52000c00b400d815a00acb8183cf2b4a007c34d9703008a1a5c18982ff00a201540068a7a80ab13a4039838e801b016cad2801f001a5c0a028c05b2b4a007c34d970300fa00362eb800c80973d0406e40479fd2116c813403ba18218e48e940398266317c00090fe806f40040a382eb206500d6ab7809480530f5414b87930c9d002e01682a300960154016800b222200ec037920d264a00a413c8093263600e426f927100c20abc1798317002e038a005c00b0096015409f9327241a00dc9ec8035155e4a9c0238aaf254e04fc993807b241900d6005802d0096015409f93d9264e4c74303806f241a125c9388391059207cc05e8455105e091433993f1280e0c5c22182f30c462382005c04b005a01540ae800b254e00d4028813f264e4a9c9069111006e01ee18b867305f1014601a815d222201bc0cd805103ee02f418b831307221a741e88067010e0722028c017062d00d609f932702ba4444023920c801712e4025802d00aa04fc993920d01420574888943d105e4fc400592a713ca2374938839105e6188c1dd931a801748340ae9111027e4c9c971800b007a024ca1e88370ffa20bc426812f006e125c9928263013e182472382f300a249c42e180c100690146179821b2a51002e0ae911125c604fc993806f241a125c992807b105e20dc419884d288e002c1c889e5185e4a9c3fb821a8017026406087fd27e221340ae9111006e098c0058093025e0144953809f0c12391c1798035806a031a028c15d222200dc4f288dd24e20bcc8a0862300a24c6c2358a8d019d030642f84030d5604e42da83a72946))) (q (ReplayFast.packedGroup 5 0x4484b77862b0d461004b274005800a001e1a2800e800b002434b800d00060054007905303ce1a6c1bb828b002d000e001800f002230c2001c005001e0fd41a280150d360ddc004800d0d2e023400e82630b3a001c00582bb07260d24199841b08622a74001882f0046003434b91512276443489784010c0e1a8c9f188fd0b8643ba002c00f07ea0d1400080150d3600240068697074a54a41a3834906660d5c002808d003a002c01d8a9d083620bc42f8f01221a014c987400589ca000600780050e2a0054004800d0d2e0a5c34780f1003e000c243847501ae000419f8952803f00540028013001e1c543e780f1052e00240068697072a00cc2e88c311ed6040c4a080112c32009c4a980210312036a002c00f07ea005434d869700120234007800d20a60d1400e800700160aec04783770036020c0128ad3000a2e2c4b1813a803b003434b81fa802b003c00a83a1003a003c0018014803b003c1fa837700690056009806d001e0ddc024804b00920484036800f06ee00f2009c3f5001f0024003800f00ca0a5c2e8829b009e005400e86fd030e1bdc016800d0d2e5f8c0098c7301f601ac3d4401d9ed60c4a00ac009000e003c03282970ba2049c07f817b002a11d47b58233045627d434e8309013500560048007001e019414b85d101fe05ec14d800d0d2e1bf437b97e301e6004e5858132801f001c004800d0d2e003c8bf869d0d1e004cb5680011dc6542414b847513ea2a1a009c00700b5004600480011ed60a5a007c0090d2e003c008869b046d004600680090d2e003c4a98007003e00442ed82bd00b610c4030809d0dfa13bc04b8074801f004400496ad001e004c15e8ee3001a1a5c54e873100e9004e0078ca32d5a001c004800d0d2e3b8c13d925712da0382007d6ad000e0024006869700025424007827b00fe0a5c33284751be627d400993bc801f54240008ca30022001c004800d0d2e0af4047800f047a0a5c3328475047227d47e980138b16139402b8890801f004415e86971dc6328c003800d2a124f5400096ad001219cc0098431272e0a5c484870102823dac00781c70b86182c9464013ad5a0004771800719460034a8493d500220af434b8be1002a002422d8431270646d4380895d121210340e3937f002615ec3e78254802b001c004800d002a170c2e090eb0152071c14b87cf1ed602aa00ac00d0ce6050402c810b226d00460038009001a1a5c339899b2d5a45f4651801112da167404780151dc654249ea87ef105e20dc41994070ffa511c00e8141006e40040a380c3212500760048697001a001c4cd8ca300020044b56917d0b8201c48408ff30062) (q (ReplayFast.packedGroup 1 0x1a5c0068003002a003c82981e712a61a6c11b8add00020ddc002800705163c5c0178e71038e098c009801b003200e42f080cb013a0ccc0ee91292216) (ReplayFast.packedGroup 0 0x690012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36350 : (runProg 6 (evenMask 217) (s36350,get4 s36350 0) p36350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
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
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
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
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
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
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 34] [30] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 51] [30] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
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
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h36 h44 h84 h86 h88 h90 h94 h100 h102 h104 h106 h112
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36350 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3392,Z6730,(R u1 Z5 1)⟩,⟨(R u94 Z709 94),(R Z4254 u86 86),Z7201,(R u94 Z709 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5066 u84 84) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2700,(R Z5857 u112 112),Z2700,Z2700⟩⟩,⟨⟨Z158,Z3596,Z6848,Z158⟩,⟨(R Z889 u26 26),(R Z4456 u112 112),(R (R Z7357 u34 34) u44 44),(R Z889 u26 26)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R Z5206 u84 84) u86 86),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6106,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z344 79),Z3769,Z6942,(R u79 Z344 79)⟩,⟨(R u88 Z1158 88),Z4708,Z7606,(R u88 Z1158 88)⟩,⟨Z2340,(R Z5352 u86 86),Z2340,Z2340⟩,⟨Z3086,(R Z6276 u44 44),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z551 79),(R Z4054 u84 84),Z7067,(R u79 Z551 79)⟩,⟨Z1403,(R Z4922 u84 84),Z7773,Z1403⟩,⟨(R u113 Z2530 113),(R Z5639 u112 112),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u94 Z3223 94),Z6579,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3455,Z6752,(R u65 Z28 65)⟩,⟨(R u15 Z738 15),(R (R Z4288 u86 86) u106 106),(R (R Z7252 u34 34) u44 44),(R u15 Z738 15)⟩,⟨Z1791,(R Z5086 u86 86),Z1791,Z1791⟩,⟨Z2753,Z5966,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z201 1),Z3661,(R Z6876 u44 44),(R u1 Z201 1)⟩,⟨(R Z964 u84 84),(R Z4518 u102 102),(R Z7413 u34 34),(R Z964 u84 84)⟩,⟨(R Z2131 u106 106),(R Z5244 u84 84),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2920 49),(R Z6150 u44 44),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u88 Z393 88),Z3842,(R Z6993 u34 34),(R u88 Z393 88)⟩,⟨Z1247,(R Z4751 u84 84),(R (R Z7647 u34 34) u44 44),Z1247⟩,⟨Z2357,(R (R Z5387 u86 86) u102 102),Z2357,Z2357⟩,⟨Z3113,Z6338,Z3113,Z3113⟩⟩,⟨⟨Z599,(R Z4122 u84 84),Z7115,Z599⟩,⟨(R u90 Z1436 90),(R (R Z4948 u86 86) u112 112),(R Z7808 u44 44),(R u90 Z1436 90)⟩,⟨(R u49 Z2548 49),(R Z5722 u102 102),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3254 127),Z6615,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3505,Z6777,(R u65 Z65 65)⟩,⟨(R u79 Z757 79),Z4320,Z7279,(R u79 Z757 79)⟩,⟨Z1893,Z5146,Z1893,Z1893⟩,⟨Z2779,Z6016,Z2779,Z2779⟩⟩,⟨⟨Z251,Z3699,(R Z6896 u44 44),Z251⟩,⟨(R Z995 u24 24),(R Z4592 u102 102),Z7453,(R Z995 u24 24)⟩,⟨Z2217,(R (R (R Z5278 u84 84) u102 102) u106 106),Z2217,Z2217⟩,⟨Z2966,(R Z6194 u34 34),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z441 65),Z3875,Z7015,(R u65 Z441 65)⟩,⟨(R u90 Z1323 90),(R Z4784 u86 86),(R Z7681 u44 44),(R u90 Z1323 90)⟩,⟨Z2384,(R (R Z5414 u86 86) u112 112),Z2384,Z2384⟩,⟨(R u63 Z3140 63),Z6460,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z616,(R Z4174 u112 112),Z7146,Z616⟩,⟨Z1499,(R Z4995 u106 106),Z7842,Z1499⟩,⟨(R u49 Z2597 49),Z5752,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3271 63),(R Z6675 u44 44),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3555,Z6820,(R u1 Z104 1)⟩,⟨(R Z810 u112 112),Z4360,Z7299,(R Z810 u112 112)⟩,⟨(R Z1948 u40 40),Z5186,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2834 127),(R Z6064 u34 34),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3739,Z6916,(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1074 u86 86),Z4644,Z7488,(R Z1074 u86 86)⟩,⟨(R (R Z2292 u100 100) u106 106),(R Z5312 u84 84),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R u63 Z3025 63),Z6231,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 Z491 90),(R Z3986 u86 86),Z7037,(R u90 Z491 90)⟩,⟨Z1369,Z4857,(R Z7747 u34 34),Z1369⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z5493 u106 106),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R Z3200 u30 30),(R (R Z6551 u34 34) u44 44),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z669,(R Z4212 u84 84),Z7176,Z669⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5030,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u36 Z2655 36),(R (R Z5812 u102 102) u112 112),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3322,Z6710,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3399,Z6735,(R u1 Z15 1)⟩,⟨(R u94 Z714 94),(R Z4263 u86 86),Z7225,(R u94 Z714 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5072 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2707 49),(R Z5870 u112 112),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z162,Z3616,Z6855,Z162⟩,⟨Z923,Z4466,(R Z7361 u34 34),Z923⟩,⟨Z2086,(R (R Z5213 u84 84) u102 102),Z2086,Z2086⟩,⟨(R u88 Z2889 88),(R Z6131 u34 34),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z364,Z3794,Z6959,Z364⟩,⟨Z1181,(R Z4718 u112 112),Z7620,Z1181⟩,⟨Z2344,(R (R Z5364 u86 86) u102 102),Z2344,Z2344⟩,⟨(R Z3096 u44 44),Z6288,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z562,Z4062,Z7080,Z562⟩,⟨Z1413,(R (R Z4930 u84 84) u106 106),Z7786,Z1413⟩,⟨(R u113 Z2534 113),(R Z5659 u112 112),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3235 63),Z6587,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3462,Z6758,(R u65 Z32 65)⟩,⟨(R u79 Z743 79),(R Z4296 u86 86),(R Z7256 u34 34),(R u79 Z743 79)⟩,⟨(R Z1813 u100 100),Z5101,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2762,Z5984,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z221 65),Z3668,Z6880,(R u65 Z221 65)⟩,⟨Z969,(R Z4528 u106 106),Z7425,Z969⟩,⟨Z2142,(R (R Z5249 u84 84) u102 102),Z2142,Z2142⟩,⟨(R u49 Z2929 49),Z6157,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3854,(R Z6999 u34 34),(R u104 (R u88 Z398 88) 104)⟩,⟨(R Z1260 u26 26),(R Z4761 u106 106),(R Z7651 u34 34),(R Z1260 u26 26)⟩,⟨Z2361,(R Z5396 u86 86),Z2361,Z2361⟩,⟨Z3117,(R Z6410 u34 34),Z3117,Z3117⟩⟩,⟨⟨Z604,(R Z4128 u86 86),(R Z7131 u34 34),Z604⟩,⟨Z1464,(R Z4957 u102 102),Z7812,Z1464⟩,⟨(R u113 Z2570 113),(R Z5733 u106 106),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3258 127),Z6620,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3514,Z6785,(R u65 Z69 65)⟩,⟨(R u15 Z762 15),Z4328,(R Z7283 u44 44),(R u15 Z762 15)⟩,⟨Z1911,(R Z5159 u102 102),Z1911,Z1911⟩,⟨(R Z2801 u86 86),Z6025,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z262,Z3706,Z6900,Z262⟩,⟨Z1031,(R Z4604 u102 102),Z7465,Z1031⟩,⟨Z2224,(R (R Z5283 u84 84) u102 102),Z2224,Z2224⟩,⟨(R Z2988 u26 26),Z6200,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z450 65),Z3880,Z7025,(R u65 Z450 65)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R (R Z4792 u86 86) u106 106),(R Z7733 u34 34),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z5436 u106 106),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3154 127),Z6482,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4188,Z7150,(R u15 Z622 15)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R Z5003 u102 102),(R Z7847 u44 44),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 Z2622 113),(R (R Z5796 u102 102) u106 106),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3291 127),(R Z6683 u44 44),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3572,Z6825,(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4368,Z7306,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2002 u40 40),Z5191,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2846 127),Z6079,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z300,Z3747,(R Z6922 u34 34),Z300⟩,⟨Z1086,(R Z4664 u106 106),(R Z7588 u34 34),Z1086⟩,⟨Z2300,(R (R Z5318 u86 86) u102 102),Z2300,Z2300⟩,⟨(R u127 Z3049 127),Z6244,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4000,Z7044,(R u90 Z502 90)⟩,⟨Z1381,(R Z4874 u102 102),(R Z7758 u34 34),Z1381⟩,⟨(R u49 Z2509 49),(R Z5599 u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3208,(R Z6556 u34 34),Z3208,Z3208⟩⟩,⟨⟨Z689,(R (R Z4228 u84 84) u106 106),Z7184,Z689⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5042,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2665,(R (R Z5819 u106 106) u112 112),Z2665,Z2665⟩,⟨Z3326,Z6714,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3420,Z6740,(R u65 Z20 65)⟩,⟨Z719,(R Z4270 u86 86),(R Z7233 u44 44),Z719⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5077 u86 86),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2732 113),Z5938,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3620,Z6861,(R (R Z190 u84 84) u100 100)⟩,⟨Z937,Z4484,Z7385,Z937⟩,⟨Z2102,(R Z5221 u84 84),Z2102,Z2102⟩,⟨(R u104 Z2897 104),Z6135,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3823,(R Z6972 u34 34),(R (R Z377 u24 24) u40 40)⟩,⟨(R u88 Z1228 88),Z4732,(R Z7626 u44 44),(R u88 Z1228 88)⟩,⟨Z2349,(R Z5368 u86 86),Z2349,Z2349⟩,⟨Z3105,(R Z6310 u34 34),Z3105,Z3105⟩⟩,⟨⟨Z586,Z4078,Z7099,Z586⟩,⟨(R u90 Z1421 90),(R Z4936 u84 84),Z7793,(R u90 Z1421 90)⟩,⟨(R u113 Z2538 113),(R (R Z5689 u106 106) u112 112),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3244 63),Z6597,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3489,Z6762,(R u1 Z37 1)⟩,⟨(R u79 Z747 79),(R Z4302 u86 86),Z7262,(R u79 Z747 79)⟩,⟨(R u36 Z1828 36),Z5125,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2769,Z5996,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z232 65),Z3675,Z6884,(R u65 Z232 65)⟩,⟨Z978,(R Z4538 u112 112),Z7432,Z978⟩,⟨(R (R Z2157 u34 34) u44 44),(R (R Z5259 u84 84) u102 102),(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨(R u113 Z2946 113),Z6162,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3861,Z7005,(R u1 Z415 1)⟩,⟨Z1287,(R Z4771 u84 84),Z7659,Z1287⟩,⟨Z2365,(R (R Z5401 u86 86) u106 106),Z2365,Z2365⟩,⟨Z3121,(R Z6430 u44 44),Z3121,Z3121⟩⟩,⟨⟨Z608,Z4140,(R Z7135 u34 34),Z608⟩,⟨(R u94 Z1479 94),Z4980,Z7816,(R u94 Z1479 94)⟩,⟨(R u113 Z2574 113),(R Z5737 u106 106),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3263 127),Z6628,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z88,Z3525,Z6806,Z88⟩,⟨(R u15 Z766 15),(R Z4342 u106 106),Z7287,(R u15 Z766 15)⟩,⟨(R Z1920 u102 102),(R Z5163 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6031,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z269,Z3718,Z6905,Z269⟩,⟨Z1046,(R Z4616 u102 102),Z7477,Z1046⟩,⟨Z2237,(R (R Z5295 u84 84) u106 106),Z2237,Z2237⟩,⟨Z2992,(R Z6215 u44 44),Z2992,Z2992⟩⟩,⟨⟨Z472,Z3885,(R Z7029 u44 44),Z472⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z4806 u106 106),(R Z7738 u34 34),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5455 u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3165 127),(R Z6536 u34 34),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4192 u84 84) u86 86),(R Z7164 u44 44),(R u79 Z646 79)⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5010,Z7852,(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u113 Z2633 113),(R (R Z5800 u102 102) u106 106),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3297 127),Z6691,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3578,(R Z6839 u34 34),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4428,(R Z7333 u34 34),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2009 104),(R (R Z5197 u84 84) u86 86),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2852 127),Z6088,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3759,Z6929,(R u15 Z317 15)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z4680 u112 112),(R Z7593 u34 34),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2326,(R Z5340 u86 86),Z2326,Z2326⟩,⟨(R u127 Z3057 127),(R Z6255 u34 34),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4007,Z7049,(R u15 Z519 15)⟩,⟨Z1390,(R Z4905 u86 86),(R (R Z7762 u34 34) u44 44),Z1390⟩,⟨(R u49 Z2515 49),Z5606,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u94 Z3213 94),(R Z6562 u34 34),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4240 u84 84) u112 112),Z7190,(R Z696 u30 30)⟩,⟨(R Z1629 u30 30),Z5054,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2678,(R (R Z5843 u106 106) u112 112),Z2678,Z2678⟩,⟨Z3355,(R Z6721 u34 34),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3436,Z6746,(R u65 Z24 65)⟩,⟨(R u15 Z730 15),(R Z4282 u86 86),Z7237,(R u15 Z730 15)⟩,⟨(R u36 Z1770 36),(R Z5082 u86 86),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2743 113),Z5960,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z194,Z3649,Z6872,Z194⟩,⟨Z941,(R Z4500 u112 112),Z7392,Z941⟩,⟨Z2108,(R Z5239 u84 84),Z2108,Z2108⟩,⟨(R u104 Z2902 104),Z6139,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3829,Z6979,(R u104 (R u88 Z389 88) 104)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4742 u102 102),Z7632,(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2353,(R Z5372 u86 86),Z2353,Z2353⟩,⟨Z3109,Z6328,Z3109,Z3109⟩⟩,⟨⟨(R Z590 u44 44),Z4100,Z7109,(R Z590 u44 44)⟩,⟨Z1427,(R (R Z4943 u86 86) u102 102),Z7804,Z1427⟩,⟨(R u49 Z2542 49),(R Z5717 u102 102),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3250 127),Z6607,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3496,(R Z6769 u34 34),(R u1 Z43 1)⟩,⟨(R u79 Z751 79),(R Z4308 u86 86),(R Z7267 u44 44),(R u79 Z751 79)⟩,⟨Z1871,(R Z5141 u106 106),Z1871,Z1871⟩,⟨Z2775,Z6008,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z239 65),Z3683,(R Z6891 u34 34),(R u65 Z239 65)⟩,⟨Z985,Z4544,(R (R Z7448 u34 34) u44 44),Z985⟩,⟨Z2204,(R Z5265 u84 84),Z2204,Z2204⟩,⟨(R u113 Z2955 113),Z6170,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3866,Z7010,(R u1 Z426 1)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R Z4780 u84 84) u112 112),Z7675,(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2369,(R (R Z5408 u86 86) u112 112),Z2369,Z2369⟩,⟨(R u63 Z3127 63),(R Z6453 u34 34),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z612,(R Z4154 u102 102),Z7141,Z612⟩,⟨(R u94 Z1483 94),Z4988,Z7837,(R u94 Z1483 94)⟩,⟨Z2593,(R Z5748 u112 112),Z2593,Z2593⟩,⟨(R u63 Z3267 63),Z6663,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3539,Z6814,(R u1 Z92 1)⟩,⟨(R u79 Z786 79),Z4352,Z7291,(R u79 Z786 79)⟩,⟨Z1933,(R Z5177 u106 106),Z1933,Z1933⟩,⟨(R u63 Z2820 63),Z6040,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z275,Z3724,(R Z6912 u44 44),Z275⟩,⟨Z1065,Z4632,Z7483,Z1065⟩,⟨Z2278,(R (R Z5308 u84 84) u112 112),Z2278,Z2278⟩,⟨(R u90 Z3006 90),Z6223,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R Z484 u26 26),Z3976,Z7033,(R Z484 u26 26)⟩,⟨Z1343,Z4838,(R (R Z7743 u34 34) u44 44),Z1343⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5477 u102 102) u112 112),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3182,(R Z6546 u34 34),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z657 79),(R Z4204 u84 84),Z7170,(R u79 Z657 79)⟩,⟨Z1553,(R (R Z5025 u102 102) u112 112),Z1553,Z1553⟩,⟨Z2645,(R (R Z5807 u102 102) u112 112),Z2645,Z2645⟩,⟨Z3318,Z6703,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3589,(R Z6844 u34 34),(R u36 Z148 36)⟩,⟨(R Z885 u26 26),Z4448,Z7341,(R Z885 u26 26)⟩,⟨(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112),(R (R Z5202 u84 84) u86 86),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112)⟩,⟨(R Z2880 u40 40),Z6096,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z335 79),Z3763,(R Z6936 u34 34),(R u79 Z335 79)⟩,⟨(R Z1151 u24 24),(R Z4693 u112 112),Z7597,(R Z1151 u24 24)⟩,⟨Z2330,(R (R Z5348 u86 86) u112 112),Z2330,Z2330⟩,⟨Z3068,Z6264,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z543 79),(R Z4034 u112 112),Z7056,(R u79 Z543 79)⟩,⟨Z1399,(R Z4917 u112 112),(R Z7766 u34 34),Z1399⟩,⟨(R u113 Z2526 113),(R Z5623 u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u94 Z3219 94),(R Z6567 u34 34),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z704,(R Z4244 u84 84),Z7196,Z704⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5058 u84 84),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z5849 u106 106) u112 112),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3375,(R Z6726 u44 44),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3394,Z6731,(R u1 Z8 1)⟩,⟨Z710,(R Z4255 u86 86),(R Z7217 u34 34),Z710⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5069 u84 84) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2701 49),Z5862,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u36 Z159 36),Z3613,(R Z6851 u44 44),(R u36 Z159 36)⟩,⟨(R (R Z913 u84 84) u86 86),Z4458,(R Z7358 u34 34),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112),(R (R Z5207 u84 84) u86 86),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6108,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z346 79),Z3771,Z6943,(R u79 Z346 79)⟩,⟨(R u88 Z1159 88),(R Z4710 u112 112),(R Z7607 u44 44),(R u88 Z1159 88)⟩,⟨Z2341,(R (R Z5356 u86 86) u106 106),Z2341,Z2341⟩,⟨Z3089,Z6280,Z3089,Z3089⟩⟩,⟨⟨(R u79 Z555 79),(R Z4056 u84 84),Z7074,(R u79 Z555 79)⟩,⟨Z1404,(R Z4924 u84 84),Z7775,Z1404⟩,⟨(R u113 Z2531 113),(R Z5647 u112 112),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3224,Z6580,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3456,(R Z6754 u34 34),(R u65 Z29 65)⟩,⟨(R u15 Z739 15),(R Z4290 u86 86),(R Z7253 u34 34),(R u15 Z739 15)⟩,⟨Z1808,(R Z5087 u86 86),Z1808,Z1808⟩,⟨Z2755,Z5968,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z206 1),Z3663,(R Z6877 u44 44),(R u1 Z206 1)⟩,⟨(R Z965 u84 84),(R Z4520 u102 102),Z7415,(R Z965 u84 84)⟩,⟨(R Z2133 u106 106),(R Z5245 u84 84),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2921 49),(R Z6151 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3845,(R (R Z6996 u34 34) u44 44),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1248,(R Z4752 u86 86),(R Z7648 u34 34),Z1248⟩,⟨Z2358,(R (R Z5388 u86 86) u102 102),Z2358,Z2358⟩,⟨Z3114,Z6340,Z3114,Z3114⟩⟩,⟨⟨Z600,(R Z4124 u84 84),Z7116,Z600⟩,⟨Z1439,(R Z4949 u86 86),(R Z7809 u44 44),Z1439⟩,⟨(R u49 Z2550 49),(R Z5723 u102 102),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3255 127),Z6616,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3508,Z6781,(R u65 Z66 65)⟩,⟨(R u15 Z759 15),Z4322,Z7280,(R u15 Z759 15)⟩,⟨Z1894,Z5147,Z1894,Z1894⟩,⟨Z2781,Z6022,Z2781,Z2781⟩⟩,⟨⟨Z256,Z3701,Z6897,Z256⟩,⟨(R Z996 u24 24),(R (R Z4593 u102 102) u106 106),Z7459,(R Z996 u24 24)⟩,⟨Z2218,(R (R Z5279 u84 84) u102 102),Z2218,Z2218⟩,⟨Z2977,(R Z6195 u34 34),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z446 65),Z3876,(R Z7022 u44 44),(R u65 Z446 65)⟩,⟨(R u90 Z1324 90),(R Z4786 u86 86),Z7682,(R u90 Z1324 90)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R Z5415 u86 86),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3151 127),(R Z6474 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z617,(R Z4176 u112 112),(R Z7147 u44 44),Z617⟩,⟨(R u94 (R u90 Z1527 90) 94),(R Z4998 u112 112),(R Z7843 u44 44),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u49 Z2598 49),(R Z5790 u102 102),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3272 63),(R Z6676 u44 44),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3559,Z6821,(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4362,(R Z7302 u44 44),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1950 u34 34) u40 40),(R Z5187 u112 112),(R (R Z1950 u34 34) u40 40),(R (R Z1950 u34 34) u40 40)⟩,⟨(R u127 Z2837 127),Z6067,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3742,Z6917,(R (R Z297 u86 86) u102 102)⟩,⟨Z1075,Z4648,(R Z7568 u34 34),Z1075⟩,⟨(R (R Z2293 u100 100) u112 112),(R Z5314 u86 86),(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨(R u63 Z3036 63),Z6234,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z496,Z3990,Z7038,Z496⟩,⟨Z1375,Z4858,(R (R Z7754 u34 34) u44 44),Z1375⟩,⟨(R Z2477 u44 44),Z5587,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R Z3201 u30 30),(R (R Z6552 u34 34) u44 44),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z671,(R (R Z4220 u84 84) u102 102),(R Z7178 u34 34),Z671⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5038 u106 106) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2656,(R (R Z5813 u102 102) u112 112),Z2656,Z2656⟩,⟨Z3323,Z6711,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3412,Z6736,(R u1 Z16 1)⟩,⟨Z715,(R Z4266 u86 86),Z7226,Z715⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5073 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),Z5890,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z172,Z3617,Z6857,Z172⟩,⟨Z925,Z4468,Z7364,Z925⟩,⟨Z2087,(R (R Z5218 u84 84) u112 112),Z2087,Z2087⟩,⟨(R u104 Z2891 104),(R Z6132 u34 34),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R Z374 u24 24),Z3810,(R Z6961 u34 34),(R Z374 u24 24)⟩,⟨(R u88 Z1216 88),(R Z4720 u112 112),(R Z7623 u44 44),(R u88 Z1216 88)⟩,⟨Z2345,(R Z5365 u86 86),Z2345,Z2345⟩,⟨Z3099,Z6290,Z3099,Z3099⟩⟩,⟨⟨Z565,Z4064,Z7081,Z565⟩,⟨Z1414,(R (R Z4933 u84 84) u112 112),(R Z7789 u44 44),Z1414⟩,⟨(R u113 Z2535 113),(R (R Z5676 u102 102) u112 112),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3237 63),Z6588,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3465,(R Z6759 u44 44),(R u65 Z34 65)⟩,⟨(R u79 Z744 79),(R (R Z4298 u86 86) u112 112),Z7259,(R u79 Z744 79)⟩,⟨(R Z1814 u100 100),Z5116,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2763,(R Z5990 u34 34),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z225 65),Z3670,Z6881,(R u65 Z225 65)⟩,⟨Z972,Z4530,Z7426,Z972⟩,⟨Z2143,(R (R Z5254 u84 84) u112 112),Z2143,Z2143⟩,⟨(R u49 Z2932 49),Z6158,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3858,(R Z7000 u34 34),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u90 Z1262 90),(R Z4764 u112 112),Z7654,(R u90 Z1262 90)⟩,⟨Z2362,(R (R Z5397 u86 86) u106 106),Z2362,Z2362⟩,⟨Z3118,(R Z6411 u34 34),Z3118,Z3118⟩⟩,⟨⟨Z605,Z4130,(R (R Z7132 u34 34) u44 44),Z605⟩,⟨(R Z1470 u30 30),(R Z4959 u106 106),Z7813,(R Z1470 u30 30)⟩,⟨(R u113 Z2571 113),(R (R Z5734 u106 106) u112 112),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3259 127),Z6624,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3515,(R Z6788 u44 44),(R u65 Z70 65)⟩,⟨(R u15 Z763 15),(R Z4334 u102 102),(R Z7284 u44 44),(R u15 Z763 15)⟩,⟨Z1912,(R Z5160 u102 102),Z1912,Z1912⟩,⟨(R (R Z2802 u86 86) u102 102),Z6026,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z263,Z3708,Z6901,Z263⟩,⟨Z1032,(R (R Z4605 u102 102) u112 112),Z7466,Z1032⟩,⟨Z2225,(R (R Z5284 u84 84) u102 102),Z2225,Z2225⟩,⟨(R Z2989 u26 26),Z6203,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z452 65),Z3881,Z7026,(R u65 Z452 65)⟩,⟨(R u90 Z1329 90),(R (R Z4795 u86 86) u112 112),(R Z7735 u34 34),(R u90 Z1329 90)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5445 u102 102),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3162 127),Z6484,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4189 u84 84) u86 86),Z7151,(R u15 Z632 15)⟩,⟨(R u94 (R u90 Z1533 90) 94),(R Z5005 u106 106),(R Z7848 u44 44),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2623 113),(R (R Z5797 u102 102) u106 106),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3292 127),(R Z6684 u44 44),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3574,Z6826,(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4422,(R Z7322 u34 34),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2004 104),(R (R Z5193 u84 84) u86 86),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2847 127),(R Z6082 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3749,Z6923,(R u15 Z308 15)⟩,⟨Z1095,(R Z4668 u106 106),(R Z7589 u34 34),Z1095⟩,⟨Z2312,(R (R Z5320 u86 86) u106 106),Z2312,Z2312⟩,⟨(R u127 Z3050 127),Z6246,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4002,Z7045,(R Z507 u106 106)⟩,⟨Z1382,(R (R Z4885 u106 106) u112 112),(R (R Z7759 u34 34) u44 44),Z1382⟩,⟨(R u49 Z2510 49),(R Z5601 u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3209,(R Z6558 u34 34),Z3209,Z3209⟩⟩,⟨⟨(R Z692 u30 30),(R Z4232 u84 84),Z7185,(R Z692 u30 30)⟩,⟨Z1606,(R Z5051 u112 112),Z1606,Z1606⟩,⟨(R u36 Z2666 36),(R Z5824 u112 112),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3327,Z6715,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3432,(R Z6743 u44 44),(R u65 Z21 65)⟩,⟨(R u15 Z726 15),(R Z4271 u86 86),Z7234,(R u15 Z726 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5079 u86 86) u102 102),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2733 113),Z5955,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3642,Z6862,(R (R Z191 u84 84) u100 100)⟩,⟨Z938,(R Z4488 u106 106),Z7386,Z938⟩,⟨Z2104,(R Z5235 u84 84),Z2104,Z2104⟩,⟨(R u88 Z2898 88),Z6136,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3826,Z6973,(R (R Z378 u24 24) u40 40)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z4734 u84 84),Z7627,(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2350,(R (R Z5369 u86 86) u112 112),Z2350,Z2350⟩,⟨Z3106,(R Z6311 u34 34),Z3106,Z3106⟩⟩,⟨⟨(R Z587 u44 44),(R Z4086 u102 102),Z7104,(R Z587 u44 44)⟩,⟨(R u90 Z1423 90),(R Z4937 u86 86),Z7794,(R u90 Z1423 90)⟩,⟨(R u113 Z2539 113),(R Z5702 u112 112),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3247 63),Z6598,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3491,Z6763,(R u1 Z38 1)⟩,⟨(R u79 Z748 79),(R Z4303 u86 86),Z7263,(R u79 Z748 79)⟩,⟨(R (R (R u36 (R Z1840 u34 34) 36) u40 40) u44 44),(R Z5129 u102 102),(R (R (R u36 (R Z1840 u34 34) 36) u40 40) u44 44),(R (R (R u36 (R Z1840 u34 34) 36) u40 40) u44 44)⟩,⟨Z2771,Z5998,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z233 65),Z3679,Z6885,(R u65 Z233 65)⟩,⟨Z979,(R Z4539 u112 112),Z7433,Z979⟩,⟨(R (R Z2162 u34 34) u44 44),(R Z5260 u84 84),(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨(R u113 Z2947 113),Z6164,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3862,Z7006,(R u1 Z420 1)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z4773 u84 84),(R Z7662 u44 44),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2366,(R (R Z5402 u86 86) u106 106),Z2366,Z2366⟩,⟨Z3122,Z6436,Z3122,Z3122⟩⟩,⟨⟨Z609,Z4142,(R Z7136 u34 34),Z609⟩,⟨(R u94 Z1480 94),(R Z4982 u102 102),Z7817,(R u94 Z1480 94)⟩,⟨(R u113 Z2575 113),(R Z5743 u112 112),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3264,(R Z6655 u44 44),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3528,(R Z6808 u34 34),(R u1 Z89 1)⟩,⟨(R u15 Z767 15),(R Z4343 u106 106),Z7288,(R u15 Z767 15)⟩,⟨(R Z1922 u102 102),(R Z5164 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2806,Z6032,Z2806,Z2806⟩⟩,⟨⟨Z270,Z3719,(R Z6907 u34 34),Z270⟩,⟨Z1048,(R Z4620 u102 102),(R Z7480 u44 44),Z1048⟩,⟨Z2238,(R (R Z5296 u84 84) u106 106),Z2238,Z2238⟩,⟨(R u90 Z2995 90),Z6219,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z480 u26 26),Z3886,(R Z7030 u44 44),(R Z480 u26 26)⟩,⟨(R u90 Z1334 90),Z4827,(R Z7739 u34 34),(R u90 Z1334 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5457 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3166 127),(R Z6538 u34 34),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4194 u84 84),(R Z7165 u44 44),(R u79 Z647 79)⟩,⟨(R u94 Z1542 94),Z5011,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2634 113),(R (R Z5801 u102 102) u106 106),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3299 127),Z6692,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3579,(R Z6840 u34 34),(R u65 Z130 65)⟩,⟨Z864,(R Z4436 u102 102),(R Z7338 u44 44),Z864⟩,⟨(R u104 Z2010 104),(R (R (R Z5199 u84 84) u86 86) u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2859,Z6090,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z320 15),Z3760,Z6930,(R u15 Z320 15)⟩,⟨Z1129,Z4684,(R Z7594 u34 34),Z1129⟩,⟨Z2327,(R Z5341 u86 86),Z2327,Z2327⟩,⟨(R u127 Z3061 127),(R Z6256 u34 34),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4008,Z7050,(R u15 Z524 15)⟩,⟨Z1392,Z4910,(R Z7763 u34 34),Z1392⟩,⟨(R u49 Z2518 49),Z5607,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3215,(R Z6563 u34 34),Z3215,Z3215⟩⟩,⟨⟨(R Z697 u30 30),(R Z4241 u84 84),(R Z7192 u34 34),(R Z697 u30 30)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5055,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2684,(R Z5846 u106 106),Z2684,Z2684⟩,⟨Z3357,Z6722,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,Z6747,(R u65 Z25 65)⟩,⟨(R u15 Z731 15),(R Z4284 u86 86),(R Z7248 u34 34),(R u15 Z731 15)⟩,⟨(R u36 Z1773 36),(R Z5083 u86 86),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2744 113),Z5962,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3651,Z6873,(R u1 Z195 1)⟩,⟨Z960,Z4504,Z7395,Z960⟩,⟨Z2109,(R (R Z5240 u84 84) u106 106),Z2109,Z2109⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6140,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z390,Z3830,Z6980,Z390⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4744 u106 106),(R Z7643 u34 34),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2354,(R (R (R Z5383 u86 86) u102 102) u106 106),Z2354,Z2354⟩,⟨Z3110,(R Z6330 u44 44),Z3110,Z3110⟩⟩,⟨⟨(R Z591 u44 44),(R Z4106 u112 112),Z7110,(R Z591 u44 44)⟩,⟨Z1430,(R Z4944 u86 86),Z7805,Z1430⟩,⟨(R u49 Z2543 49),(R (R Z5718 u102 102) u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3251 127),(R Z6610 u44 44),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,(R Z6774 u44 44),(R u65 Z62 65)⟩,⟨(R u79 Z752 79),(R Z4310 u86 86),Z7268,(R u79 Z752 79)⟩,⟨Z1873,Z5143,Z1873,Z1873⟩,⟨Z2776,(R Z6010 u44 44),Z2776,Z2776⟩⟩,⟨⟨Z244,Z3684,Z6892,Z244⟩,⟨Z986,Z4546,(R Z7449 u34 34),Z986⟩,⟨(R Z2211 u44 44),(R Z5266 u84 84),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u113 Z2956 113),Z6172,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3868,(R Z7011 u44 44),(R u65 Z434 65)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z4781 u84 84),(R Z7678 u44 44),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2370,(R Z5411 u86 86),Z2370,Z2370⟩,⟨(R u63 Z3128 63),(R Z6454 u34 34),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z613,(R Z4164 u106 106),Z7142,Z613⟩,⟨Z1490,Z4989,Z7838,Z1490⟩,⟨Z2594,(R Z5749 u112 112),Z2594,Z2594⟩,⟨(R u63 Z3268 63),Z6664,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3540,Z6815,(R u1 Z100 1)⟩,⟨(R u79 Z789 79),(R Z4354 u112 112),Z7292,(R u79 Z789 79)⟩,⟨Z1934,Z5178,Z1934,Z1934⟩,⟨(R u63 Z2821 63),Z6056,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z284,Z3733,Z6913,Z284⟩,⟨(R Z1070 u86 86),(R Z4634 u112 112),Z7484,(R Z1070 u86 86)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R Z5309 u84 84) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨(R Z3012 u106 106),Z6224,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z485 u26 26),Z3980,Z7034,(R Z485 u26 26)⟩,⟨Z1364,(R Z4850 u102 102),(R Z7744 u34 34),Z1364⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5478 u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3188,(R Z6547 u34 34),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z658 79),(R Z4208 u84 84),Z7171,(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5026 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2647,(R Z5808 u102 102),Z2647,Z2647⟩,⟨Z3319,Z6704,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3591,(R Z6845 u34 34),(R u36 Z150 36)⟩,⟨(R Z886 u26 26),Z4450,(R Z7353 u34 34),(R Z886 u26 26)⟩,⟨(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),(R (R Z5203 u84 84) u86 86),(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112)⟩,⟨(R Z2881 u24 24),Z6099,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z340 79),Z3764,Z6937,(R u79 Z340 79)⟩,⟨(R Z1153 u24 24),(R Z4696 u112 112),Z7599,(R Z1153 u24 24)⟩,⟨Z2331,(R Z5349 u86 86),Z2331,Z2331⟩,⟨Z3071,Z6270,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z544 79),(R Z4036 u112 112),(R Z7058 u34 34),(R u79 Z544 79)⟩,⟨Z1400,Z4918,(R Z7767 u34 34),Z1400⟩,⟨(R u113 Z2527 113),(R Z5624 u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3220,(R Z6568 u34 34),Z3220,Z3220⟩⟩,⟨⟨(R u94 Z705 94),(R Z4246 u84 84),(R Z7197 u44 44),(R u94 Z705 94)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5060 u84 84),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z5850 u106 106),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3376,Z6727,Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3395,Z6732,(R u1 Z9 1)⟩,⟨(R u94 Z711 94),(R Z4256 u86 86),(R Z7222 u44 44),(R u94 Z711 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5070 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2705 49),(R Z5865 u112 112),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u36 Z160 36),Z3614,Z6852,(R u36 Z160 36)⟩,⟨Z917,Z4460,(R Z7359 u34 34),Z917⟩,⟨Z2083,(R Z5209 u84 84),Z2083,Z2083⟩,⟨Z2886,Z6112,Z2886,Z2886⟩⟩,⟨⟨Z353,Z3773,Z6944,Z353⟩,⟨(R u88 Z1161 88),(R Z4712 u112 112),Z7609,(R u88 Z1161 88)⟩,⟨Z2342,(R (R Z5359 u86 86) u112 112),Z2342,Z2342⟩,⟨(R Z3092 u44 44),Z6282,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4058 u86 86),(R Z7077 u44 44),(R u79 Z556 79)⟩,⟨Z1411,(R Z4926 u84 84),Z7784,Z1411⟩,⟨(R u113 Z2532 113),(R Z5648 u112 112),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3233 63),(R Z6582 u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3458,Z6755,(R u65 Z30 65)⟩,⟨(R u15 Z741 15),(R Z4292 u86 86),(R Z7254 u34 34),(R u15 Z741 15)⟩,⟨Z1809,(R Z5093 u102 102),Z1809,Z1809⟩,⟨Z2756,Z5972,Z2756,Z2756⟩⟩,⟨⟨(R u1 Z207 1),Z3665,Z6878,(R u1 Z207 1)⟩,⟨(R Z966 u84 84),Z4522,Z7422,(R Z966 u84 84)⟩,⟨(R Z2134 u106 106),(R Z5246 u84 84),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2926 49),(R Z6152 u44 44),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u88 Z396 88),Z3847,(R Z6997 u34 34),(R u88 Z396 88)⟩,⟨(R Z1256 u26 26),Z4757,(R Z7649 u34 34),(R Z1256 u26 26)⟩,⟨Z2359,(R (R Z5389 u86 86) u102 102),Z2359,Z2359⟩,⟨Z3115,Z6344,Z3115,Z3115⟩⟩,⟨⟨Z601,(R Z4126 u86 86),(R Z7128 u34 34),Z601⟩,⟨(R Z1445 u84 84),(R Z4950 u86 86),(R Z7810 u44 44),(R Z1445 u84 84)⟩,⟨(R u113 Z2568 113),(R Z5724 u102 102),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3256 127),Z6618,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3510,(R Z6783 u34 34),(R u65 Z67 65)⟩,⟨(R u15 Z760 15),Z4324,Z7281,(R u15 Z760 15)⟩,⟨Z1896,(R Z5157 u102 102),Z1896,Z1896⟩,⟨Z2790,Z6023,Z2790,Z2790⟩⟩,⟨⟨Z259,Z3703,Z6898,Z259⟩,⟨Z1023,(R (R Z4596 u102 102) u106 106),Z7462,Z1023⟩,⟨Z2219,(R (R (R Z5281 u84 84) u102 102) u112 112),Z2219,Z2219⟩,⟨Z2986,(R Z6196 u34 34),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z447 65),Z3878,Z7023,(R u65 Z447 65)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z4788 u86 86),Z7685,(R u94 (R u90 Z1325 90) 94)⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z5416 u86 86),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3152 127),(R Z6476 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z618,Z4180,Z7148,Z618⟩,⟨(R u94 Z1529 94),Z4999,(R Z7844 u44 44),(R u94 Z1529 94)⟩,⟨(R u49 Z2610 49),(R Z5791 u102 102),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3273 63),(R Z6680 u44 44),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3560,Z6823,(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4364,Z7304,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,(R Z5189 u112 112),Z1977,Z1977⟩,⟨(R u127 Z2840 127),Z6068,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3745,Z6919,(R (R Z298 u86 86) u102 102)⟩,⟨Z1082,(R Z4656 u106 106),(R Z7573 u44 44),Z1082⟩,⟨(R (R (R Z2294 u100 100) u106 106) u112 112),(R Z5315 u86 86),(R (R (R Z2294 u100 100) u106 106) u112 112),(R (R (R Z2294 u100 100) u106 106) u112 112)⟩,⟨(R u63 Z3037 63),Z6236,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u90 Z497 90),Z3992,Z7041,(R u90 Z497 90)⟩,⟨Z1376,(R (R Z4869 u102 102) u106 106),(R Z7755 u34 34),Z1376⟩,⟨(R Z2478 u40 40),(R Z5591 u106 106),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R Z3202 u30 30),(R Z6554 u34 34),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z676,(R Z4224 u84 84),Z7180,Z676⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5039 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u36 Z2657 36),(R Z5814 u102 102),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3324,Z6712,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3417,(R Z6738 u34 34),(R u1 Z18 1)⟩,⟨(R u94 Z716 94),(R Z4267 u86 86),(R Z7228 u34 34),(R u94 Z716 94)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z5075 u86 86),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u113 Z2727 113),(R Z5915 u34 34),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3618,(R Z6858 u44 44),(R Z188 u84 84)⟩,⟨Z926,Z4472,Z7368,Z926⟩,⟨Z2089,(R Z5219 u84 84),Z2089,Z2089⟩,⟨(R u88 Z2892 88),Z6133,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z375 u40 40),Z3813,(R Z6966 u44 44),(R Z375 u40 40)⟩,⟨(R u88 Z1217 88),Z4724,(R Z7624 u44 44),(R u88 Z1217 88)⟩,⟨Z2347,(R (R Z5366 u86 86) u106 106),Z2347,Z2347⟩,⟨Z3100,Z6292,Z3100,Z3100⟩⟩,⟨⟨Z567,Z4072,(R Z7097 u34 34),Z567⟩,⟨(R Z1415 u26 26),(R Z4934 u84 84),(R Z7790 u44 44),(R Z1415 u26 26)⟩,⟨(R u113 Z2536 113),(R Z5677 u102 102),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3238 63),Z6595,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z35,Z3467,Z6760,Z35⟩,⟨(R u79 Z745 79),(R (R Z4300 u86 86) u112 112),(R Z7260 u44 44),(R u79 Z745 79)⟩,⟨(R Z1815 u100 100),(R Z5118 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2767,(R Z5991 u34 34),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z226 65),Z3671,Z6882,(R u65 Z226 65)⟩,⟨Z973,Z4532,(R Z7429 u44 44),Z973⟩,⟨Z2146,(R Z5255 u84 84),Z2146,Z2146⟩,⟨(R u113 Z2940 113),Z6159,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z406,Z3859,Z7003,Z406⟩,⟨(R u90 Z1264 90),Z4766,(R Z7655 u44 44),(R u90 Z1264 90)⟩,⟨Z2363,(R (R (R Z5399 u86 86) u106 106) u112 112),Z2363,Z2363⟩,⟨Z3119,(R Z6412 u34 34),Z3119,Z3119⟩⟩,⟨⟨Z606,Z4132,(R Z7133 u34 34),Z606⟩,⟨(R Z1471 u30 30),(R Z4962 u112 112),Z7814,(R Z1471 u30 30)⟩,⟨(R u113 Z2572 113),(R Z5735 u106 106),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3260 127),Z6626,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3517,Z6790,(R u65 Z71 65)⟩,⟨(R u15 Z764 15),(R Z4336 u102 102),(R Z7285 u44 44),(R u15 Z764 15)⟩,⟨(R Z1918 u102 102),(R (R Z5161 u102 102) u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6027,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z267,Z3710,Z6902,Z267⟩,⟨Z1037,(R (R Z4608 u102 102) u112 112),Z7467,Z1037⟩,⟨Z2235,(R (R Z5292 u84 84) u106 106),Z2235,Z2235⟩,⟨(R Z2990 u26 26),Z6211,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z459,Z3882,(R Z7027 u44 44),Z459⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z4796 u86 86),(R (R Z7736 u34 34) u44 44),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R Z5447 u106 106),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3163 127),(R Z6534 u34 34),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4190 u84 84) u86 86),Z7160,(R u15 Z634 15)⟩,⟨(R u94 Z1536 94),(R Z5008 u112 112),Z7849,(R u94 Z1536 94)⟩,⟨(R u113 Z2624 113),(R (R (R Z5798 u102 102) u106 106) u112 112),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3294 127),(R Z6686 u44 44),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3575,Z6827,(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4424,Z7330,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2006 104),(R (R Z5195 u84 84) u86 86),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2849 127),(R Z6083 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3756,Z6926,(R u15 Z309 15)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z4672 u106 106),(R Z7591 u34 34),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2318,(R (R Z5323 u86 86) u112 112),Z2318,Z2318⟩,⟨(R u127 Z3051 127),Z6248,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z512,Z4004,Z7047,Z512⟩,⟨Z1388,(R Z4899 u112 112),(R (R Z7760 u34 34) u44 44),Z1388⟩,⟨(R u49 Z2511 49),(R Z5604 u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u94 Z3210 94),(R Z6559 u34 34),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4236 u84 84),Z7186,(R Z694 u30 30)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5052 u112 112),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u36 Z2667 36),Z5837,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3351,Z6716,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3433,Z6744,(R u65 Z22 65)⟩,⟨(R u15 Z727 15),(R Z4272 u86 86),Z7235,(R u15 Z727 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5080 u86 86),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2738 113),Z5958,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3644,Z6870,(R (R Z192 u84 84) u100 100)⟩,⟨Z939,Z4492,(R Z7389 u44 44),Z939⟩,⟨Z2105,(R Z5236 u84 84),Z2105,Z2105⟩,⟨(R u88 Z2900 88),Z6137,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3827,Z6976,(R (R Z379 u24 24) u40 40)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z4735 u86 86),Z7630,(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2351,(R Z5370 u86 86),Z2351,Z2351⟩,⟨Z3107,(R Z6312 u34 34),Z3107,Z3107⟩⟩,⟨⟨(R Z588 u44 44),Z4092,Z7105,(R Z588 u44 44)⟩,⟨(R u90 Z1424 90),(R Z4939 u86 86),Z7795,(R u90 Z1424 90)⟩,⟨(R u113 Z2540 113),(R Z5704 u112 112),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3248 127),Z6599,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3493,Z6764,(R u1 Z40 1)⟩,⟨(R u79 Z749 79),(R Z4304 u86 86),Z7264,(R u79 Z749 79)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R Z5134 u112 112),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨Z2773,Z5999,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z237 65),Z3680,Z6886,(R u65 Z237 65)⟩,⟨Z980,(R Z4540 u112 112),(R Z7444 u34 34),Z980⟩,⟨Z2189,(R (R Z5261 u84 84) u106 106),Z2189,Z2189⟩,⟨(R u113 Z2952 113),Z6166,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3863,Z7007,(R u1 Z421 1)⟩,⟨(R u90 Z1316 90),(R (R Z4775 u84 84) u102 102),Z7664,(R u90 Z1316 90)⟩,⟨Z2367,(R (R Z5404 u86 86) u112 112),Z2367,Z2367⟩,⟨Z3123,Z6440,Z3123,Z3123⟩⟩,⟨⟨Z610,Z4144,Z7137,Z610⟩,⟨(R u94 Z1481 94),(R Z4984 u106 106),(R Z7833 u44 44),(R u94 Z1481 94)⟩,⟨(R u113 Z2576 113),Z5744,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3265 63),(R Z6656 u44 44),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3536,Z6810,(R u1 Z90 1)⟩,⟨(R u15 Z768 15),Z4346,Z7289,(R u15 Z768 15)⟩,⟨Z1923,(R Z5173 u106 106),Z1923,Z1923⟩,⟨(R u63 Z2814 63),Z6035,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z272,Z3721,Z6908,Z272⟩,⟨Z1063,(R Z4624 u106 106),(R Z7481 u44 44),Z1063⟩,⟨Z2240,(R (R Z5297 u84 84) u106 106),Z2240,Z2240⟩,⟨Z3002,Z6220,Z3002,Z3002⟩⟩,⟨⟨(R Z482 u26 26),(R Z3906 u84 84),Z7031,(R Z482 u26 26)⟩,⟨(R u90 Z1338 90),(R Z4834 u112 112),(R Z7740 u34 34),(R u90 Z1338 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5460 u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3175,(R Z6539 u34 34),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z648 79),(R Z4196 u84 84),Z7167,(R u79 Z648 79)⟩,⟨(R u94 (R u90 Z1545 90) 94),(R (R Z5022 u102 102) u106 106),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2635 113),(R Z5802 u102 102),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R Z3316 u112 112),Z6696,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨Z139,Z3582,(R Z6842 u34 34),Z139⟩,⟨Z876,Z4438,Z7339,Z876⟩,⟨Z2029,(R (R Z5200 u84 84) u86 86),Z2029,Z2029⟩,⟨Z2860,Z6091,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z331 79),Z3761,Z6931,(R u79 Z331 79)⟩,⟨Z1141,Z4688,(R Z7595 u34 34),Z1141⟩,⟨Z2328,(R (R Z5343 u86 86) u102 102),Z2328,Z2328⟩,⟨(R u127 Z3062 127),Z6258,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4024 u106 106),Z7051,(R u15 Z531 15)⟩,⟨Z1393,(R Z4912 u102 102),(R Z7764 u34 34),Z1393⟩,⟨(R u49 Z2524 49),(R (R Z5618 u102 102) u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u94 Z3216 94),(R Z6564 u34 34),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z702,(R Z4242 u84 84),Z7193,Z702⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5056,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R Z2694 u100 100),(R (R Z5847 u106 106) u112 112),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3372,Z6723,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3451,Z6748,(R u65 Z26 65)⟩,⟨(R u15 Z732 15),(R (R Z4286 u86 86) u106 106),(R Z7249 u34 34),(R u15 Z732 15)⟩,⟨(R u36 Z1774 36),(R (R Z5084 u86 86) u112 112),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2745 113),Z5963,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3654,(R Z6874 u44 44),(R u1 Z199 1)⟩,⟨Z961,Z4508,Z7396,Z961⟩,⟨Z2121,(R Z5241 u84 84),Z2121,Z2121⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6147,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u88 Z391 88),Z3831,Z6981,(R u88 Z391 88)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z4747 u112 112),(R Z7644 u34 34),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2355,(R (R Z5384 u86 86) u102 102),Z2355,Z2355⟩,⟨Z3111,(R Z6332 u44 44),Z3111,Z3111⟩⟩,⟨⟨Z593,(R Z4108 u112 112),Z7112,Z593⟩,⟨(R u90 Z1432 90),(R (R Z4945 u86 86) u106 106),Z7806,(R u90 Z1432 90)⟩,⟨(R u49 Z2545 49),(R Z5719 u102 102),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3252 127),(R Z6611 u44 44),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3500,Z6775,(R u65 Z63 65)⟩,⟨(R u79 Z753 79),(R Z4312 u86 86),Z7269,(R u79 Z753 79)⟩,⟨Z1874,(R Z5144 u112 112),Z1874,Z1874⟩,⟨Z2777,(R Z6012 u44 44),Z2777,Z2777⟩⟩,⟨⟨Z247,Z3686,Z6893,Z247⟩,⟨Z990,Z4548,(R Z7450 u34 34),Z990⟩,⟨(R Z2212 u44 44),(R Z5267 u84 84),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2958 113),Z6186,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3873,Z7013,(R u65 Z437 65)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z4782 u84 84),(R Z7679 u44 44),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2371,(R (R Z5412 u86 86) u112 112),Z2371,Z2371⟩,⟨(R u63 Z3137 63),(R Z6455 u34 34),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z614,Z4168,Z7143,Z614⟩,⟨Z1491,Z4990,Z7840,Z1491⟩,⟨(R u49 Z2595 49),Z5750,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3269 63),Z6667,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3542,Z6817,(R u1 Z101 1)⟩,⟨(R u79 Z790 79),(R Z4356 u112 112),Z7295,(R u79 Z790 79)⟩,⟨Z1944,(R Z5179 u112 112),Z1944,Z1944⟩,⟨(R u63 Z2824 63),(R Z6062 u34 34),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z294 u86 86),Z3735,Z6914,(R Z294 u86 86)⟩,⟨(R Z1071 u86 86),(R Z4636 u112 112),Z7486,(R Z1071 u86 86)⟩,⟨(R (R (R Z2290 u100 100) u106 106) u112 112),(R Z5310 u84 84),(R (R (R Z2290 u100 100) u106 106) u112 112),(R (R (R Z2290 u100 100) u106 106) u112 112)⟩,⟨Z3018,Z6225,Z3018,Z3018⟩⟩,⟨⟨Z486,(R Z3982 u84 84),Z7035,Z486⟩,⟨Z1366,Z4854,(R Z7745 u34 34),Z1366⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5480 u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3194,(R Z6548 u34 34),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z659 79),(R Z4210 u84 84),Z7172,(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5027 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2652,(R Z5810 u102 102),Z2652,Z2652⟩,⟨Z3320,Z6707,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3593,(R Z6846 u34 34),(R u36 Z154 36)⟩,⟨Z887,Z4452,(R Z7354 u34 34),Z887⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R (R (R Z5204 u84 84) u86 86) u112 112),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6103,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z341 79),Z3765,Z6938,(R u79 Z341 79)⟩,⟨(R Z1154 u24 24),Z4700,Z7601,(R Z1154 u24 24)⟩,⟨Z2338,(R Z5350 u86 86),Z2338,Z2338⟩,⟨Z3073,Z6272,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z545 79),Z4040,Z7065,(R u79 Z545 79)⟩,⟨Z1401,Z4920,(R Z7768 u34 34),Z1401⟩,⟨(R u113 Z2528 113),(R Z5628 u112 112),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u94 Z3221 94),Z6571,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4250 u84 84),Z7198,(R u94 Z707 94)⟩,⟨Z1659,(R Z5062 u84 84),Z1659,Z1659⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z5851 u106 106),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3378,Z6728,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3397,Z6733,(R u1 Z12 1)⟩,⟨(R u94 Z713 94),(R Z4262 u86 86),Z7223,(R u94 Z713 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5071 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2706 49),(R Z5869 u112 112),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u36 Z161 36),Z3615,Z6854,(R u36 Z161 36)⟩,⟨Z922,Z4462,(R Z7360 u34 34),Z922⟩,⟨Z2084,(R Z5210 u84 84),Z2084,Z2084⟩,⟨(R u104 Z2888 104),(R Z6130 u34 34),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z354,Z3774,Z6945,Z354⟩,⟨(R u88 Z1162 88),(R Z4716 u112 112),Z7611,(R u88 Z1162 88)⟩,⟨Z2343,(R Z5360 u86 86),Z2343,Z2343⟩,⟨(R Z3094 u44 44),Z6286,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4060 u86 86),Z7079,(R u79 Z557 79)⟩,⟨Z1412,(R (R Z4928 u84 84) u102 102),Z7785,Z1412⟩,⟨(R u113 Z2533 113),(R Z5654 u102 102),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3234 63),(R Z6584 u44 44),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3460,Z6756,(R u65 Z31 65)⟩,⟨(R u79 Z742 79),(R Z4294 u86 86),(R Z7255 u34 34),(R u79 Z742 79)⟩,⟨(R Z1812 u100 100),(R Z5095 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2761,Z5978,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z213 1),Z3666,Z6879,(R u1 Z213 1)⟩,⟨(R Z967 u84 84),Z4524,(R Z7424 u34 34),(R Z967 u84 84)⟩,⟨Z2135,(R Z5247 u84 84),Z2135,Z2135⟩,⟨(R u49 Z2927 49),Z6156,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u104 Z397 104),Z3848,(R Z6998 u34 34),(R u104 Z397 104)⟩,⟨(R Z1259 u26 26),(R Z4759 u102 102),(R Z7650 u34 34),(R Z1259 u26 26)⟩,⟨Z2360,(R (R Z5393 u86 86) u112 112),Z2360,Z2360⟩,⟨Z3116,Z6348,Z3116,Z3116⟩⟩,⟨⟨Z602,(R Z4127 u86 86),(R Z7129 u34 34),Z602⟩,⟨Z1447,(R Z4951 u86 86),(R Z7811 u44 44),Z1447⟩,⟨(R u113 Z2569 113),(R Z5728 u112 112),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3257 127),Z6619,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3512,Z6784,(R u65 Z68 65)⟩,⟨(R u15 Z761 15),Z4326,Z7282,(R u15 Z761 15)⟩,⟨Z1897,(R (R Z5158 u102 102) u106 106),Z1897,Z1897⟩,⟨(R Z2800 u102 102),Z6024,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z261,Z3704,Z6899,Z261⟩,⟨Z1025,(R Z4600 u102 102),(R Z7463 u44 44),Z1025⟩,⟨Z2223,(R (R Z5282 u84 84) u102 102),Z2223,Z2223⟩,⟨(R Z2987 u26 26),Z6199,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z449 65),Z3879,Z7024,(R u65 Z449 65)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z4790 u86 86) u102 102),Z7686,(R u94 (R u90 Z1326 90) 94)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z5417 u86 86),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3153 127),Z6480,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4184,Z7149,(R u15 Z621 15)⟩,⟨(R u94 Z1530 94),Z5001,(R Z7846 u44 44),(R u94 Z1530 94)⟩,⟨(R u113 Z2621 113),(R (R Z5792 u102 102) u112 112),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3274 63),(R Z6682 u44 44),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3561,(R Z6824 u44 44),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4366,Z7305,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2001 u40 40),Z5190,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2841 127),Z6072,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3746,Z6920,(R (R Z299 u86 86) u102 102)⟩,⟨Z1083,(R (R Z4660 u106 106) u112 112),Z7577,Z1083⟩,⟨Z2295,(R Z5316 u86 86),Z2295,Z2295⟩,⟨(R u127 Z3045 127),Z6242,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u90 Z499 90),Z3998,(R Z7043 u34 34),(R u90 Z499 90)⟩,⟨Z1377,(R (R Z4872 u102 102) u112 112),(R Z7756 u34 34),Z1377⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5594 u112 112),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R Z3203 u30 30),(R Z6555 u34 34),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z682,(R (R Z4226 u84 84) u106 106),(R Z7183 u44 44),Z682⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5041 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u36 Z2664 36),(R Z5815 u102 102),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3325,Z6713,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3418,Z6739,(R u65 Z19 65)⟩,⟨(R u94 Z717 94),(R Z4268 u86 86),Z7229,(R u94 Z717 94)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z5076 u86 86),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u113 Z2731 113),Z5918,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3619,Z6860,(R Z189 u100 100)⟩,⟨Z934,(R Z4480 u102 102),Z7374,Z934⟩,⟨Z2096,(R Z5220 u84 84),Z2096,Z2096⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6134,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3817,Z6970,(R (R Z376 u24 24) u40 40)⟩,⟨(R u88 Z1218 88),Z4728,(R Z7625 u44 44),(R u88 Z1218 88)⟩,⟨Z2348,(R Z5367 u86 86),Z2348,Z2348⟩,⟨Z3101,Z6304,Z3101,Z3101⟩⟩,⟨⟨Z579,Z4074,Z7098,Z579⟩,⟨(R Z1420 u26 26),(R Z4935 u84 84),Z7791,(R Z1420 u26 26)⟩,⟨(R u113 Z2537 113),(R Z5683 u112 112),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3241 63),Z6596,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3488,Z6761,(R u1 Z36 1)⟩,⟨(R u79 Z746 79),(R Z4301 u86 86),Z7261,(R u79 Z746 79)⟩,⟨Z1817,(R Z5123 u112 112),Z1817,Z1817⟩,⟨Z2768,(R Z5992 u34 34),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z227 65),Z3672,Z6883,(R u65 Z227 65)⟩,⟨Z974,Z4536,Z7431,Z974⟩,⟨Z2155,(R Z5256 u84 84),Z2155,Z2155⟩,⟨(R u113 Z2943 113),Z6160,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3860,(R Z7004 u44 44),(R u1 Z414 1)⟩,⟨(R u90 Z1265 90),(R (R Z4768 u84 84) u86 86),Z7656,(R u90 Z1265 90)⟩,⟨Z2364,(R (R Z5400 u86 86) u106 106),Z2364,Z2364⟩,⟨Z3120,Z6416,Z3120,Z3120⟩⟩,⟨⟨Z607,Z4138,(R Z7134 u34 34),Z607⟩,⟨(R u94 Z1478 94),Z4965,Z7815,(R u94 Z1478 94)⟩,⟨(R u113 Z2573 113),(R Z5736 u106 106),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3261 127),Z6627,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z87,Z3524,Z6791,Z87⟩,⟨(R u15 Z765 15),Z4340,(R Z7286 u44 44),(R u15 Z765 15)⟩,⟨(R Z1919 u102 102),(R Z5162 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6028,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z268,Z3716,Z6904,Z268⟩,⟨Z1038,(R Z4612 u102 102),Z7476,Z1038⟩,⟨Z2236,(R (R (R Z5294 u84 84) u106 106) u112 112),Z2236,Z2236⟩,⟨(R Z2991 u26 26),(R Z6214 u44 44),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z460,Z3883,(R Z7028 u44 44),Z460⟩,⟨(R u94 (R u90 Z1332 90) 94),(R Z4797 u86 86),(R Z7737 u34 34),(R u94 (R u90 Z1332 90) 94)⟩,⟨Z2401,(R Z5450 u112 112),Z2401,Z2401⟩,⟨(R u127 Z3164 127),(R Z6535 u34 34),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4191 u84 84) u86 86),Z7161,(R u79 Z645 79)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z5009,Z7851,(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u113 Z2632 113),(R (R Z5799 u102 102) u106 106),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3295 127),(R Z6688 u44 44),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3577,Z6828,(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4426,Z7331,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2007 104),(R (R Z5196 u84 84) u86 86),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2850 127),(R Z6084 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3758,(R Z6927 u44 44),(R u15 Z314 15)⟩,⟨(R (R Z1100 u24 24) u30 30),Z4676,(R (R Z7592 u34 34) u44 44),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2319,(R Z5326 u86 86),Z2319,Z2319⟩,⟨(R u127 Z3056 127),(R Z6254 u34 34),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4006,(R Z7048 u44 44),(R u15 Z518 15)⟩,⟨Z1389,(R Z4904 u84 84),(R (R Z7761 u34 34) u44 44),Z1389⟩,⟨(R u49 Z2514 49),Z5605,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u94 Z3212 94),(R Z6560 u34 34),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4238 u84 84) u112 112),Z7187,(R Z695 u30 30)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5053 u112 112),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2669,(R (R Z5839 u106 106) u112 112),Z2669,Z2669⟩,⟨Z3352,Z6719,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3434,Z6745,(R u65 Z23 65)⟩,⟨(R u15 Z728 15),(R (R Z4278 u86 86) u102 102),Z7236,(R u15 Z728 15)⟩,⟨Z1765,(R (R Z5081 u86 86) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2739 113),Z5959,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3645,Z6871,(R (R Z193 u84 84) u100 100)⟩,⟨Z940,Z4496,(R Z7390 u44 44),Z940⟩,⟨Z2107,(R (R Z5238 u84 84) u102 102),Z2107,Z2107⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6138,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u88 Z382 88),Z3828,(R Z6977 u44 44),(R u88 Z382 88)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4740,Z7631,(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2352,(R Z5371 u86 86),Z2352,Z2352⟩,⟨Z3108,Z6316,Z3108,Z3108⟩⟩,⟨⟨(R Z589 u44 44),Z4098,(R Z7108 u34 34),(R Z589 u44 44)⟩,⟨Z1426,(R Z4941 u86 86),Z7796,Z1426⟩,⟨Z2541,Z5706,Z2541,Z2541⟩,⟨(R u127 Z3249 127),Z6600,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,Z6767,(R u1 Z41 1)⟩,⟨(R u79 Z750 79),(R Z4306 u86 86),Z7266,(R u79 Z750 79)⟩,⟨(R (R (R u36 (R Z1844 u34 34) 36) u40 40) u44 44),(R Z5139 u102 102),(R (R (R u36 (R Z1844 u34 34) 36) u40 40) u44 44),(R (R (R u36 (R Z1844 u34 34) 36) u40 40) u44 44)⟩,⟨Z2774,Z6007,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z238 65),Z3682,Z6889,(R u65 Z238 65)⟩,⟨Z984,Z4542,(R Z7445 u34 34),Z984⟩,⟨Z2203,(R (R Z5264 u84 84) u112 112),Z2203,Z2203⟩,⟨(R u113 Z2953 113),Z6168,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3864,Z7008,(R u1 Z424 1)⟩,⟨(R u90 Z1318 90),(R (R Z4777 u84 84) u106 106),(R Z7673 u44 44),(R u90 Z1318 90)⟩,⟨Z2368,(R Z5407 u86 86),Z2368,Z2368⟩,⟨Z3124,Z6446,Z3124,Z3124⟩⟩,⟨⟨Z611,Z4148,(R Z7140 u44 44),Z611⟩,⟨(R u94 Z1482 94),(R Z4987 u112 112),(R Z7835 u44 44),(R u94 Z1482 94)⟩,⟨(R u113 Z2577 113),(R Z5747 u112 112),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u63 Z3266 63),Z6660,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3538,Z6812,(R u1 Z91 1)⟩,⟨(R u79 Z785 79),Z4348,Z7290,(R u79 Z785 79)⟩,⟨Z1932,(R (R Z5174 u106 106) u112 112),Z1932,Z1932⟩,⟨(R u63 Z2815 63),Z6038,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z273,Z3722,Z6911,Z273⟩,⟨Z1064,Z4628,(R Z7482 u44 44),Z1064⟩,⟨Z2241,(R (R Z5307 u84 84) u112 112),Z2241,Z2241⟩,⟨(R u90 Z3004 90),Z6222,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z483 u26 26),Z3915,Z7032,(R Z483 u26 26)⟩,⟨Z1341,Z4836,(R Z7742 u34 34),Z1341⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5475 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3177,(R Z6540 u34 34),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z656 79),(R Z4202 u84 84),Z7168,(R u79 Z656 79)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5023 u102 102),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2636 113),(R (R Z5803 u102 102) u112 112),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3317,Z6700,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3585,(R (R Z6843 u34 34) u44 44),Z141⟩,⟨Z877,Z4440,Z7340,Z877⟩,⟨(R u104 Z2066 104),(R (R (R Z5201 u84 84) u86 86) u106 106),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2870,Z6092,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z334 79),Z3762,Z6934,(R u79 Z334 79)⟩,⟨(R Z1150 u24 24),Z4692,(R Z7596 u34 34),(R Z1150 u24 24)⟩,⟨Z2329,(R (R Z5345 u86 86) u106 106),Z2329,Z2329⟩,⟨(R u127 Z3063 127),Z6260,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4032,Z7052,(R u79 Z539 79)⟩,⟨Z1394,(R Z4914 u106 106),(R Z7765 u34 34),Z1394⟩,⟨(R u113 Z2525 113),(R (R Z5621 u102 102) u112 112),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u94 Z3218 94),(R Z6566 u34 34),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4243 u84 84),Z7194,(R u94 Z703 94)⟩,⟨(R u94 Z1645 94),(R (R Z5057 u84 84) u86 86),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R Z2695 u84 84),(R (R Z5848 u106 106) u112 112),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3373,Z6725,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3452,Z6749,(R u65 Z27 65)⟩,⟨(R u15 Z735 15),(R (R Z4287 u86 86) u106 106),(R Z7251 u34 34),(R u15 Z735 15)⟩,⟨Z1783,(R Z5085 u86 86),Z1783,Z1783⟩,⟨Z2750,Z5964,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z200 1),Z3658,(R Z6875 u44 44),(R u1 Z200 1)⟩,⟨Z963,Z4512,Z7397,Z963⟩,⟨(R Z2130 u106 106),(R (R Z5243 u84 84) u112 112),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2912,Z6148,Z2912,Z2912⟩⟩,⟨⟨(R u104 Z392 104),Z3832,(R Z6992 u34 34),(R u104 Z392 104)⟩,⟨Z1235,Z4749,(R Z7646 u34 34),Z1235⟩,⟨Z2356,(R (R (R Z5386 u86 86) u102 102) u112 112),Z2356,Z2356⟩,⟨Z3112,Z6336,Z3112,Z3112⟩⟩,⟨⟨Z595,Z4112,Z7114,Z595⟩,⟨(R u90 Z1433 90),(R Z4946 u86 86),Z7807,(R u90 Z1433 90)⟩,⟨(R u49 Z2546 49),(R (R Z5721 u102 102) u112 112),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3253 127),(R Z6612 u44 44),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3503,Z6776,(R u65 Z64 65)⟩,⟨(R u79 Z754 79),Z4318,Z7271,(R u79 Z754 79)⟩,⟨Z1892,Z5145,Z1892,Z1892⟩,⟨Z2778,Z6015,Z2778,Z2778⟩⟩,⟨⟨Z250,Z3697,Z6895,Z250⟩,⟨(R Z991 u24 24),Z4552,(R Z7451 u34 34),(R Z991 u24 24)⟩,⟨(R Z2214 u44 44),(R (R Z5277 u84 84) u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2965,Z6188,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z440 65),Z3874,Z7014,(R u65 Z440 65)⟩,⟨(R u90 Z1322 90),(R Z4783 u84 84),(R Z7680 u44 44),(R u90 Z1322 90)⟩,⟨Z2372,(R (R Z5413 u86 86) u112 112),Z2372,Z2372⟩,⟨(R u63 Z3139 63),(R Z6456 u34 34),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z615,Z4172,Z7144,Z615⟩,⟨Z1493,(R Z4993 u102 102),Z7841,Z1493⟩,⟨(R u49 Z2596 49),Z5751,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3270 63),(R Z6674 u44 44),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3553,(R Z6819 u34 34),(R u1 Z103 1)⟩,⟨(R u79 Z792 79),Z4358,(R Z7297 u34 34),(R u79 Z792 79)⟩,⟨(R (R Z1945 u34 34) u40 40),(R Z5183 u112 112),(R (R Z1945 u34 34) u40 40),(R (R Z1945 u34 34) u40 40)⟩,⟨(R u63 Z2826 63),(R Z6063 u34 34),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z295 u102 102),Z3738,Z6915,(R Z295 u102 102)⟩,⟨(R Z1072 u86 86),Z4640,Z7487,(R Z1072 u86 86)⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z5311 u84 84),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u63 Z3024 63),Z6227,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u90 Z488 90),(R Z3984 u84 84),Z7036,(R u90 Z488 90)⟩,⟨Z1367,(R Z4855 u112 112),(R Z7746 u34 34),Z1367⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z5490 u106 106) u112 112),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R Z3199 u30 30),(R (R Z6550 u34 34) u44 44),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4211 u84 84),Z7173,(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5028 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u36 Z2653 36),(R (R Z5811 u102 102) u112 112),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3321,Z6708,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3595,(R Z6847 u34 34),(R u36 Z157 36)⟩,⟨(R Z888 u26 26),(R Z4454 u112 112),(R Z7356 u34 34),(R Z888 u26 26)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R Z5205 u84 84) u86 86),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6104,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z343 79),Z3767,(R Z6941 u44 44),(R u79 Z343 79)⟩,⟨(R u88 Z1156 88),Z4704,Z7604,(R u88 Z1156 88)⟩,⟨Z2339,(R Z5351 u86 86),Z2339,Z2339⟩,⟨Z3082,(R Z6274 u44 44),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z550 79),Z4044,Z7066,(R u79 Z550 79)⟩,⟨Z1402,(R (R Z4921 u84 84) u86 86),Z7770,Z1402⟩,⟨(R u113 Z2529 113),(R Z5636 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u94 Z3222 94),Z6572,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z708,(R Z4252 u84 84),Z7199,Z708⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5064 u84 84) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z5853 u112 112),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3380,Z6729,Z3380,Z3380⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36350 ok36350)
