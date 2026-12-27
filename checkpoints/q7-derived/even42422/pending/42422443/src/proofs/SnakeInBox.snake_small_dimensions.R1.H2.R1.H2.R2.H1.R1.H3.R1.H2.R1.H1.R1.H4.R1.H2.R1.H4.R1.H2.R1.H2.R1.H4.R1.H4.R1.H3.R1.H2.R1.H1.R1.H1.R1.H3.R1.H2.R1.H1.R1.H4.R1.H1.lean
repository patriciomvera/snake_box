import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s38692 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 57349) (lf 57349)) (node (lf 8486322021408760414342) (lf 1117009268907638868) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132458688525) (lf 8855364991469339918380) (lf 51132458688525) (lf 51132458688525)) (node (lf 110016382146554406048989228) (lf 127555295051826) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13624369291) (lf 3375473) (lf 13624369291) (lf 13624369291)) (node (lf 1071952929991475342) (lf 981890277923356688) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 133605361344659) (lf 119852807847988) (lf 133605361344659) (lf 133605361344659)) (node (lf 9224480056519836713138) (lf 120958225186866) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108525670533) (lf 85767007526940) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288719529) (lf 7084387479601361141788) (lf 106115288719529) (lf 106115288719529)) (node (lf 12765561280206010400794) (lf 1117024657037197388) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16846119099) (lf 9003001997752602951730) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719763613) (lf 105564055535668) (lf 121508719763613) (lf 121508719763613)) (node (lf 140750441906360) (lf 864783492532666408) (lf 140750441906360) (lf 140750441906360)) (node (lf 15906676933) (lf 8707800028486463782924) (lf 15906676933) (lf 15906676933)) (lf 3326217))) (node (node (node (lf 1597575) (lf 3391821) (lf 1597575) (lf 1597575)) (node (lf 32438747504683) (lf 774711497837576208) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695823) (lf 1116988373152989230) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 111063828348996) (lf 7584210991) (lf 7584210991))) (node (node (lf 94567463469188) (lf 3416479) (lf 94567463469188) (lf 94567463469188)) (node (lf 64325255864371) (lf 1117010363385823248) (lf 64325255864371) (lf 64325255864371)) (node (lf 6241820741) (lf 8855301946572114755638) (lf 6241820741) (lf 6241820741)) (node (lf 1117027414004498644) (lf 114361826410556) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 101165808402580) (lf 774711499381112872) (lf 101165808402580) (lf 101165808402580)) (node (lf 67623924949035) (lf 1080949679992700956) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398294605) (lf 103363488743436) (lf 51133398294605) (lf 51133398294605)) (node (lf 15906611389) (lf 7748515319844572790844) (lf 15906611389) (lf 15906611389))) (node (node (lf 1288047087359016974) (lf 963877534855512118) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 97926681115943859833552900) (lf 8855392010868080934952) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 107762072190996) (lf 15503777959) (lf 15503777959)) (lf 3473693))) (node (node (node (lf 13221666949) (lf 3178841) (lf 13221666949) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 927836086473162768) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1071971074416656582) (lf 963865983540887598) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 13577380161132323242064) (lf 127557308317776) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5435957263) (lf 107214597963792) (lf 5435957263) (lf 5435957263)) (node (lf 65424633258023) (lf 6715389547731715719196) (lf 65424633258023) (lf 65424633258023)) (node (lf 134705007206597) (lf 1116994970222952506) (lf 134705007206597) (lf 134705007206597)) (node (lf 2039929) (lf 134153707094086) (lf 2039929) (lf 2039929))) (node (node (lf 14698127515) (lf 94568939159596) (lf 14698127515) (lf 14698127515)) (node (lf 1548349) (lf 7822194198753371848744) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 108861046964236) (lf 876647) (lf 876647)) (node (lf 2056439) (lf 8117504248913009967172) (lf 2056439) (lf 2056439))) (node (node (lf 12953329821) (lf 105558217089088) (lf 12953329821) (lf 12953329821)) (node (lf 15637995717) (lf 864785690750517292) (lf 15637995717) (lf 15637995717)) (node (lf 136905372803301) (lf 97867675353126) (lf 136905372803301) (lf 136905372803301)) (lf 3244331))) (node (node (node (lf 145136608657412) (lf 3539297) (lf 145136608657412) (lf 145136608657412)) (node (lf 129753983303820) (lf 113254932578320) (lf 129753983303820) (lf 129753983303820)) (node (lf 12396716465226540220432) (lf 1116992771199516724) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1990771) (lf 114360350015526) (lf 1990771) (lf 1990771))) (node (node (lf 14161436819) (lf 131954482479120) (lf 14161436819) (lf 14161436819)) (node (lf 1107986675685277862) (lf 7895990175650529263644) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 135804116164759) (lf 8855401031261475225664) (lf 135804116164759) (lf 135804116164759)) (node (lf 1121531563521933496) (lf 129757942218856) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 85837127537679366701088780) (lf 878307492130979886) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12685107373) (lf 92364077432872) (lf 12685107373) (lf 12685107373)) (node (lf 1925283) (lf 7748479264659274694668) (lf 1925283) (lf 1925283)) (node (lf 17248952513) (lf 8707854109065387671632) (lf 17248952513) (lf 17248952513))) (node (node (lf 56628540137479) (lf 113262784528460) (lf 56628540137479) (lf 56628540137479)) (node (lf 99740291233317385788735498) (lf 8043618180232095678508) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255266891) (lf 1622086) (lf 8255266891) (lf 8255266891)) (lf 3359035)))) (node (node (node (node (lf 90119) (lf 3211591) (lf 90119) (lf 90119)) (node (lf 57728185999399) (lf 1080983768276009050) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535388872717) (lf 8855392013067104190508) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177963) (lf 114361557975096) (lf 16175177963) (lf 16175177963))) (node (node (lf 15944059559947) (lf 3506545) (lf 15944059559947) (lf 15944059559947)) (node (lf 63225878437907) (lf 116553870311440) (lf 63225878437907) (lf 63225878437907)) (node (lf 8929206032956583854226) (lf 1080977167783411764) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 66528305913909) (lf 107764488110136) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5838921751) (lf 927831143905607708) (lf 5838921751) (lf 5838921751)) (node (lf 136901614297257) (lf 9150422815860589019164) (lf 136901614297257) (lf 136901614297257)) (node (lf 121510733439131) (lf 9150548944137946316878) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846266589) (lf 7453367412465659838520) (lf 16846266589) (lf 16846266589))) (node (node (lf 121508719730829) (lf 116553870237748) (lf 121508719730829) (lf 121508719730829)) (node (lf 581699) (lf 8043645199630836695080) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 9003074034455920082956) (lf 7047274567) (lf 7047274567)) (lf 3375377))) (node (node (node (lf 1335443) (lf 3408207) (lf 1335443) (lf 1335443)) (node (lf 90068884532266470469812234) (lf 864783491727163408) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12322785372643846045710) (lf 837765193303277614) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16175194319) (lf 127556503011396) (lf 16175194319) (lf 16175194319))) (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (node (lf 33538930286613) (lf 756690502795198492) (lf 33538930286613) (lf 33538930286613)) (node (lf 5704818709) (lf 8043735279319965663286) (lf 5704818709) (lf 5704818709)) (node (lf 7986896951) (lf 129754989428796) (lf 7986896951) (lf 7986896951))) (node (node (lf 12349341846) (lf 864783498371137576) (lf 12349341846) (lf 12349341846)) (node (lf 103916399648939) (lf 7896161312436369653788) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241755165) (lf 114358605185036) (lf 6241755165) (lf 6241755165)) (node (lf 1153058959399813308) (lf 7748542341442337062972) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 1269911) (lf 864793393975787578) (lf 1269911) (lf 1269911)) (node (lf 1630279) (lf 9150548923247225389096) (lf 1630279) (lf 1630279)) (node (lf 62129454227497) (lf 115458653700116) (lf 62129454227497) (lf 62129454227497)) (lf 3408159))) (node (node (node (lf 188423) (lf 3473755) (lf 188423) (lf 188423)) (node (lf 33538124898317) (lf 1116987273641295888) (lf 33538124898317) (lf 33538124898317)) (node (lf 1071970524325265550) (lf 7822347324439237607470) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507192107217) (lf 127557442535506) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1543675923) (lf 107215269134352) (lf 1543675923) (lf 1543675923)) (node (lf 11437512781245968597014) (lf 7600833263271384809500) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1098999269653364932) (lf 954868679756578880) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121032761) (lf 129755928952906) (lf 8121032761) (lf 8121032761))) (node (node (lf 14698111115) (lf 864785697394393132) (lf 14698111115) (lf 14698111115)) (node (lf 33539064504365) (lf 9150359772062875484200) (lf 33539064504365) (lf 33539064504365)) (node (lf 106994141370981130044981282) (lf 120955675049996) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105473) (lf 8707809066472044118084) (lf 2105473) (lf 2105473))) (node (node (lf 352291) (lf 954868679756480547) (lf 352291) (lf 352291)) (node (lf 13960265924) (lf 963864884029063212) (lf 13960265924) (lf 13960265924)) (node (lf 136904835899561) (lf 134151559610406) (lf 136904835899561) (lf 136904835899561)) (lf 3457325))) (node (node (node (lf 1138699) (lf 3342691) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 131948911951888) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 963872580610506804) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986896947) (lf 120957688315946) (lf 7986896947) (lf 7986896947))) (node (node (lf 46731190509587) (lf 878294296783290396) (lf 46731190509587) (lf 46731190509587)) (node (lf 1515577) (lf 837755296490618908) (lf 1515577) (lf 1515577)) (node (lf 135254360342678) (lf 9150666030031676768320) (lf 135254360342678) (lf 135254360342678)) (node (lf 8255332443) (lf 8117459203021131530290) (lf 8255332443) (lf 8255332443))) (node (node (lf 85837127663781805736230924) (lf 954858789453594670) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12953559197) (lf 981877083783725096) (lf 12953559197) (lf 12953559197)) (node (lf 8929278100447367282850) (lf 7748515293456293724172) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3219847)) (node (node (lf 96218610196615) (lf 116561319460940) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053962173398212802) (lf 7822284272944942678060) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15906726091) (lf 1802332) (lf 15906726091) (lf 15906726091)) (lf 3277117)))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 1106053) (lf 1106053)) (node (lf 128105521160359) (lf 783712100156669968) (lf 128105521160359) (lf 128105521160359)) (node (lf 59929625468997) (lf 8855419034664868462636) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057823917) (lf 134152767569976) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 42334217707533) (lf 3309941) (lf 42334217707533) (lf 42334217707533)) (node (lf 133603213631667) (lf 136347495530512) (lf 133603213631667) (lf 133603213631667)) (node (lf 5704933445) (lf 1080980466318344244) (lf 5704933445) (lf 5704933445)) (node (lf 13724918087123332661300) (lf 115461069619256) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 1761431) (lf 954870333855924252) (lf 1761431) (lf 1761431)) (node (lf 16711688377) (lf 7896071240443822080028) (lf 16711688377) (lf 16711688377)) (node (lf 990912328639266970) (lf 9150566962934502342742) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 17248985309) (lf 8117459206319666413624) (lf 17248985309) (lf 17248985309))) (node (node (lf 8117414157133615939724) (lf 136350381572148) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630403) (lf 954855485617045544) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 107762072190996) (lf 16040927463) (lf 16040927463)) (lf 3522833))) (node (node (node (lf 106501) (lf 3342673) (lf 106501) (lf 106501)) (node (lf 102815948431499) (lf 963862685005709328) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405666967755) (lf 9150422825756193669166) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040911055) (lf 120959567364166) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301739535) (lf 107212852920336) (lf 5301739535) (lf 5301739535)) (node (lf 11363464596172608782356) (lf 7600815248872875294748) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 64327672045589) (lf 864793388137316410) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130775) (lf 114362363281476) (lf 16712130775) (lf 16712130775))) (node (node (lf 3959660571) (lf 92364077555752) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393259) (lf 9150566931048665137180) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832853149) (lf 129751768203276) (lf 14832853149) (lf 14832853149)) (node (lf 1056879) (lf 9003056046445689634876) (lf 1056879) (lf 1056879))) (node (node (lf 1318945) (lf 954865386523361338) (lf 1318945) (lf 1318945)) (node (lf 12027736550504384708614) (lf 783720896652492844) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196226605860044840) (lf 134150351650836) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3162407))) (node (node (node (lf 11208351879) (lf 3277149) (lf 11208351879) (lf 11208351879)) (node (lf 1351139264859291660) (lf 95662612267024) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 44535523155985) (lf 9150539919346505515054) (lf 44535523155985) (lf 44535523155985)) (node (lf 141303419347153) (lf 134155183489116) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10134659219) (lf 113262784528400) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 8855211860285916020764) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269653250196) (lf 1116998268757835840) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905775456441) (lf 129756331606096) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 51129237069845) (lf 927836092177694764) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738221977629) (lf 7600842277067709333544) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876163) (lf 7674647252368028483596) (lf 1876163) (lf 1876163)) (node (lf 1056881) (lf 9003074065242245660740) (lf 1056881) (lf 1056881))) (node (node (lf 1466531) (lf 981890282822516800) (lf 1466531) (lf 1466531)) (node (lf 15570960580) (lf 7084369473998944649260) (lf 15570960580) (lf 15570960580)) (node (lf 16175145129) (lf 111062083518506) (lf 16175145129) (lf 16175145129)) (lf 3522863))) (node (node (node (lf 5033517067) (lf 3260777) (lf 5033517067) (lf 5033517067)) (node (lf 96218744414351) (lf 954863182198259728) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438002440724053245970) (lf 927847081589604404) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846332147) (lf 8117504234619358806058) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182981059645083369476) (lf 878297595318222876) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35737953558569) (lf 954848888547082268) (lf 35737953558569) (lf 35737953558569)) (node (lf 991319) (lf 1117005965339246668) (lf 991319) (lf 991319)) (node (lf 2056435) (lf 9002920932959310135346) (lf 2056435) (lf 2056435))) (node (node (lf 103914386186381) (lf 963865983540813870) (lf 103914386186381) (lf 103914386186381)) (node (lf 1441187618913452064) (lf 819747496258879528) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 7047258181) (lf 7453376395475658784780) (lf 7047258181) (lf 7047258181)) (lf 3326211)) (node (node (lf 127004935774343) (lf 136352529055820) (lf 127004935774343) (lf 127004935774343)) (node (lf 44535388921925) (lf 927836086473424940) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846250187) (lf 101167015591986) (lf 16846250187) (lf 16846250187)) (lf 3440961)))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 1597573) (lf 1597573)) (node (lf 127555698237606) (lf 85767007469584) (lf 127555698237606) (lf 127555698237606)) (node (lf 100344237589254090412032012) (lf 95662612316206) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 120958896275516) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049483) (lf 3539321) (lf 95118293049483) (lf 95118293049483)) (node (lf 1089971177395601554) (lf 963886874261880848) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327672045651) (lf 1117012562409111604) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712114405) (lf 134152767569976) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429642887) (lf 1080971123422527516) (lf 14429642887) (lf 14429642887)) (node (lf 33539064487979) (lf 927827290380402716) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810525) (lf 91268860657676) (lf 1810525) (lf 1810525)) (node (lf 17248788669) (lf 8560280143281303289912) (lf 17248788669) (lf 17248788669))) (node (node (lf 270351) (lf 100066497495094) (lf 270351) (lf 270351)) (node (lf 11953940565911115702338) (lf 1116985074618302504) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16040911047) (lf 127553281785876) (lf 16040911047) (lf 16040911047)) (lf 3326229))) (node (node (node (lf 4630618117) (lf 3277139) (lf 4630618117) (lf 4630618117)) (node (lf 129205167055019) (lf 783720896249823248) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405666967695) (lf 8855301942174068244526) (lf 131405666967695) (lf 131405666967695)) (node (lf 1974385) (lf 115462277578826) (lf 1974385) (lf 1974385))) (node (node (lf 11745222791) (lf 95668450738192) (lf 11745222791) (lf 11745222791)) (node (lf 31339772796967) (lf 8855193845887406506012) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330785941) (lf 9150449853951027707962) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781975) (lf 129755526299716) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107389979) (lf 1080956280485314600) (lf 6107389979) (lf 6107389979)) (node (lf 1126003273486450858) (lf 6862963506918730334248) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1056861) (lf 97865930522636) (lf 1056861) (lf 1056861)) (node (lf 1720445434587955310) (lf 7748542345840383574084) (lf 1720445434587955310) (lf 1720445434587955310))) (node (node (lf 4362346513) (lf 1080966176089964602) (lf 4362346513) (lf 4362346513)) (node (lf 15503909063) (lf 7822203208151649861676) (lf 15503909063) (lf 15503909063)) (node (lf 132506789404841) (lf 9002857866071852417044) (lf 132506789404841) (lf 132506789404841)) (lf 3326247))) (node (node (node (lf 13356032135) (lf 3440993) (lf 13356032135) (lf 13356032135)) (node (lf 130303739125901) (lf 100059182432272) (lf 130303739125901) (lf 130303739125901)) (node (lf 7583965261) (lf 837769590141796404) (lf 7583965261) (lf 7583965261)) (node (lf 1085498367919587536) (lf 97867675353126) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013723795) (lf 117660831105040) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 7084333436405832597532) (lf 100617327796375) (lf 100617327796375)) (node (lf 7986667591) (lf 7896161332227578953792) (lf 7986667591) (lf 7986667591)) (node (lf 141303956185273) (lf 134154512400466) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51129237020685) (lf 95668450787374) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115557187757) (lf 9150368779262130241576) (lf 106115557187757) (lf 106115557187757)) (node (lf 1892547) (lf 8117396131735627300876) (lf 1892547) (lf 1892547)) (node (lf 2105585) (lf 8707809069770579001418) (lf 2105585) (lf 2105585))) (node (node (lf 30239321546759) (lf 1116998268757737507) (lf 30239321546759) (lf 30239321546759)) (node (lf 50033081278475) (lf 9150404810258172526636) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449976939) (lf 1458226) (lf 7449976939) (lf 7449976939)) (lf 3391797))) (node (node (node (lf 13624254603) (lf 3244397) (lf 13624254603) (lf 13624254603)) (node (lf 96218677297294) (lf 954865381221548048) (lf 96218677297294) (lf 96218677297294)) (node (lf 118211795902611) (lf 1116998268757737524) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880243) (lf 107764085456946) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108525670547) (lf 837759151358033948) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524816023605) (lf 1116978477548339228) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398278219) (lf 1117009263874179148) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 8707800049377184710706) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914654638229) (lf 1116988373153112110) (lf 103914654638229) (lf 103914654638229)) (node (lf 1441222253865271328) (lf 9150404808059149271080) (lf 1441222253865271328) (lf 1441222253865271328)) (node (lf 15906709733) (lf 8117477196528920117260) (lf 15906709733) (lf 15906709733)) (lf 3178761)) (node (node (lf 127005875298439) (lf 1080977173353726030) (lf 127005875298439) (lf 127005875298439)) (node (lf 51132458688581) (lf 1080958476085723180) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941613) (lf 111062620389426) (lf 1941613) (lf 1941613)) (lf 3547567))))) (node (node (node (node (node (lf 90117) (lf 3293509) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 981902379597906006) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551710733) (lf 9150512896649229615148) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429734148749316948012) (lf 134152364916786) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 13624500363) (lf 3441009) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 1080969471201902608) (lf 1466419) (lf 1466419)) (node (lf 8929206034056162730178) (lf 131948912148532) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2007157) (lf 127555295051826) (lf 2007157) (lf 2007157))) (node (node (lf 954848892909928580) (lf 89620667269148) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953526455) (lf 837755297698627612) (lf 12953526455) (lf 12953526455)) (node (lf 12765696388745191374874) (lf 7896161339924160348238) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16846332141) (lf 7674692312553558081592) (lf 16846332141) (lf 16846332141))) (node (node (lf 103914386137229) (lf 10939367476) (lf 103914386137229) (lf 103914386137229)) (node (lf 140750441906336) (lf 7600923341861002149928) (lf 140750441906336) (lf 140750441906336)) (node (lf 16443547845) (lf 8707809035685718540300) (lf 16443547845) (lf 16443547845)) (lf 3244301))) (node (node (node (lf 1204363) (lf 3457357) (lf 1204363) (lf 1204363)) (node (lf 32438747488267) (lf 783718697226534928) (lf 32438747488267) (lf 32438747488267)) (node (lf 44535523139655) (lf 7084369475098456277038) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449731119) (lf 114362363281476) (lf 7449731119) (lf 7449731119))) (node (node (lf 94568470126730) (lf 3359103) (lf 94568470126730) (lf 94568470126730)) (node (lf 33538661834773) (lf 1117024657037197328) (lf 33538661834773) (lf 33538661834773)) (node (lf 7852499029) (lf 9150449851752004452406) (lf 7852499029) (lf 7852499029)) (node (lf 2023543) (lf 115461338054716) (lf 2023543) (lf 2023543))) (node (node (lf 10738647188) (lf 819747502097350696) (lf 10738647188) (lf 10738647188)) (node (lf 11584825526706189451290) (lf 1116978477548535836) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 51133398294557) (lf 107761535320076) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153058959936815324) (lf 8117450201319434911804) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 1319067) (lf 1080963977066709046) (lf 1319067) (lf 1319067)) (node (lf 15369674949) (lf 9150539916047970631720) (lf 15369674949) (lf 15369674949)) (node (lf 9076870068535266164902) (lf 108861583835156) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490077))) (node (node (node (lf 107762072780933) (lf 3211609) (lf 107762072780933) (lf 107762072780933)) (node (lf 8633913990596238000266) (lf 954857684640038928) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 936862535504150670) (lf 981880382318805038) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 13577380161132323209296) (lf 129756331606096) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 2214731789) (lf 102265520603152) (lf 2214731789) (lf 2214731789)) (node (lf 65424633159703) (lf 6862963500321660567580) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330671253) (lf 8043735281518988918842) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528440295481) (lf 114362765934666) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12550627475) (lf 94562496708652) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026805) (lf 7895981175048344272936) (lf 35738222026805) (lf 35738222026805)) (node (lf 942183) (lf 111060070252556) (lf 942183) (lf 942183)) (node (lf 2056431) (lf 8707800059272789360708) (lf 2056431) (lf 2056431))) (node (node (lf 1581217) (lf 107215269232704) (lf 1581217) (lf 1581217)) (node (lf 15638077639) (lf 94563100688428) (lf 15638077639) (lf 15638077639)) (node (lf 16175145189) (lf 101166210285606) (lf 16175145189) (lf 16175145189)) (lf 3260715))) (node (node (node (lf 145138219270148) (lf 3162467) (lf 145138219270148) (lf 145138219270148)) (node (lf 1062952877763674252) (lf 116553870114832) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16174948559) (lf 864793387331960884) (lf 16174948559) (lf 16174948559)) (node (lf 8255348851) (lf 101166478721066) (lf 8255348851) (lf 8255348851))) (node (node (lf 7748434236364146507923) (lf 136350381572112) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986675685277846) (lf 8855220867485170778140) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 135804116066455) (lf 9150548936441364922432) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315186360) (lf 134155988795496) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 85837127663781805736280084) (lf 95668450983982) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685107357) (lf 927833887449972776) (lf 12685107357) (lf 12685107357)) (node (lf 1990851) (lf 7305793435686459179020) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 9003002015344788996178) (lf 3162371) (lf 3162371))) (node (node (lf 88859811084653856798556166) (lf 116553870311459) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314800843) (lf 8855274919476792344620) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 1654858) (lf 7181262891) (lf 7181262891)) (lf 3391803)))) (node (node (node (node (lf 155655) (lf 3227975) (lf 155655) (lf 155655)) (node (lf 7046766631) (lf 1117012567442522202) (lf 7046766631) (lf 7046766631)) (node (lf 59929625501773) (lf 9150539918246993887276) (lf 59929625501773) (lf 59929625501773)) (node (lf 132507057873069) (lf 115461069619256) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 15944059559941) (lf 3539313) (lf 15944059559941) (lf 15944059559941)) (node (lf 92487031301390908245950482) (lf 117653516156944) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929206034056095482002) (lf 1117005965339246644) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724918087124272316500) (lf 108863999754296) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1237139) (lf 927848736091652124) (lf 1237139) (lf 1237139)) (node (lf 16711622839) (lf 864776895462899740) (lf 16711622839) (lf 16711622839)) (node (lf 121510733373595) (lf 8855401042256591503444) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846266557) (lf 7674728341350577111096) (lf 16846266557) (lf 16846266557))) (node (node (lf 6936696433977169445004) (lf 116561319460916) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 614467) (lf 8855301938875533361192) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 1212436) (lf 7047274535) (lf 7047274535)) (lf 3408145))) (node (node (node (lf 1597587) (lf 3457359) (lf 1597587) (lf 1597587)) (node (lf 102816082665643) (lf 92364077334544) (lf 102816082665643) (lf 102816082665643)) (node (lf 12322920481182758551566) (lf 7822257252446690033710) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16175194287) (lf 129755526299716) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140973579) (lf 3539327) (lf 1140973579) (lf 1140973579)) (node (lf 64325524332597) (lf 6862945485923151052828) (lf 64325524332597) (lf 64325524332597)) (node (lf 7852433429) (lf 8855392018564662329398) (lf 7852433429) (lf 7852433429)) (node (lf 7986667575) (lf 134153036005436) (lf 7986667575) (lf 7986667575))) (node (node (lf 12349341844) (lf 864783491928686632) (lf 12349341844) (lf 12349341844)) (node (lf 103916399648923) (lf 8043735265026314502172) (lf 103916399648923) (lf 103916399648923)) (node (lf 12839352759550854397980) (lf 115458116829196) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 1126034063100707004) (lf 8117504244514963456060) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1269903) (lf 878307492936286266) (lf 1269903) (lf 1269903)) (node (lf 12027736550504854511682) (lf 8855419032465845207080) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 66528037642281) (lf 120956211920916) (lf 66528037642281) (lf 66528037642281)) (lf 3473695))) (node (node (node (lf 319495) (lf 3490139) (lf 319495) (lf 319495)) (node (lf 59927477723179) (lf 95661001654288) (lf 59927477723179) (lf 59927477723179)) (node (lf 1712209) (lf 7896161322331974303790) (lf 1712209) (lf 1712209)) (node (lf 132507192074449) (lf 134154512400466) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3422724115) (lf 10939367440) (lf 3422724115) (lf 3422724115)) (node (lf 11437512780695877238806) (lf 7822194192156302082076) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 990909030104334484) (lf 963875879145537600) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 113643749955258445950943288) (lf 134153975529546) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14698373275) (lf 878307491996762156) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504349) (lf 783718697629237288) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892581) (lf 127552744914956) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 9002956971651933814852) (lf 8658034801) (lf 8658034801))) (node (node (lf 417827) (lf 954868679756505152) (lf 417827) (lf 417827)) (node (lf 127557309087940) (lf 981879282806980652) (lf 127557309087940) (lf 127557309087940)) (node (lf 15638241449) (lf 1392682) (lf 15638241449) (lf 15638241449)) (lf 3359023))) (node (node (node (lf 2885787659) (lf 3178857) (lf 2885787659) (lf 2885787659)) (node (lf 61026049810471) (lf 136347495333904) (lf 61026049810471) (lf 61026049810471)) (node (lf 63227757748243) (lf 1080966172666970164) (lf 63227757748243) (lf 63227757748243)) (node (lf 8255332403) (lf 127554758180906) (lf 8255332403) (lf 8255332403))) (node (node (lf 29139004465157) (lf 774708756574732316) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737953558581) (lf 864776894657495068) (lf 35737953558581) (lf 35737953558581)) (node (lf 135254360244374) (lf 954876376337989708) (lf 135254360244374) (lf 135254360244374)) (node (lf 8255332411) (lf 7674755359649806499890) (lf 8255332411) (lf 8255332411))) (node (node (lf 86322065875085) (lf 954858784151855150) (lf 86322065875085) (lf 86322065875085)) (node (lf 12684992669) (lf 1080956277062271016) (lf 12684992669) (lf 12684992669)) (node (lf 1876069) (lf 8117450174931155845132) (lf 1876069) (lf 1876069)) (lf 3285391)) (node (node (lf 127005338443943) (lf 117660831105100) (lf 127005338443943) (lf 127005338443943)) (node (lf 981897982089117834) (lf 8043645201829859950636) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906726059) (lf 1900648) (lf 15906726059) (lf 15906726059)) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 1138821) (lf 1138821)) (node (lf 12349415590) (lf 85765396856848) (lf 12349415590) (lf 12349415590)) (node (lf 51132458639373) (lf 9150566939844758159404) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175177901) (lf 107764756545596) (lf 16175177901) (lf 16175177901))) (node (node (lf 42334217805837) (lf 3252619) (lf 42334217805837) (lf 42334217805837)) (node (lf 133603213598867) (lf 954876376337989648) (lf 133603213598867) (lf 133603213598867)) (node (lf 7852433491) (lf 1117009263874179124) (lf 7852433491) (lf 7852433491)) (node (lf 16712114419) (lf 120958627840056) (lf 16712114419) (lf 16712114419))) (node (node (lf 12282159251) (lf 963877533110681628) (lf 12282159251) (lf 12282159251)) (node (lf 16711622825) (lf 8043645193033766928412) (lf 16711622825) (lf 16711622825)) (node (lf 1126020867820241050) (lf 9150666042126304673878) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 17248985277) (lf 8707773031077955321912) (lf 17248985277) (lf 17248985277))) (node (node (lf 8117414155484147122316) (lf 136352529055796) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663171) (lf 963862685006004264) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 108861583835156) (lf 16577798375) (lf 16577798375)) (lf 3178773))) (node (node (node (lf 172037) (lf 3162451) (lf 172037) (lf 172037)) (node (lf 129205167038635) (lf 981877083783626768) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912858300559) (lf 864786791067549742) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911023) (lf 127556637229126) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301985295) (lf 92369915805712) (lf 5301985295) (lf 5301985295)) (node (lf 93091568025198314593337364) (lf 7822176177757792567324) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 7822284280641524072506) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130743) (lf 115461874925636) (lf 16712130743) (lf 16712130743))) (node (node (lf 6107144219) (lf 954855490918711336) (lf 6107144219) (lf 6107144219)) (node (lf 102816351084699) (lf 6420241649148895789096) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832803997) (lf 134149814779916) (lf 14832803997) (lf 14832803997)) (node (lf 1007735) (lf 7453376426261984362564) (lf 1007735) (lf 1007735))) (node (node (lf 2214830097) (lf 954870335869190202) (lf 2214830097) (lf 2214830097)) (node (lf 14430101703) (lf 6862972516317008347180) (lf 14430101703) (lf 14430101703)) (node (lf 13282196226605860028456) (lf 7674647256766074994708) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3211559))) (node (node (node (lf 13355835527) (lf 3318163) (lf 13355835527) (lf 13355835527)) (node (lf 1351139265865949196) (lf 954858784151683088) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 7583965263) (lf 8855401021365870575662) (lf 7583965263) (lf 7583965263)) (node (lf 141303419314385) (lf 129757942218856) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10403094675) (lf 116559171977232) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 9150359765465805717532) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 7822347334334842257472) (lf 1761367) (lf 1761367)) (node (lf 141303956283625) (lf 134154378182736) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51129237069837) (lf 963877534184423468) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221912093) (lf 7822203205952626606120) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876131) (lf 7231952416195958210572) (lf 1876131) (lf 1876131)) (node (lf 8657969217) (lf 8707773038774536716358) (lf 8657969217) (lf 8657969217))) (node (node (lf 1368103) (lf 981891934036115520) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 819749695282135084) (lf 1663051) (lf 1663051)) (node (lf 16712016041) (lf 114360618450986) (lf 16712016041) (lf 16712016041)) (lf 3162419))) (node (node (node (lf 9597722763) (lf 3309929) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971431) (lf 1116992771199516688) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438020455122562727954) (lf 954868679756480564) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662547) (lf 9002956957358282653738) (lf 16443662547) (lf 16443662547))) (node (node (lf 83418980840616371454885892) (lf 89620667072540) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524816023607) (lf 963856087936040988) (lf 66524816023607) (lf 66524816023607)) (node (lf 991317) (lf 963886874261880908) (lf 991317) (lf 991317)) (node (lf 2056427) (lf 7748569357542543196210) (lf 2056427) (lf 2056427))) (node (node (lf 121506572230797) (lf 981880387217866798) (lf 121506572230797) (lf 121506572230797)) (node (lf 1441222253865304120) (lf 7822239234749645635624) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 7852630117) (lf 8707754992490189996044) (lf 7852630117) (lf 7852630117)) (lf 3350935)) (node (node (lf 100617059360903) (lf 954876383787122766) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132727140427) (lf 954857684640301100) (lf 51132727140427) (lf 51132727140427)) (node (lf 16846250155) (lf 103366038880306) (lf 16846250155) (lf 16846250155)) (lf 3473729)))) (node (node (node (node (lf 1138823) (lf 3293515) (lf 1138823) (lf 1138823)) (node (lf 127555698237606) (lf 954848888546885648) (lf 127555698237606) (lf 127555698237606)) (node (lf 100344827885064449117683724) (lf 954858784151732270) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584211051) (lf 127555966140476) (lf 7584211051) (lf 7584211051))) (node (node (lf 95118293049477) (lf 3187075) (lf 95118293049477) (lf 95118293049477)) (node (lf 1089973376418857106) (lf 981901273039798288) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51132995624981) (lf 1117024657037197364) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114389) (lf 107764756545596) (lf 16712114389) (lf 16712114389))) (node (node (lf 14429905047) (lf 1116999920441557020) (lf 14429905047) (lf 14429905047)) (node (lf 33539064422427) (lf 954848888547278876) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241869909) (lf 1146892) (lf 6241869909) (lf 6241869909)) (node (lf 16443613405) (lf 8707854095871248138296) (lf 16443613405) (lf 16443613405))) (node (node (lf 221207) (lf 954863187500105782) (lf 221207) (lf 221207)) (node (lf 11953868503918561476612) (lf 8855364989270316662824) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040911015) (lf 134150351650836) (lf 16040911015) (lf 16040911015)) (lf 3375389))) (node (node (node (lf 4630683653) (lf 3293523) (lf 4630683653) (lf 4630683653)) (node (lf 129205167022219) (lf 94561490010128) (lf 129205167022219) (lf 129205167022219)) (node (lf 131405532717255) (lf 9150449847353957941294) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722695761) (lf 120959835799626) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892706439) (lf 10939170832) (lf 13892706439) (lf 13892706439)) (node (lf 31339772698647) (lf 9150341751067296202780) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319301) (lf 927843783054819386) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781943) (lf 134153572876356) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361555) (lf 1116985077504344104) (lf 10537361555) (lf 10537361555)) (node (lf 1126003273486450842) (lf 7084324435803647606824) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1585337443753263136) (lf 101164465455116) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 2105595) (lf 8117477227315245695044) (lf 2105595) (lf 2105595))) (node (node (lf 270353) (lf 1116994973108994106) (lf 270353) (lf 270353)) (node (lf 14430036103) (lf 8043564137036567134252) (lf 14430036103) (lf 14430036103)) (node (lf 16712016103) (lf 7748515297854340235284) (lf 16712016103) (lf 16712016103)) (lf 3506473))) (node (node (node (lf 891803995751956615) (lf 3473761) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 130304812884109) (lf 102258474123280) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436448785) (lf 864791188308672564) (lf 5436448785) (lf 5436448785)) (node (lf 1153054011731837136) (lf 101166210285606) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14161207443) (lf 119857706909712) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418983) (lf 783712102170083356) (lf 135801968418983) (lf 135801968418983)) (node (lf 5839052823) (lf 8043735284817523802176) (lf 5839052823) (lf 5839052823)) (node (lf 1153058410315284712) (lf 127558113624156) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 51131384569877) (lf 819750800632234030) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557187741) (lf 819747494782468136) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892515) (lf 8707691942095406694412) (lf 1892515) (lf 1892515)) (node (lf 2105537) (lf 8707854105766852788298) (lf 2105537) (lf 2105537))) (node (node (lf 56628540153895) (lf 1116998268757762112) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385855918146) (lf 7084387488397454164012) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8255283307) (lf 1507384) (lf 8255283307) (lf 8255283307)) (lf 3424565))) (node (node (node (lf 11476787339) (lf 3309933) (lf 11476787339) (lf 11476787339)) (node (lf 130853629149350) (lf 105558217064464) (lf 130853629149350) (lf 130853629149350)) (node (lf 133605361361107) (lf 113254932774964) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846315731) (lf 108863597101106) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537312389) (lf 878304192388087836) (lf 10537312389) (lf 10537312389)) (node (lf 66524279119913) (lf 7084369465202851627036) (lf 66524279119913) (lf 66524279119913)) (node (lf 67626206978123) (lf 1080981565829988428) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315707) (lf 9002947954557074407474) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506840682645) (lf 1116999921649516590) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115557171361) (lf 7084387486198430908456) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443580645) (lf 8707773006888699510796) (lf 16443580645) (lf 16443580645)) (lf 3211529)) (node (node (lf 6715398561535624495238) (lf 963886881576763476) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59928551710789) (lf 1116987273641558060) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722466349) (lf 114361155321906) (lf 62129722466349) (lf 62129722466349)) (lf 3178821))))) (node (node (node (node (node (lf 286725) (lf 3342661) (lf 286725) (lf 286725)) (node (lf 1384489) (lf 1080981571400237142) (lf 1384489) (lf 1384489)) (node (lf 51132727140421) (lf 7896161321232462676012) (lf 51132727140421) (lf 51132727140421)) (node (lf 13429720636300764741676) (lf 103366441533496) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7453250302387237781643) (lf 3457393) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 32439284441139) (lf 1116998268757737488) (lf 32439284441139) (lf 32439284441139)) (node (lf 8043744303020015894674) (lf 136347495530548) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66528306159669) (lf 129754318340146) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1237015) (lf 85767007789084) (lf 1237015) (lf 1237015)) (node (lf 136902151184567) (lf 7822257242551085383708) (lf 136902151184567) (lf 136902151184567)) (node (lf 12765696388745191309338) (lf 8855392031758801862734) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16846332125) (lf 8560136028093227171896) (lf 16846332125) (lf 16846332125))) (node (node (lf 121506572181645) (lf 13086851124) (lf 121506572181645) (lf 121506572181645)) (node (lf 140750441873568) (lf 7822284270745919422504) (lf 140750441873568) (lf 140750441873568)) (node (lf 1099008067021611204) (lf 9002956940865608237068) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3293453))) (node (node (node (lf 1335435) (lf 3490125) (lf 1335435) (lf 1335435)) (node (lf 90068884532267570048622626) (lf 92362466721808) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 61028197556295) (lf 7822239238048180518958) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194347) (lf 115461874925636) (lf 16175194347) (lf 16175194347))) (node (node (lf 774704907278172292) (lf 3383707) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64325524299827) (lf 6346436651858344083484) (lf 64325524299827) (lf 64325524299827)) (node (lf 6241820693) (lf 954863182198439990) (lf 6241820693) (lf 6241820693)) (node (lf 8121147479) (lf 120958896275516) (lf 8121147479) (lf 8121147479))) (node (node (lf 101165808402580) (lf 837761900606865448) (lf 101165808402580) (lf 101165808402580)) (node (lf 11585104750433446281242) (lf 7822347314543632957468) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 6241820749) (lf 108861046964236) (lf 6241820749) (lf 6241820749)) (node (lf 1153058959936815292) (lf 9002893916859104002108) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1319063) (lf 1116992774085738550) (lf 1319063) (lf 1319063)) (node (lf 14295801989) (lf 8043744278822639026216) (lf 14295801989) (lf 14295801989)) (node (lf 1908841) (lf 111060607123476) (lf 1908841) (lf 1908841)) (lf 3522845))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 8633913991695749628042) (lf 981879282806915088) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071971074416656526) (lf 1080959575597350958) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 13577380161132188991568) (lf 134154378182736) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 5435957261) (lf 107214866432016) (lf 5435957261) (lf 5435957261)) (node (lf 11437512781245968695334) (lf 7084324429206577840156) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 134705007206549) (lf 8855392020763685584954) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121131113) (lf 120959835799626) (lf 8121131113) (lf 8121131113))) (node (node (lf 14698111123) (lf 819749701120606252) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026797) (lf 8043555127638289121320) (lf 35738222026797) (lf 35738222026797)) (node (lf 942187) (lf 114358605185036) (lf 942187) (lf 942187)) (node (lf 2023663) (lf 9002947964452679057476) (lf 2023663) (lf 2023663))) (node (node (lf 1335331) (lf 927847087293972544) (lf 1335331) (lf 1335331)) (node (lf 15638077637) (lf 927836086473228332) (lf 15638077637) (lf 15638077637)) (node (lf 132506789388457) (lf 103365233573926) (lf 132506789388457) (lf 132506789388457)) (lf 3309867))) (node (node (node (lf 145138219352070) (lf 3228003) (lf 145138219352070) (lf 145138219352070)) (node (lf 1062952877763674252) (lf 117653515960336) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16107839694) (lf 102259682132020) (lf 16107839694) (lf 16107839694)) (node (lf 7852679251) (lf 111062083518506) (lf 7852679251) (lf 7852679251))) (node (node (lf 1220629) (lf 136352529055760) (lf 1220629) (lf 1220629)) (node (lf 1107986675685179542) (lf 9150368772665060474908) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 135254360342726) (lf 8855419045659984740416) (lf 135254360342726) (lf 135254360342726)) (node (lf 1153058410180968632) (lf 6936804531906789441586) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 85837127663781805736280076) (lf 107214061273134) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 106115557073053) (lf 954855485616848936) (lf 106115557073053) (lf 106115557073053)) (node (lf 1990819) (lf 7453367388276404027404) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 9003074072938827055186) (lf 3187075) (lf 3187075))) (node (node (lf 88859811120682653817520134) (lf 116559171977292) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410416439435) (lf 9150422824656682041388) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040960235) (lf 1704016) (lf 16040960235) (lf 16040960235)) (lf 3440955)))) (node (node (node (node (lf 155659) (lf 3260743) (lf 155659) (lf 155659)) (node (lf 7046897705) (lf 756690501989793808) (lf 7046897705) (lf 7046897705)) (node (lf 51132727140365) (lf 8855401020266358947884) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906726061) (lf 127555697705016) (lf 15906726061) (lf 15906726061))) (node (node (lf 24740957921293) (lf 3178869) (lf 24740957921293) (lf 24740957921293)) (node (lf 92487031319405306755432466) (lf 119852807847952) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1744981) (lf 963886874261880884) (lf 1744981) (lf 1744981)) (node (lf 112434528969722038816768052) (lf 111063023042616) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1237127) (lf 954848888546943004) (lf 1237127) (lf 1237127)) (node (lf 12953526441) (lf 7600923335263932383260) (lf 12953526441) (lf 12953526441)) (node (lf 120410684874907) (lf 8855419056655101018196) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846135485) (lf 8117450199120411656248) (lf 16846135485) (lf 16846135485))) (node (node (lf 8117288054694580748428) (lf 117660831105076) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 680003) (lf 9150449844055423057960) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 97866467393556) (lf 7986798631) (lf 7986798631)) (lf 3457297))) (node (node (node (lf 7158066364012550996100) (lf 3490127) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218878664843) (lf 927833887449874448) (lf 96218878664843) (lf 96218878664843)) (node (lf 12322920481182758518798) (lf 8043618181331607306286) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16040943823) (lf 134153572876356) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140973575) (lf 10939293712) (lf 1140973575) (lf 1140973575)) (node (lf 64325255864341) (lf 7084306414808068325404) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327672045637) (lf 9150539923744552026166) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130803) (lf 108864805060676) (lf 16712130803) (lf 16712130803))) (node (node (lf 1269787) (lf 92364077334563) (lf 1269787) (lf 1269787)) (node (lf 138001394393267) (lf 8855392004271011168284) (lf 138001394393267) (lf 138001394393267)) (node (lf 14832853205) (lf 120955675049996) (lf 14832853205) (lf 14832853205)) (node (lf 1153055660864929980) (lf 8117513251714218213436) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 1237135) (lf 102265520750650) (lf 1237135) (lf 1237135)) (node (lf 12027664488512300269574) (lf 9150566937645734903848) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282160193960349040680) (lf 127553281785876) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3490079))) (node (node (node (lf 581639) (lf 3539291) (lf 581639) (lf 581639)) (node (lf 59926403964941) (lf 837765192095219728) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436465229) (lf 8043735274921919152174) (lf 5436465229) (lf 5436465229)) (node (lf 141303419347177) (lf 127558113624156) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5570207763) (lf 13086851088) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 7895981168451274506268) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653364884) (lf 981890277923455040) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775554793) (lf 115462680232016) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8043618171440365453450) (lf 94568939356204) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064438813) (lf 7084333443002902364200) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925349) (lf 129751768203276) (lf 1925349) (lf 1925349)) (node (lf 1056889) (lf 8707854102468317904964) (lf 1056889) (lf 1056889))) (node (node (lf 1368227) (lf 954870336271843392) (lf 1368227) (lf 1368227)) (node (lf 15570878660) (lf 1080958476085526572) (lf 15570878660) (lf 15570878660)) (node (lf 16712081641) (lf 103365502009386) (lf 16712081641) (lf 16712081641)) (lf 3408175))) (node (node (node (lf 5033271307) (lf 3211625) (lf 5033271307) (lf 5033271307)) (node (lf 1360147563759878158) (lf 864791188308672528) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 102158438020456222141603906) (lf 1116994970222805044) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7718199347) (lf 129753781469226) (lf 7718199347) (lf 7718199347))) (node (node (lf 46732801187861) (lf 878296495806578716) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813353) (lf 85767007666204) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108003719927611542) (lf 963883575726948428) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8255135803) (lf 7748542335944778924082) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914386186389) (lf 954870335063883822) (lf 103914386186389) (lf 103914386186389)) (node (lf 864795044787617948) (lf 1116985074618105896) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7315726437) (lf 8707745985290935238668) (lf 7315726437) (lf 7315726437)) (lf 3293443)) (node (node (lf 100616656707719) (lf 131952334995532) (lf 100616656707719) (lf 100616656707719)) (node (lf 1053955576127045770) (lf 8855301941074556616748) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943819) (lf 1933420) (lf 16040943819) (lf 16040943819)) (lf 3375425)))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (node (lf 127555698237606) (lf 837755296490422288) (lf 127555698237606) (lf 127555698237606)) (node (lf 59928551661581) (lf 9150666019036560490540) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676909) (lf 111063291478076) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 837769598262853778) (lf 1080977167783411728) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5704933397) (lf 1080981565829988404) (lf 5704933397) (lf 5704933397)) (node (lf 136905641320661) (lf 127555697705016) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14429642899) (lf 981891931620196380) (lf 14429642899) (lf 14429642899)) (node (lf 1116998273120780456) (lf 8855301932278463594524) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1126020867820175514) (lf 81373255860236) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 17248919773) (lf 8707800052675719594040) (lf 17248919773) (lf 17248919773))) (node (node (lf 8117414157133615890572) (lf 837769597188259894) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1728707) (lf 981877083783921704) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 114359142055956) (lf 15638257863) (lf 15638257863)) (lf 3277077))) (node (node (node (lf 565253) (lf 3195219) (lf 565253) (lf 565253)) (node (lf 129204227498123) (lf 1080956277062172688) (lf 129204227498123) (lf 129204227498123)) (node (lf 131405666967751) (lf 7822284274044454305838) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040714415) (lf 129755660517446) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222795) (lf 94568939094032) (lf 11745222795) (lf 11745222795)) (node (lf 11363716799950966136852) (lf 7895963154052764991516) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 121510330785989) (lf 8043645209526441345082) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880279) (lf 120959433146436) (lf 16577880279) (lf 16577880279))) (node (node (lf 3959644179) (lf 963862690173468712) (lf 3959644179) (lf 3959644179)) (node (lf 138001260109979) (lf 774711498374479912) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510666338460) (lf 91268860657676) (lf 121510666338460) (lf 121510666338460)) (node (lf 1007727) (lf 8707755023276515573828) (lf 1007727) (lf 1007727))) (node (node (lf 4362346525) (lf 963877535123947578) (lf 4362346525) (lf 4362346525)) (node (lf 15503843527) (lf 7084333445201925619756) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803303) (lf 7231970434992514236436) (lf 136905372803303) (lf 136905372803303)) (lf 3227943))) (node (node (node (lf 11208417415) (lf 3375457) (lf 11208417415) (lf 11208417415)) (node (lf 103915460059277) (lf 1080959575597105168) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465169) (lf 8855419035764380090414) (lf 5436465169) (lf 5436465169)) (node (lf 9445818464107210014928) (lf 134155988795496) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12013707411) (lf 116561319460880) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 783712100559470620) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839151175) (lf 8855365002464456196160) (lf 5839151175) (lf 5839151175)) (node (lf 141303956283577) (lf 120960372670546) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 51129505521685) (lf 981879287706239020) (lf 51129505521685) (lf 51129505521685)) (node (lf 33538661785629) (lf 8043564134837543878696) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925351) (lf 7453313345080875483148) (lf 1925351) (lf 1925351)) (node (lf 1056833) (lf 8117504252211544850506) (lf 1056833) (lf 1056833))) (node (node (lf 30239724216359) (lf 1080969474624847936) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033081294923) (lf 7822239236948668891180) (lf 50033081294923) (lf 50033081294923)) (node (lf 9150666052579048063144) (lf 120957688315946) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3227955))) (node (node (node (lf 10403029131) (lf 3178861) (lf 10403029131) (lf 10403029131)) (node (lf 131403384971407) (lf 864793387331960848) (lf 131403384971407) (lf 131403384971407)) (node (lf 120410953392339) (lf 963875879145439284) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662515) (lf 101167015591986) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537312403) (lf 107212853116956) (lf 10537312403) (lf 10537312403)) (node (lf 66524279136297) (lf 981870486713958428) (lf 66524279136297) (lf 66524279136297)) (node (lf 189124053745748) (lf 981901273039798348) (lf 189124053745748) (lf 189124053745748)) (node (lf 2056411) (lf 8117504239017405317170) (lf 2056411) (lf 2056411))) (node (node (lf 121508719730843) (lf 1080959579020197934) (lf 121508719730843) (lf 121508719730843)) (node (lf 11806492703664571351072) (lf 7896026211044618059816) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 7315693637) (lf 7674755338759085572108) (lf 7315693637) (lf 7315693637)) (lf 3482023)) (node (node (lf 127005875364007) (lf 963883583041880142) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928820162635) (lf 963864884029259820) (lf 59928820162635) (lf 59928820162635)) (node (lf 15772246187) (lf 107764085456946) (lf 15772246187) (lf 15772246187)) (lf 3506497)))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (node (lf 15570763945) (lf 1080949679992307728) (lf 15570763945) (lf 15570763945)) (node (lf 100344827939109294114947084) (lf 963865983540690990) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211047) (lf 129754989428796) (lf 7584211047) (lf 7584211047))) (node (node (lf 774704907278172292) (lf 3219847) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8929061901273685835922) (lf 1080980466318344208) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 46734814781461) (lf 864791189114060854) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641205973) (lf 108864268189756) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12416376981) (lf 774711497837576227) (lf 12416376981) (lf 12416376981)) (node (lf 67624059232299) (lf 963856087936237596) (lf 67624059232299) (lf 67624059232299)) (node (lf 6241869901) (lf 97865930522636) (lf 6241869901) (lf 6241869901)) (node (lf 16443613373) (lf 7305793462074738245692) (lf 16443613373) (lf 16443613373))) (node (node (lf 221199) (lf 954870335600754742) (lf 221199) (lf 221199)) (node (lf 11953940561512599404548) (lf 9150512894450206359592) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577781959) (lf 101165002326036) (lf 16577781959) (lf 16577781959)) (lf 3391773))) (node (node (node (lf 10000375941) (lf 3342675) (lf 10000375941) (lf 10000375941)) (node (lf 6862972516324592599178) (lf 864785690750451728) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 113813078204559) (lf 927837185985052718) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323242088) (lf 129755928952906) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892968591) (lf 13086654480) (lf 13892968591) (lf 13892968591)) (node (lf 65424767508519) (lf 6420241642551826022428) (lf 65424767508519) (lf 65424767508519)) (node (lf 117112149942421) (lf 954865381221695546) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 114362497499206) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361547) (lf 1116999921246863400) (lf 10537361547) (lf 10537361547)) (node (lf 1126003273486385306) (lf 774711499985092648) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 843877) (lf 103363488743436) (lf 843877) (lf 843877)) (node (lf 2105591) (lf 8707773037675025088580) (lf 2105591) (lf 2105591))) (node (node (lf 532513) (lf 105558217064483) (lf 532513) (lf 532513)) (node (lf 8486466157489704943750) (lf 819749693805723692) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835915945) (lf 8117513229723985657876) (lf 136904835915945) (lf 136904835915945)) (lf 3162411))) (node (node (node (lf 2751602695) (lf 3490145) (lf 2751602695) (lf 2751602695)) (node (lf 103365704237196) (lf 105557411659792) (lf 103365704237196) (lf 103365704237196)) (node (lf 62127843418129) (lf 954863182198259764) (lf 62127843418129) (lf 62127843418129)) (node (lf 1153054011731804368) (lf 103365233573926) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12013756563) (lf 119859854393360) (lf 12013756563) (lf 12013756563)) (node (lf 135801968320663) (lf 7600842270470639566876) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104419007622332438) (lf 8855392024062220468288) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9445854497302812360888) (lf 129757136912476) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51131384569869) (lf 837765199141748782) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953559227) (lf 837761893560385576) (lf 12953559227) (lf 12953559227)) (node (lf 1990891) (lf 7305757406889440149516) (lf 1990891) (lf 1990891)) (node (lf 17249018097) (lf 9003074068540780544074) (lf 17249018097) (lf 17249018097))) (node (node (lf 30239724199943) (lf 1116999922857476160) (lf 30239724199943) (lf 30239724199943)) (node (lf 99740291179273090748661770) (lf 837764093791649836) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742795) (lf 1540156) (lf 7315742795) (lf 7315742795)) (lf 3424567))) (node (node (node (lf 13624270987) (lf 3342701) (lf 13624270987) (lf 13624270987)) (node (lf 130853629149326) (lf 927847081589604368) (lf 130853629149326) (lf 130853629149326)) (node (lf 120410819158163) (lf 116553870311476) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315699) (lf 111062620389426) (lf 16846315699) (lf 16846315699))) (node (node (lf 14295474325) (lf 864780749122306076) (lf 14295474325) (lf 14295474325)) (node (lf 66524816023593) (lf 819740899189112860) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398212635) (lf 1117010363385823308) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250203) (lf 8117513246216660074546) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914654638221) (lf 100066497314868) (lf 103914654638221) (lf 103914654638221)) (node (lf 141300197728441) (lf 8855274917277769089064) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241477) (lf 9002920912068589207564) (lf 15638241477) (lf 15638241477)) (lf 3227913)) (node (node (lf 8486322024707362447522) (lf 981901280086278228) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 42336231399437) (lf 7822347323339725979692) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429734148749317144652) (lf 115460666966066) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3195205))))) (node (node (node (node (node (lf 548869) (lf 3162439) (lf 548869) (lf 548869)) (node (lf 3825541159) (lf 1117010368419266646) (lf 3825541159) (lf 3825541159)) (node (lf 59928820162629) (lf 8043735273822407524396) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429734148748914294828) (lf 108863999754296) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (node (lf 30240126951443) (lf 113254932774928) (lf 30240126951443) (lf 30240126951443)) (node (lf 8929188018558074372242) (lf 954876376337989684) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528306044981) (lf 103366441533496) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 3691175955) (lf 107212853313564) (lf 3691175955) (lf 3691175955)) (node (lf 12416639145) (lf 8855274910680699322396) (lf 12416639145) (lf 12416639145)) (node (lf 121510733439179) (lf 9150539936938691559502) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846332093) (lf 9002857885863061717048) (lf 16846332093) (lf 16846332093))) (node (node (lf 121508719730837) (lf 116553870114851) (lf 121508719730837) (lf 121508719730837)) (node (lf 565315) (lf 7896071247040891846696) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 8707854071681992327180) (lf 1892455) (lf 1892455)) (lf 3326221))) (node (node (node (lf 1597579) (lf 3359055) (lf 1597579) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 837761893560287248) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12322920481182758551622) (lf 7084387489496965791790) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16175194343) (lf 120959433146436) (lf 16175194343) (lf 16175194343))) (node (node (lf 94568470126724) (lf 3408255) (lf 94568470126724) (lf 94568470126724)) (node (lf 64324987412501) (lf 6420223628153316507676) (lf 64324987412501) (lf 64324987412501)) (node (lf 7852433477) (lf 1116992771199696950) (lf 7852433477) (lf 7852433477)) (node (lf 8121147447) (lf 127555966140476) (lf 8121147447) (lf 8121147447))) (node (node (lf 12349259924) (lf 864783491727163427) (lf 12349259924) (lf 12349259924)) (node (lf 11585104750433446215706) (lf 8855364982673246896156) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 6241820701) (lf 111060070252556) (lf 6241820701) (lf 6241820701)) (node (lf 1153058959936684220) (lf 7453376421863937851452) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1319055) (lf 1116999922186387510) (lf 1319055) (lf 1319055)) (node (lf 1026937276495052932) (lf 8855401018067335692328) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129454243881) (lf 114359142055956) (lf 62129454243881) (lf 62129454243881)) (lf 3359007))) (node (node (node (lf 122887) (lf 3391835) (lf 122887) (lf 122887)) (node (lf 1417261) (lf 1080958476085461008) (lf 1417261) (lf 1417261)) (node (lf 1071971074416623758) (lf 1116988373153185838) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 132507192107241) (lf 120960372670546) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10035389081661512728588) (lf 105564055535632) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 11437512781245968695318) (lf 774704902915325980) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 134704470204565) (lf 927847081589702720) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131065) (lf 127556905664586) (lf 8121131065) (lf 8121131065))) (node (node (lf 12550627467) (lf 837764099630121004) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026781) (lf 8855211866882985787432) (lf 35738222026781) (lf 35738222026781)) (node (lf 942115) (lf 115458116829196) (lf 942115) (lf 942115)) (node (lf 140754267586798) (lf 8117513256112264724548) (lf 140754267586798) (lf 140754267586798))) (node (node (lf 319523) (lf 927848738507571264) (lf 319523) (lf 319523)) (node (lf 127557309087940) (lf 954857684640104492) (lf 127557309087940) (lf 127557309087940)) (node (lf 16712016101) (lf 127554489745446) (lf 16712016101) (lf 16712016101)) (lf 3391789))) (node (node (node (lf 145138219352068) (lf 3309923) (lf 145138219352068) (lf 145138219352068)) (node (lf 129754989961356) (lf 119852807651344) (lf 129754989961356) (lf 129754989961356)) (node (lf 1728595) (lf 954865381221548084) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 114360618450986) (lf 7852679219) (lf 7852679219))) (node (node (lf 29139004465171) (lf 756694358065217564) (lf 29139004465171) (lf 29139004465171)) (node (lf 1107986125593821334) (lf 819740897712701468) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 118211594469526) (lf 9150566950839874437184) (lf 118211594469526) (lf 118211594469526)) (node (lf 2056315) (lf 8117396152626348228658) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663780156267462668) (lf 954858784151683107) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559213) (lf 963862685005807656) (lf 12953559213) (lf 12953559213)) (node (lf 1597603) (lf 7674728317161321299980) (lf 1597603) (lf 1597603)) (lf 3195139)) (node (node (lf 100617059377319) (lf 116553870311491) (lf 100617059377319) (lf 100617059377319)) (node (lf 129206509461643) (lf 864785691555921964) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846266603) (lf 1720402) (lf 16846266603) (lf 16846266603)) (lf 3506491)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333122668064743462) (lf 774704900767711248) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 59928820162573) (lf 9150548925446248644652) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175177957) (lf 129754720993336) (lf 16175177957) (lf 16175177957))) (node (node (lf 42333143965709) (lf 3277173) (lf 42333143965709) (lf 42333143965709)) (node (lf 102816619585683) (lf 131948912148496) (lf 102816619585683) (lf 102816619585683)) (node (lf 6241820755) (lf 981901273039798324) (lf 6241820755) (lf 6241820755)) (node (lf 13724904574675183108148) (lf 114361557975096) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1499287) (lf 954848888547205148) (lf 1499287) (lf 1499287)) (node (lf 136902151184553) (lf 7822284264148849655836) (lf 136902151184553) (lf 136902151184553)) (node (lf 1126020867820241098) (lf 9150666041026793046100) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 17248985325) (lf 8707746009480191049784) (lf 17248985325) (lf 17248985325))) (node (node (lf 8117414157133615939732) (lf 131952334995508) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1614019) (lf 927833887450169384) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 103364025614356) (lf 6912794663) (lf 6912794663)) (lf 3490065))) (node (node (node (lf 1089541) (lf 3539279) (lf 1089541) (lf 1089541)) (node (lf 129204361732267) (lf 954855485616750608) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912858300615) (lf 8855274920576303972398) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943791) (lf 111063962566726) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154255887) (lf 89620666875920) (lf 3154255887) (lf 3154255887)) (node (lf 64325524299797) (lf 756690504405811228) (lf 64325524299797) (lf 64325524299797)) (node (lf 51132995510293) (lf 9150666024534118629430) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 111063828348996) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946378259) (lf 92369916100648) (lf 1946378259) (lf 1946378259)) (node (lf 103916399583387) (lf 9150539909450900865052) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733455517) (lf 127552744914956) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056891) (lf 8707854098070271393852) (lf 1056891) (lf 1056891))) (node (node (lf 87971266216078) (lf 927843788759089210) (lf 87971266216078) (lf 87971266216078)) (node (lf 12027736546106338197510) (lf 9150666016837537234984) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196222757368004648) (lf 129752305074196) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3522847))) (node (node (node (lf 4765048839) (lf 3178845) (lf 4765048839) (lf 4765048839)) (node (lf 59927477723149) (lf 864786790262095888) (lf 59927477723149) (lf 59927477723149)) (node (lf 62127843434573) (lf 8855392014166615818286) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057856721) (lf 129757136912476) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5570453523) (lf 113260637044752) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957911) (lf 8043555121041219354652) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098995421161226388) (lf 1080969471202000960) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905775554745) (lf 120960238452816) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1286173) (lf 107213927055404) (lf 1286173) (lf 1286173)) (node (lf 35738221977645) (lf 783718699239850024) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990885) (lf 134149814779916) (lf 1990885) (lf 1990885)) (node (lf 8658034753) (lf 9003002007648207601732) (lf 8658034753) (lf 8658034753))) (node (node (lf 1400995) (lf 963877535526600768) (lf 1400995) (lf 1400995)) (node (lf 15570960582) (lf 1116987273641361452) (lf 15570960582) (lf 15570960582)) (node (lf 136905372803241) (lf 108863060230186) (lf 136905372803241) (lf 136905372803241)) (lf 3506479))) (node (node (node (lf 2885902347) (lf 3228009) (lf 2885902347) (lf 2885902347)) (node (lf 1360147563759845390) (lf 100060658843664) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 102157552558725185994768402) (lf 105558217064500) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577896691) (lf 134151828045866) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981046450943836164) (lf 783715955829489692) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524279136309) (lf 927827290380206108) (lf 66524279136309) (lf 66524279136309)) (node (lf 712789) (lf 1080977167783411788) (lf 712789) (lf 712789)) (node (lf 13946292525157864652858) (lf 8117477217419641045042) (lf 13946292525157864652858) (lf 13946292525157864652858))) (node (node (lf 121506572230805) (lf 963865983540641827) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581121) (lf 7084369471799921393704) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 9002893890470824935436) (lf 7852597349) (lf 7852597349)) (lf 3318163)) (node (node (lf 127005875314855) (lf 131954482479180) (lf 127005875314855) (lf 127005875314855)) (node (lf 1053962173196812426) (lf 9150449846254446313516) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943787) (lf 1998964) (lf 16040943787) (lf 16040943787)) (lf 3408193)))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (node (lf 15570641062) (lf 864776894657298448) (lf 15570641062) (lf 15570641062)) (node (lf 59929625468941) (lf 864786790262145070) (lf 59929625468941) (lf 59929625468941)) (node (lf 1080994218402152620) (lf 114361826410556) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 81000834017453136196747268) (lf 3449251) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1089973376620322978) (lf 1117005965339246608) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51132995625029) (lf 1117010363385823284) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662549) (lf 129754720993336) (lf 16443662549) (lf 16443662549))) (node (node (lf 12282159239) (lf 1080953531236483100) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 9150449837458353291292) (lf 1531963) (lf 1531963)) (node (lf 1126020317460381850) (lf 81373255860236) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17248919741) (lf 8117513249515194957880) (lf 17248919741) (lf 17248919741))) (node (node (lf 270363) (lf 864791194952532022) (lf 270363) (lf 270363)) (node (lf 1613893) (lf 1080956277062467624) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 115458653700116) (lf 15638257831) (lf 15638257831)) (lf 3293461))) (node (node (node (lf 1409392645) (lf 3227987) (lf 1409392645) (lf 1409392645)) (node (lf 102816082649227) (lf 1116985074618007568) (lf 102816082649227) (lf 102816082649227)) (node (lf 114912858267791) (lf 7896071250339426730030) (lf 114912858267791) (lf 114912858267791)) (node (lf 8855513644349823500462) (lf 134153707094086) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706443) (lf 107213926793232) (lf 13892706443) (lf 13892706443)) (node (lf 1499191) (lf 8043537106642709839900) (lf 1499191) (lf 1499191)) (node (lf 134705007206611) (lf 8855301948771138011194) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880247) (lf 127556503011396) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107127827) (lf 963877533915988008) (lf 6107127827) (lf 6107127827)) (node (lf 138001260044443) (lf 6715389554328785485864) (lf 138001260044443) (lf 138001260044443)) (node (lf 761937) (lf 93467883945996) (lf 761937) (lf 761937)) (node (lf 974959) (lf 7674755369545411149892) (lf 974959) (lf 974959))) (node (node (lf 270365) (lf 981886984287633466) (lf 270365) (lf 270365)) (node (lf 13893165191) (lf 783720898263105580) (lf 13893165191) (lf 13893165191)) (node (lf 16175145191) (lf 8117414150532183326740) (lf 16175145191) (lf 16175145191)) (lf 3309863))) (node (node (node (lf 13355901063) (lf 3408225) (lf 13355901063) (lf 13355901063)) (node (lf 130304812884139) (lf 1116988373152940048) (lf 130304812884139) (lf 130304812884139)) (node (lf 62127843434513) (lf 9150666020136072118318) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153054011731837160) (lf 134156257230956) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161191059) (lf 117658683621392) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 6862972507520915324956) (lf 135802102669463) (lf 135802102669463)) (node (lf 5839151127) (lf 9150512907644345892928) (lf 5839151127) (lf 5839151127)) (node (lf 136905641238713) (lf 127557442535506) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 33537050976269) (lf 1080958479508570156) (lf 33537050976269) (lf 33537050976269)) (node (lf 11658617006051033448476) (lf 8855220874082240544808) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1990887) (lf 7674674273965792755724) (lf 1990887) (lf 1990887)) (node (lf 2105593) (lf 8707800062571324244042) (lf 2105593) (lf 2105593))) (node (node (lf 56628003282983) (lf 1080971125838446656) (lf 56628003282983) (lf 56628003282983)) (node (lf 58829979639883) (lf 8855256905078282829868) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 134151828045866) (lf 1925227) (lf 1925227)) (lf 3309875))) (node (node (node (lf 11476770955) (lf 3195245) (lf 11476770955) (lf 11476770955)) (node (lf 131403384938639) (lf 102259682131984) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605092925651) (lf 1080969471201902644) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880275) (lf 103366038880306) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295408787) (lf 878301993364799516) (lf 14295408787) (lf 14295408787)) (node (lf 35737953542185) (lf 1080949679992504348) (lf 35737953542185) (lf 35737953542185)) (node (lf 1794139) (lf 1080980466318344268) (lf 1794139) (lf 1794139)) (node (lf 2056379) (lf 8560226096787239862322) (lf 2056379) (lf 2056379))) (node (node (lf 88521223348365) (lf 1116988373152940067) (lf 88521223348365) (lf 88521223348365)) (node (lf 1441222253865304096) (lf 8855256902879259574312) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 7852564549) (lf 7748542315054057996300) (lf 7852564549) (lf 7852564549)) (lf 3383707)) (node (node (lf 127005338427527) (lf 1080977171206242382) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535388921869) (lf 981879282807177260) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023324234301610) (lf 108863597101106) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3522881)))) (node (node (node (node (lf 1335431) (lf 3375437) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 1116978477548142608) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114897932) (lf 1080959575597154350) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584211023) (lf 134153036005436) (lf 7584211023) (lf 7584211023))) (node (node (lf 85771370446980) (lf 3309947) (lf 85771370446980) (lf 85771370446980)) (node (lf 33538930286643) (lf 1117009263874179088) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327135158293) (lf 7822284278442500816950) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443547861) (lf 111063291478076) (lf 16443547861) (lf 16443547861))) (node (node (lf 12416458901) (lf 774711505823563816) (lf 12416458901) (lf 12416458901)) (node (lf 32439015923739) (lf 981870486714155036) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241869853) (lf 101164465455116) (lf 6241869853) (lf 6241869853)) (node (lf 16443482301) (lf 7453367414664683094076) (lf 16443482301) (lf 16443482301))) (node (node (lf 188431) (lf 963870386754863158) (lf 188431) (lf 188431)) (node (lf 11953940565910645915652) (lf 7896161319033439420456) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781927) (lf 103364025614356) (lf 16577781927) (lf 16577781927)) (lf 3440925))) (node (node (node (lf 13221601413) (lf 3424599) (lf 13221601413) (lf 13221601413)) (node (lf 8633913991695816810658) (lf 94563100622864) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 131405532684431) (lf 954858784151928878) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577312605488510992464) (lf 120960238452816) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 927837190347636870) (lf 100066497314832) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 65424767508503) (lf 774704901304713244) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470319253) (lf 963872580610654266) (lf 134704470319253) (lf 134704470319253)) (node (lf 9150697582724241866934) (lf 127556637229126) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550643867) (lf 94561490010147) (lf 12550643867) (lf 12550643867)) (node (lf 1126002723126591642) (lf 7600833269868454576168) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 876645) (lf 107761535320076) (lf 876645) (lf 876645)) (node (lf 2105583) (lf 9002920942854914785348) (lf 2105583) (lf 2105583))) (node (node (lf 1319069) (lf 105564055633984) (lf 1319069) (lf 1319069)) (node (lf 14027382981) (lf 837764092583641132) (lf 14027382981) (lf 14027382981)) (node (lf 15638257833) (lf 1359910) (lf 15638257833) (lf 15638257833)) (lf 3195179))) (node (node (node (lf 2751602693) (lf 3514795) (lf 2751602693) (lf 2751602693)) (node (lf 129754989961386) (lf 5100699664) (lf 129754989961386) (lf 129754989961386)) (node (lf 7583965201) (lf 1080963973643681844) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011597586640) (lf 108862791794726) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 14161240211) (lf 131952334995472) (lf 14161240211) (lf 14161240211)) (node (lf 828762948696850582) (lf 7822203199355556839452) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 135804116164807) (lf 9150539929242110165056) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315284664) (lf 134155183489116) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85835946946058649289785356) (lf 864786796906020910) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 103916399599773) (lf 864783491727261736) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925315) (lf 7453331359479384997900) (lf 1925315) (lf 1925315)) (node (lf 17249018049) (lf 8117513262709334491216) (lf 17249018049) (lf 17249018049))) (node (node (lf 56628540203047) (lf 113260637044812) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233316286277107722) (lf 7822257251347178405932) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7315742763) (lf 1605700) (lf 7315742763) (lf 7315742763)) (lf 3178809))) (node (node (node (lf 11476885643) (lf 3285391) (lf 11476885643) (lf 11476885643)) (node (lf 130853629116558) (lf 954868679756480528) (lf 130853629116558) (lf 130853629116558)) (node (lf 133605361377491) (lf 117653516156980) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309182643) (lf 114361155321906) (lf 16309182643) (lf 16309182643))) (node (node (lf 14295408773) (lf 878307490923020316) (lf 14295408773) (lf 14295408773)) (node (lf 11511308765289750364200) (lf 7822239228152575868956) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 12765696388745191374922) (lf 1117012562409111628) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 16846250171) (lf 8560280139982768406578) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506840682637) (lf 102265520603188) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115490054304) (lf 9150422822457658785832) (lf 106115490054304) (lf 106115490054304)) (node (lf 16443613413) (lf 8117504218126684389388) (lf 16443613413) (lf 16443613413)) (lf 3293449)) (node (node (lf 8486285992611741450374) (lf 1080980471888609364) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59929625469003) (lf 7896134299634698403884) (lf 59929625469003) (lf 59929625469003)) (node (lf 13429734148749317144620) (lf 120958225186866) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p38692 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x58a3dac5790b2e409a3c6c75b0e511aa622f81bb0ea21884057831710aa216c45288870f4e1f2c451878d110a416c13780c70c82190c10f858b009601ac01885df0ada08a43e287c110a6224c3b688650f6a003c2a481e5020e1aa40d08739025a1b9c19e505b8c4202bc136505986d21d6c1c150578ea2117c29d505581321cb4028802ca0a71f4c3c95051a04e1d5c3a3504f8da21b643a3504d895603c2825c071044d4126116822f07dd1f4e44d87d2a08f38ac2b98e2c82571a4c2b44127824e0694095504581c2122a821c035073a01843bdc77b0ff9410601a839ca07f0e4402980bd077940f61668cb4a077117c2298a86a0731d448029015206f1fb481ac8a50f9540ce29d81612063215c3cec8a10f3940be0e1902d822204a2815c7510c3e10b4814c6431bae209a813c6f30de215a280cc51f17ed029e2f686368147028c00980a683ff07340ff4f5780f20fb265ac1cd19693d0e76883fb1d8536066c08f4320323cda6c0cf5707fa0fec6c04f579eae10546ba50258be20fb41f480250df215a2811c57b0d361752810c57b0dae175280fc19d018d407637a85310e51406e0998504a033100c1fd8d66a02f188432150158c4207541374765817a1d92809c07907dd404637c847b0a25403e8078f4308263602807c411082e359a806cd7f1ec210547a0500b8af217a430b5009837a4004803c53b0fea217642f885ca00b0bc4800500386ce1c92800c1bd06f13ffe0ea862104de067c1644ffd807a03040164ffb821e070c18181289ff31bb409c83249fef1bfc7fac6250e8d3fce38087469fe316ec36d4fef8d361c9a7f6c67f01c20a620cac66f0ad21abc35041938326068c0ca4fdd8a923f743024feb854e12cc06580f29fd3163c02783b09fcf01fc2ad85590aaa09140a1802c8ef722743bd4fe58c56196a372c6f70e8d1b86372873d0dc13f8e3ac87229fc300c420780c501293f7e40487fa9fbb21d444d88629fb712c43474fd98bbe09343004795837e04923b5c8010ed61e540774fd7813a05ac0bb81ae9fab0cbc0d74fd3873a18147e7c7ff10f3224c43c47bd9f9e1ef27e8c6bd02360b8a409c8131f9f226c3fd4fcd8c9a191c3a34fbd8cfa1c0414d4fb98d7a046c2744fb390fe1e527d7c6cd0da61d1a7d6c6290cb53e8e0d381a504fe1d141724f8b8c5609fa7bbc6f50a25201e03b809c8c0f0e4c40346038b2e08441698055040114fe303853f0c0534ce08f865f823a06ba32cc6590e7e197a40dc5dd07fe1812403c5f501060fb2068c6ff0671030606980d1035d0016019802f0162017c06080051f5a0e3c40d8d33074e12346c58de51f960efc6f788071bc1206e40d8de49a6716046f6481b878a37aa271c4e30d7d201e7de8fb88ed31f4c44d888c800b02bc060805f016202a4019881b1b163e8c0028fac8ecb18d422240059a661d946f2838f077e00bc6f0872d000a36fa3b2c247005e027c03b87691bca15b41df8de10b123ee4403876510d61b142d74d33805e3f2c2fc80a71a2b06140c1872a8f7318d4224472d82d605dc04c81af01a21ee2395c72b0e761cb23dcc1cd013e00b40b581771eed001e0e88f8a8007001c0018fae8ee73e540d741e38ee61ee2002c007000a00042c781e3075e1edc407c853101d206e060805f016200d40188033005e3454691838f1f66206c6994fb39f663e9a7e1c7390c86228c6ebc8a51101208e44d881290131d9440347bf910e208a3b4c02f1f96375c7228fc30f7e1da44048fb9077e38da7e5c38f103537462ef85dd1ba13f2644d87bc9f8f3ed440a4fb3806234a42b68031006a348c0038001077e34942c483af0d8a201c44d886b0b5e16247d94fbd8d8a15bc7de88069f8b177c7d54fc3800a000c2ef82269f831cfc3a187249f7f04440d74fbd8eca3eee435888d1f6d20e63b588389f73001c0008589075d21b63b4886c9f6f16bc2a1868a9f6b1da44044fb3877e34927d8c6c51a9d3ebe2ee83dc906f205c44988369f4737ac7d18fad806a377a7d5c8750c093ea63b787c49f4f00d40188d231a520f146974fa59026226c43a47b3913a1eca7d1c3c51bc9206e2c184c7074d1dbe3b7881a8f63226c3d847df8f62226c3ef4fa18faa3e7e44987c09f3b162c2d74f9b90b63e66443878c9f2f045408c802c8227045c089802c9f2b0434085802c9f271bd47c8c1410a2532d602c820086b70d6c3bbc1c107051dd631084590ea202bc0dd853b10aa216c3bb8775108a1e344428505018e100c3204ca381aa0a625bcc22d04f92dbe5b782f905d60bdc5bc4b6f96de328c1768b8c96df0bbc17d8b6e97d7346c6f6824d1b952f865f5834f06862f8428d8bde97d73e4465a83490a362faa65ac51b19693e465f48f8f869232ca7c6ca9f09e22a627c5c0d50cea0a627c4c1a5035206427c3c1bf1f0b043c0944f83827a05041f74f099f063c4c20a8f089f07100c1fe8f0e9efb069c0d581909ef707342ab8291040538467088f7d1ef50a7e7048e17053e37ea7becf7d1c3d3e0639d82310679384670882ab053e380a7bfcddb055637ba7bec2a11be53dee7028e119c220a946f84f7980a23dde02a81ae9eeb1cec0a585129ee70c1c08781269a2313cc2778d109ee300fc1d34f6f807a040a7b6c491094236f27b5c033006234527b4c24f049634da7b3c24b1b95) (ReplayFast.packedGroup 6 0x31b4049911d8262059288dc5291909446675a84091a91445e2038d3ea22b0594818853aa2271bd428a51118fee222a887c61f0c85443629d910b90ba2222884c62b04f9441e31a827ca14f188c1374dbb9b76429a826d04d0c8544167cc87a0a20703f409150dd841637aa852ce971cc63a2482f8d3aa1471db43d650778b2a41a62bc85d4a0cf070c1c250618342218a82ac0c70c8241363c8888aa09715e485a50498c521952821c3b309d54106314865ca0670244642502b9bbe15dc6f74e6b9a963b841268e6aa04b02d413c500f8c5609ea806c0e10cfe0a6a802c011003a040a7fac1cd21493fc601e90549faf00f47eb4fef8726428a095c57f02553f4e1c38fd29f6f15bc7db47758a3a1dd2160c1c705813fae0db90329fb70e1c8214fbb8ade3eea455c1cd21b922a6019904c914f15cc7ed48a5a01e4032451c453205522862019068913f1054833489d806a41da44dc6f31fe91ed60e687b4912f0e1c8304893870e4102447c5e32095221e1c9904890bf1d54802485387264092425c03b1fd51fe63578ff087c31d5c7f7422583920892114c1c90451089e0e4822687bb0e2c1f043ab87120eaa1d8c389076107960e381e4851b0e2c1ee41cb83960a321cec38707390e661c3839887430e1c1d04471871a11c21d6c38907590ebe1c483ae88db0e34236446f871a11ba3d3c7f90f4d1fde3fc87f68fa31fe43e847918ff21e420d0c85f03411e8e42f87a2904b217c412482d90be20b23f5c85f10951e3e42f878e801f1fac00747878fd61e1a3c0c7eb0f011db6429876c8f0b214c3c2483b90a620ea442c887110920ae443882a8f93221c3e447db912e1f6a41fc897107d211e45088469043228441047e391421f8a3ecc8a10fb11f1e45087c68f5f22943d74771914a1dc2422c8a51089209e45288268fc322943f0487f90fe223a428c87f10a11fa643f87e8902f224c40b478391261e0a421c89d1085152644d85488ec7226c3b14833913620ca39cc8ab0e71219e453873890c722a439c47af91461ce2377c89f0ddd152643185488f5b219c2a441a18f5a06823d5c7ab03411e9e3d781a08ee31e9c0d0400f8ee2003a3b6c76d001d1d9e3b3800e8ec71d8c00751018082130c1d343df87160f7a1edc38b07b511ce1c68472a1b70e3c86d4f71871e3dc2850c1cf214142561ca9094a07b168481e50578376415a87fc7552001418e2f19062a08b19fc82250138726404a7dec1d11f793d5e1c98f569fd30e247f44f938a623e4a11ec1cf047909060e78240847f073c11f50d187263dc21d3c38f074d0fae1c983ea87d30e4c1f44ca383a2328a241c395090508060e6820083fb07340fe4203839a080a121c1cf04850a560e882948533074414c448b872a122a242c395090907ee0e681fa853b074414e429783a20a5a14dc1d1053509160e78244877b0e441de43ed87260fb21f7c39307dd12261ca84889f070e4c7c150cb8722434284fc30b219542060e790808acf159c84f5059838241627f6c1d11fd9180e0e686029f9701047e550fd8c56197287dc0cb0516414c07950f981ae040a3d4c7a9034143de06b80c120d640fa87ac03b073d43ce08881228fbb225c3ee50f180a206ba3b4c769051543be3158656a1db043c18a8126a1d706fc09150e9827e062a873c39f21cb200c44850e3819642c2870c1c30705437e3cb8890a1bb014486781fea1b716041d350d98c12183c2b450d782923dda86ac0590799434e3a38277035d434602c85a10779433e05c80b500590e7e1c3839ea19b156401081fea1971acc864c10f05c540ee22c903aa18f36ac75281571a913e060a38f809b77124c25584a71b75431637a85310e4d121e1ca8486a187044485450c1836a0d1c0988162a17f06dc43081630f4b1fe43d250bd82721bb4234c4690a053db637b83389b233db47128d910936389a85dc6270c4a15a285cc10f05bd42de42c8895912e225285ac5970ba935f61fd84151af942ce39e87410e4542c61c3803b01e232d41cf44878cfe121a857c395071e133a856c13d0132062a855c7590c261c92854c6b9077213aa853cebb1b62127476c448781c2121a852c7591fea424c2b450a3879a0f4421783bca1430e4c2fa8568a13f15640108200a13b068c84dc1a9024142663ca9097837e06a40c7509581ae1222849c59f0b361d1a145c1cb051542461278d1aa11f0e5406b8486a11b1bdc19d4f6d9eda12bc24e8e4699833344591834719813fd63ac8ff4a1170e5424350898b1201342d78063210f21cc3bfc8530efd375e08782e490d307342cb81fc8f9702bc310875108be405432186699bae1f2a2c6c0af04dd0b062c68669058215240f281e310d1421637b833ca10704fc0c850818bea020c121507f9a6e34f41258d4ca0fb09ec83dc6330c5e15a283cc4d509e90e6e1c3839aa0eb0f441e684350779417e126905ea0e741cc83a8d6b07f6361a83ad07320ea0fe46b650778ae20e7a83ac3ff20e735ec6bc84111ac941c6206840907ee3cea837c0c51a7541b63a0873b0dc541ae08884e8a0d310041fe8f4ca0cf00e48305065834606a40915063839201c411450618aea0e8282fc4150aea177c1c381c900d600e411487bd0741200e4298802a0bb068c0d481288f2f214c3cb4cb5900a1e663f5879890cb168465a47c181da)) (q (ReplayFast.packedGroup 6 0x69c8cb51bf834e0e0a8dcc28f005946c633c86bea24f052c84250338456421264cc13b027a00b2649c2e9043931e608884ea98db0a6c86447ab9f321eaa630c847105130864408640979f04fc8424af98b4a0f324c8c621015e20bc41387910fa222044c849938c4202bc42a885b206a3e644428991a0b646e406347738e7a1d04394472d8f0e21f2165cd491a7e0fe46a14253904e10aa128ca6b03762be41298993132209445b68c790eaa40cc3968bcf059632143b9875918423184292851d192632647c981410dea407428a847b0c123d5c86c80bd21263e2a630c75904a62db463c87550376264c4c88ea50a760d1442d8c6d1f3204fc37b908d018e1ca439380a90cea3e2c84990d898431d645e78253184245741a28c6d027e1bdc842872900ee1824120477394d62f3c165825316da31e43aa81bb0a3205cc29d912710b60d147cc8c6d018e469c37b908d0eb242140548c2100ee3e2c31580a10e8e005416d867905310b2e1298b6d18f21d540dd8d3d068a31b43ac813f0dee42341418c852362146429d885910b61f747cc80c7234e02a40cf8c211f1618ac0e987470d460b6c1658c608e5b40cc1298af904a22db463c875514d606ec4c991bf013602646428773238614ec804885b05d23e6406391a7015230847c5872d2131470e129851d19321d64309901c8ee731e43aa8993132214640b9817f0a76216c7cc80c701521dca819ca6b2066021c8df51c1837e420a8dfc25304a2184c13351bd8d6a1d1a8ddc3d52333188c2154c9b8df60cec64bc6790e8d2db60e088878ec20e0a3e3c62304d9094653581bb15f2094c64d8b6d192e221c5e78c8508ca18d405e827d043e346c03b80a1007a094428c851d193205040df818e84a317ec82b88570f8e0942443cc9714d606ec5b68c9b15f2094c4c9899120b231e464284650c6a02f413f919904fa31b411688872362026c12c872d0e5646ec292851d1926326434f86971f26050437a8515214211f40fb802ca3771d44129900905d242628d8c2531a9246c40c94c9794d6325c819d033179d46e61268640992f021c53581bb16da326c57c8253190a119431a80bd04fa455c6368887032646c46f44887817a18d428c85330a62415c6498c99110e215422488450766325a8ccc13f23311dbe3b787aca36f00e404b4b6d96da30828dad1b50826100475751b59d6a0ff476251b38be609128d7c6ff06792db664d862114d602bc57c875120b231e48d780c70f123e643c790350fe622242c690ff0c86074c17485a50412086c5b651afa0b231e43a88621010e46bc5e791b30c82220444590350fee416c124912ea367093c126912f206e416a8d7c75104a646bc82b8519032632148d8c52501fa324a8d7c62110aa216c81a888520b6190410f85f904c546b6057862120a946a633786a0a34b08ac8ab81ab21092be66428af90a5229ac04781b3234a46a48d2825323571d8487051a998f21d5429d885b1f32469c610862b03661d5429d885b1f32469c6109127018e0d4c1a380a9179e455c63651a7815e031a8d2cc8515f214a4535808f0366326c232905710b63e648d28c7922be031c1a98347015202bc5e78c6d184218d48ab51a584a6468e3ad90e0a34308ac39d873f067a06ac8ab519f90b6221442a90350c42405c8cec20b0b19466e7bb8fed211946661159197a2ae1d0c19e51959fda0cea8c9c5eb047d46463b0865ca31f06e40489158a31b03ec07a802ca31742740c6518983ce0b940d68f8aa30f061c093518584420c9a8c1c0fd024d46060de9126a2ff11d4835517d90da21da8bdc08d22e945e61748126a2ef09e413f862f048544fe37a913ea2eb02bc11080c720b645ce81a8788a2e31bb41ea8504a2df08bc2fb516d816610b28b5c76122a145a63808516a2cf174432e5151838645428b2c1b708be023482b912d10b606747cc80c6a2c718442b45161834e06b4090515f88be449a891c61f224545760579158a2b700f404f515986ee1e8406351558c4245528abc22b04f945568989153a22219028a8c30d0709453e0a58514a29b1744820514b8ba219628a4c1390dda0c9a645c165220a031a129cc8b0eb2094a8a3c1390a0945160d381ad0245325e85e8c96a03f407c0b251438b2e07fa8a0c1410a2944fe23a850ea27b067488fc61f0855322e129873f0e761d2464d8341190a116438c875b223e31e457c81bd224e0d8c1b583770a3a2f3c3f98c990bf622140a086410a2a187c31090811916308405e827ca25b06dc896513b837e03f40c651398162187c3208889105a10b41d483c8a26f052c3808514a26b0ecc22386458e8a13aa31fc6450e6218fa899c1b70a7544c60da912aa23f0d040db85290a76449c42b8c790f3a447a895c75306ed094e1298c848f431e3c3fa425386821e841b48c7906d62f3c0de875506ee1fbc3e387f50f1e44c464d8a6b0122116c0638253016202bc2fc912aa26317ec129809114d51f261bb82530f921fca897c75506ed446e30c84488f432be488d8af914d61e84642512da0ae40c40b247a1836e0d0422d808f224e31e41b3835d179e31b409881650f421e747cc87c910ae031c1299057016202bc2fc8c9b2257322c61084631fc944a60728122a24f1d548038376a24b043c0925123816210aa890c8850c85447e1b3835d179e) (q (ReplayFast.packedGroup 6 0x4d3e576851f19014d362c09100a69719d414d5349885a4d1e398853aa68b21fc345534386520db23e3c0b30f8d4cee99d853a9087210c3fe50018eaa4004917c0b30c4648ba3c1c7830ef94d063a9861f0372115c99fd12106f14cf63a8845f20ae4cee885864290cf1bb4433920ea6731d4c1b95121a2421fca99bc0d709154cd606b8484a08b0e5482253338bd20fa2998c25b01454b862ee91b58aea4b82165d1b505954cbe68b8da507fa3682996c1c306220e12995c463088d4ca63ae86e28dcb1d643725327860e0b92829c0cb0cce0a9c0789053039532161cc8c850b59082636482090b5d3dee1668f7b05314c962cb9302a5bf01b420092de8a8b1514239532386524202990c75d0db64c7e3a2865488db4ab4236531d8dea143a98dc4f919e94c662f5861691231e5c448868ea62f17a41f653158d8a1a2a989c241262315540ff530f8bea0fba986c36b04cd4ae62ee863b25714c2e7dc8298a6130d8c14d428d80da177414653078b124c1602683aea6070b3410053018dee1c9297fc58b24314bf61538d1c8f6716242d747678f661d9a97dd2ad08dd0a36201828ca5f30b3414c52f78222139a97ac41507393d6e35e8f5aa5e700f408180a580460292978c50721294bbe3aa853a83b7008c05041d9838e07640ed90a2a39306d48e452ed819e19b423952eb87f6177430252e9801a072a44cc7f711314b9e0f18804a5cb006c05052e3802a008c04f52e187423f3c30052df89f20f7a437c81710dd4b7604b872d10354b6e7e3828ca5b319cc84552d78ef60e7a96ac26704ba17ac12252d3806a4af23dec7bd07394b463c092caa59f49c4334858c8d1b2004333887f0d19438e25990e2a59b19cc06b84bf21154b2e0268062a5930a5c14a8557258f007410152c580ee0912961d2bd07394b062aa8202a57f17d40418244a57b201495dc78100c54ae61fa8600a56f1dfc03152b58bc60a32959c011074d4ac600a83a6a1bf032c153929121be22a2948c56f054e4a42957c471255b20e4406477582721bb43ba50898ade1b1484452ab81660682954cfb50ecd4a463339290a54f1d8c3bc8062a54b168402c8202a547173436d52a18bd2404a94fc01b013d4a768e38162a53715f48805299885e181a94bc50720254a5603885e307bd4a4e2df8216a5231b14255868ca51f160c2608f70853b038433f829ca51b15f47b8528b8cea0a5a944c06b012d4a1e1898128a50b19cc941c57b0d414a060c28f6ea4ff01dc11e527d8b1249ee02683b0a4f31b1c12852778cda033c238527596ca0bc463952738ce64252938c6210c8149be3a9915983724562936c1cf039a09ea935c75d0b9e195a64bc67d192d49a6353828505de0b125bcc02d219e2de2933c08f03660592932c6970d3e41ea931c27d04fe08bc0f58568a33302cc8cc526188ca0f4292fd06b24bb1cf43a28656a4b7070c1bf5259809600d4031877b0735495e0a587010a2549563ab869b0dbd1e863d08378a4a70d8484252518d760b9a927c51d07aa11347aa524d8e7e3de413f51c5837611548e2524b8d5604241645249861e4922433c7e310cd49263af8384a48f3e5c2754ffd80ee073c7fe5245a1223b82887c5ab221d3d6e08d84ec9e7741cc4508f3b082a3d6a06dc0df01b606ba921c191210604f412152418022006c0524a9788b6113454b523f827e06ba8e8c0bb0c52474291ec13f0679341e6838455153d4776120862d23b948ee31a80bd088d4396872868aa4730f0410b51ff821247fa8a4c221229148de9058e10a46b0c9c91a8376a25f08841a286ed027244bc19392358fc61fba919c077246145368a68aa2a46317ac120522fa06e09b25e7c363179d48ae0de912ea28f1bb48a3514d8eb2112c9158a9108aa4534678522b8896113422d914d152d2a8e9158aa308b22a42916c13f211948ae22d845f1a0129ce1758a72a453131c35052278cea1a82912c1b920b61d4c81a87ed06f1488e0468d1aa44304cc29187c0a3e31bb48f84c218f5e308280fc1b30f1e1e8c80f4f9b9f36031a819c13f2065470e3a881bb2385487e05c81f304fd487607b80ff00593dd639d8f748f571eac063521b88ea13a290ad215028a0a5290cc04b03c9480631a9200a42b3fb490a8296a42f03f40c752158cfa144a909c82b10b5484616f86b70535483e1428ff8a41b0a14192520b81aa0a52904c11b09d5481e867827ea40b0e541c98510a4070a1473b5201817a09fa8f8c22120b647c419351ff8d560b1a8fec7652102441a8fdc1490a2947e63d3882ea3ef0c041c291f58e7a1cfc8f551f38f461f9a8f8c7e30f99201e01e8806a3df00f404e51ed8222410a8cac1e704f609e43a291948edf10b421585890ede0f7a8f5c1e704fe46560d682e49eeb052c8ca8f74a3d311d47dc51e7826a0c928cbc359232d441e05e9106812b02548f2c7871009321643687fc94d7074c2d2821a84a329ac642845b04a1478e01f90daa3c31bfc119833ca3bf0d4c8e451dd8bea11128edc6130cb547661db8442a3af1e740b251d59f2a04a27a1cf431d61474e2a6855d0d41453e120823d0bea453a8dcc231237147461db8446a39f1bcc12151cd837e06428e5c84710ad47261bb8165238f1e8c3fa51c58162031a128c2511bc9470e30f80b120a946860df818aa32f468411583830346) (ReplayFast.packedGroup 6 0x41d42cc83cca96f098c19d8244a96b166c10b54b38a9a18daa58c69f26fd52be0da83512906471c0af4c6ba95e2bdc1a38c6aa95f0d441a18b06a95b1d0c39f949ca95317b41f653b780ea01cc0d74a2da76e52a451654ab807e0272a0cc27304ea50627ead48d28723f52a54c44d1455529e06e832b052952962f78240a9470a148ff54a18a522e42a4fc07f035d52768498202a9370a6c17354998bda3d5aa4bc395071e1322a4ad1f7099d524e0e781d113a24ff44d454918ba20f32a47c10505cd52362f7823ea91714a47f5548983aa492aa43c73f0e8a4a8aa42c82d0fe9520e0da835106e952060e68212a8ff11fc835547d88fe1a02a3dc5570aba18daa3cc52d202151de23f8f92a8eb11348dd546ba8ea2afc1a38bbe9feb1d0c3a290bb1fea073c0e8946aa8eb0d441a18ac2822f0b8c170811703fd51ce0a38240a8e32f142268bc2a8d751ac173546f8a522fe2a36c1a307051f06098834b0f8151ae0d4833ea8d31d0c39f853328cf1a5c39154658a522f0aa31c5ef26c9505608d9414a8c340347dc545fa8b64dfaa0ad0a9282951762c885d4a8b7179430b54598766511a9c4c6312711513e189944ea8af484c21354558ad2514e1ca839109c9514608d82e71f7247de0e883950cfe15a2180c30123ee079c7d1544f8e7e1d142e986e2a89b0be459a544b8ce61a82a24c47720d5511e23b84e4a88b11dc7dc5443860e080aa20c011040550fe05f81aea87b06dc50b5007837a0d44803543b86c61c92a11c4eb28461392a1cc07b048131868b88c61237550de80684cea86b14c48a05433865208faa18c11b05cd4ede22d93b6a7cf15243bc5177a7ce45da85fd0bf0a7550b622f942ca85f0c1436e542d88a62902a15c74d175d36666cc94271ca950a67228d95054e37eaa13c2a71c0150961fc8d66a8470454244542183520b9a88ec1b7069a4472a0fc5150a1e051484550078a52401aa0ec755200f401c9de541b8fba0b22a0cd3ed035d505e19981aea82b4824a09c3b30c6d504606e81ae9e133c246ad8d5307f63552a07c3fb112d50360a5814309110b9608d82e4a81706249bf5409837e028aa03c0dd27ed501606d848882d321148b8416782ce065c0b45403811e2cf2a00d0cb207e09e29ffcc8908aa29a2536ca6d05de29729fdd3fb173538de02a82009b2738dc6c982a71bed38f603c80a09a6340341734d019c5634c41fe8e3c99f734042788cfaa7fb052c19f4e219c4238f471583f91c9d4fee2268b96a7f301640ff53e7816a4f9a54aca95089a2a3a9f6c1ab27da09e29fbc32b05354fd639f87450dc54fce30181aea7d34354100480fa7d22f641758bee8f6f1edc4078fe8a7e300f409153ef880610aa9f6c32f00fe45da9f5c32f04854fa617782f917a14af602592bca7cf01dc13c53e586ba0a6a812c4310c0e40929f1c53301454f8631a8464a7bf04c47f553dd8312028a9edc0db09154f6639f87450db54bce0f393269c4f10c43034e21a5e6389c1ff8e20a5e70fec2088e3a9ebb11546004d279a4e38842018d229a4f10541fd8d269ea306149794d899ea23d741fe8d88a04b18dc81283eca7af036414c53d588623d5a871c2a721c54f4e06e8298a7a317747e953cf801a025a9e6c0cb05154f2e00d8240a79309cc11f53c78276038a7f8c1cd1fe12de69368b78a4c741ec9314fd38aea3f4a9d6c6b527594f162b9868aa5c30fec97052cf8c424b3a8e1c457238545563a99154a2bb06e48ae539d894e4ec29c3c59127394dde0dd9386a5d7147c9bb4769854e1da295cc57525d549362b692b8817302e492651bb816646ea8b8c13922e14f0e0dc91a6a2bf06ec8af53c18ec20e129ccc11727314efe1a99130a5ff082c97f5327821e4c9a995c629265540ce1b09032913f0e1c44f489d870e2272447c1c9111d4ef63aa8372a46709649195273897e49ca8e8c46323a14eee00b801921754ee62b88892a76f11545c753b58bbe089a9d9c4a9073d4ec62bb839ea75f141c1f753ad8aca158c7cb802d077613aa9d5c0c10205482635e9208a75316442c98746a24f08ac89353a780ee01cc13e53a58a76484c21653a3804600540bf809ea20706fc88153a18e8a1d0c34090baa73f06a40d2818ca73b17942bc8568a737014c0d7539983da0b929cbc20d1bd510a6058845508514e5684993939ef208029c8cc9705354e3e0e683910b42409a9c6c343068e2bca159c28505654e2e2fa80830a620fba9c4c62d0ad14e1e057845f1f36415a8efc1b70eaa477a804c75520114e1605884570c3e10b29c1c0810a160fba9c0c07704854dfe39f87430e454df63ab86daa65b1d7c996537b8a3a415a9bcc61f26794dde099816482c706dc0b14165836e0592958d2b109090a2e333828aa6eb135493b537389e22e7a96fc67309154a466828455153949d693a8c5c8a8b13e42a292de8ed3032c333876925214dc61159252a6df0d8c393536d81aa040a9b5c5831ee14da60c191eea6cf2f2c28f8abea6cb01dc120531b892e0fe498d536385320cfa9b0c02302054d4e2119352a6bf17ac121535da3ca0e729adc51f164547e68fc842aa1b7010486d52ed89f24bb29acc67526af035414d5355859a001a1d5c809106611c4237854307aa0eaa9a9c04f0b1e0eba9a8c1890e490f6e2ee83ff09f20f6a958c54f2561)))) (q (q (ReplayFast.packedGroup 6 0x5686ad0827aab5b325c14b53f3a7e63e2aad5c01b016a08047c555a984aa028aad3c67b0cee1d1aad2c6b50e8e19ec27655a3816a09f2ad0c0b50485567e2cb8200a3e70a148f9559d86222c8a338c6710cde1d1aacdc6f7067d56663ae8fe4a14f02cc85355978c4607542c655958d5e1ab42b454db8c1a536aac9c61f08ae190208dc6bd023556461858dd6ab1f1ac436d558d8b9a4ca2143c287058d56162dd9584a8471bd4378874126fa1a6c34c94230772409aac5c69b26f9562630990eeab0f0f9422455858b8e409aac1c7570e45405e1d9923aa02b16ac3a580af202e19a480a55818d264df2240c6b109d5019e240851680cb019c0008064aaff3b7c2508ebaaafb16743a354c58a9a1574a62557ba0ca0632abcc0fb01ea433c0d7813d2319531637994c4aaef07341405575837254b296fc4d125be132aab9c1b906ed55c631086410cd209ba3d0c7a1018d3e3e7c79571178e0d0c5ef5571869e0d146334f8f97d23e3c639553baa763ad476f84b31b5555be22b926ea9d70744085810f29d555b675a8ed5093a36aaab5c5f107d1066e3f887ed0fba1f840cd82c6aad314cc395556786ce468aab2c7430e76195aab1c7430e76454c32b54618b6e170c8134d31a8c23f4208dc11b24123ee49168d30aac31cec3a086daaabf1d04382937caabb1d0c39d865aa46b17042da90268333043c1734197868a08843a98621032e09b40cc819d2469065e3e690350fc61fb419381972255556e3e391992ab320b43e751538b72171481343738ea6454c1b955578af215542f3904f0ba955560d38f8aa6771d440db933aaaa705640ae8d9e9e170e4478555118a4e146c58953b380664eca897c1bd225d51263249524a88f17e4a8854358d6a511a8b6c62322d94f262f793c8a73b00d49ce53f98dea50d29eac6b528910b9635e82e4a45b16849fc51398bda4f5283ac36324593cf622b9138994f53ec83a4b7196e2329c79e8cd0994f0bc417e8ca69e7b0bd464e4d55881e0fd46aa4f159d2e3a2420a8d3a9e1716642b44d819b023cf4203840f07ea35926abcf151aae101c2078d529aaf355c20a8f0a9e2b3c5478784091ab54d6e7e7839899ff4d6c67f4e1d8d8e1b247714dcd9b9a3872aa8c40507e63aba721d5371c855466a8c84a7095236c2aa7cbd503aa2ee2aa6d28f04cd3da65f8845317f137367b48dccaa9717b41f4550997ce54245634f3daa960fdc2048f3caa9735b41f88d7a9b9b373469055498b2218daaa3c5790c2d5516587851f19b53d1625184a11e893b6e76d8edf1d021da46d555438352144aaa0c3f91ae954fe040850d029954f66158c35068e2b7a873ccc906a62c6a709ce131a411a462bb803b0966439c3485533881a104c75853fba7f61164a99553baa7636c42568da0aa7712c42578ebaaa73166c0fe552faa5e5412886c751221a1902a95d52b2a09545ea8b8b8aaa6f34a41268dd296e32e645c082f316e13736126824f1b9954d68048b80aa67114c5c755318b3210d431b552fa22218f2a96d12b2a574444a8052b580e24ad270ac495094a3d8a6dec4ab0946124c6de4e139c260ff470a5529a1ae4c5aa93cd1b1b1605646f455258b02516a851c04f21453466697820b1a31548e32383d0aa430edc1e4551faa3a08341038dc6aa3b370c1058e0c9ca715d42b88e52aa37166c0ff50b1801642c2a8ccebb0956368298dd0dd1b7d36a66d28dab1b424c6c6d440a5802a02926e2ce1b04163712a8bcb7d068e2ae28e4c347239154563a8933aaa2709cca52443b8876029a3b3c0cd0ecd397e026804b1cbd29ce33f8a72aa2315d48234f679ece3772a87c3f5080e3aba7b3cf671bd939b61248f691cd944863a991212261543628f8cf4a39304c48e44f139ab60fdc789550b889e46eaa84c34706a62f72a83c0db0909058e099851f02c554163a98378aa0714a46a442c58d4e0b12a80c7530c81442e885863ea9ff1e8c0af463d8ea618f2a7ed111225551ce7b69473211953ee1c8838f079953e61c8838f079153de07084cea9eb08ac09f835f067953ce115836104bd53c606b8680a8271664a0953d3867a4f4c19c51f386963fe48f99220a9df1f6c15954ed86d64072a2ad44928a953ae14c85631f2953a60d481ad010a3e52a64c5ef048a532403d81ae8337066c192513b8a5a1c8a88ac0e5024d41ce0a0913a9e7706ec88a48a1a0e63cec450841708263cf288ac08f0a524452a72c29500465392a73c1cf04b9079602781e4a9cb0a5400e94e4942b0d441a18a14a9b718542b454bba9b62a0a878d4bb21e2080a803c755200d484e909853aa9cb02fca0854e387664822539c0e1091129b65398a6d150929ce53982f905e62962539ca7304a1538622f845b199d537e1b3878ca0071d0c39f9002a9bb0e9c1e454db88b229eaa2cc74528b24e22a6cc0d70991535e00b8025013d535623283c8a9a70edc02d529f80224a7aa68d2e30535519e3a1873f28cd4fde3a282e7035e50449fb54cf869632e2a08c0d9282153361af8262a99708c40425437a69650daa64c07f2965531e28f8ccca98b1a8439154c38b320ef2a60c675053131ae6358c77196e0d2c58a54bf8a3e339aa5ec74304aa0ceca5954bb80aa52b2a59c5ef04891fbe2a594b28fb31f643f75247a8a6491aa4ac675292952e60e78260a0eb) (q (ReplayFast.packedGroup 6 0x569c24456ad86be43a2b55c3032171532e0a394caad5306dc28f90bead4f1474294852516555a962f285e70e8d50fe9db943ead470ee4a28c6bd28a15a863159674ad3f13cc5b2569da0f615a42f5827ca82f0b64a0b569b952213cc54456998e061c2426856978e1e1c5426856958d66495277bc7651ded3d767ae8a46ad1b4804a54968cad27559c18a56919dfa5a3e0708fb8ad1b181c13d568b845e097ab44c1152689394e3ab86e29c5719cc2444e299ca638ac2b68e28ad0f1a4c34c85689e4b116c5344db9837e55e40924db59e4a36d42538db89e4b12a42558f24ad0b48043035683816a02040d7568189e613bc5d453018eb64c02b3fc5f3067559f62ce86b1077959ee28384ceacd317acb3455ef87220ee4af7567989e63322b3bc4f1199559d63ac865cace7099c03b825eace309a4916566f8e7a1d1432e566d8c26097a974c31925d208a2b34d35f047e01ec13f56218c52530aa18c6b10dc54d2676984a71d614d1635884e8a39704cc8e55311836e147c29d52f18bf61164294910ca35317ac12c938098b71154058934885eb0bd462d50918eb243ba83fc45d24e13c060878e369cdb0d04736907e9dff42446f64efd8d7a50c277dc1c3224908262c582089ddb012c776446b809a0e34404876308d649f277bd621219511b6236927c811312540444ef38862029a778c30725493bb610380629dd712dcb344e7b87de36cc9884df98b8256526d9d30f220e0faa41ec07d08660faa345c57b2351151e100886900a209f2239c4151cf2151c239840f0806105c3458ef51b663bac88084c31f964a6c2b5854f1df63bdc97885431de51a2e2018df908e636341e285470806105c7e580410d163c0477f85730a863bf425e80d7074e153c778468b9f960f1488084c30ad6153c9788e010a8e37f4701854389aa162436284930cca150c00583b1268a2032239c4730a8f59b41df8e7a8a8719942b984d50d8a11c4419888d0d1511ce239966f096a12346fe8089819a0e3401b804d09aa20f42a38543076220443cc8781001e03bc0448060907b033401b804d09aa11c4776883c875b013426a83ad08dd11ce201841708e6005401183a70a9a59c46ff93af1bf159c62398015074e15f4b3683bf2ce212546fe566d881e37ea239c40f1bf659b423983c5077e59c670080371bee37f402684d524fa03344088eed8f321e04077808f00c111ceb37847308063bb2b37c4171bfd59b62398403082e12546fe8ef19bfe3bb6b338df888e7100c20b854f074e004c23984ab092a59b477686731de159b62ae83ef1bfa19cc2838f00acd710849834473881e11cc70083c51bf511ce2a783a700261574330840f0806105c6ff8df91bf60fbc1df84f71bee11cc9d78dfc88e7033423992ad2c3159a633996678a0e1222b32c1e704fd598e0d681a701fe048aac8c6b32b2159862939008acbf0c3492d565d8366023c8d6565b868e44c2afec75f2bf9571604e8e42a39706dc28f95c72396140a11ec23d016e5712b2cc18f251e062ab2bc06d02ba100404b41e18fa6071c33380cb0a921d8c0f0828a9dcb0a14772565586ce221ab29c4572a5959462bf8616ac9f0d44128432382620c8ab03c1c12c0d59360a2847d0a21592e26096498b060e9ab23c3fd073539d67318e7506323a1ab22c5fb2a01590e25284a31b6155be058956eac8314741ea963f8a76472c282563d8e660c921c0c76107011e3637b878c9e77116c79d563b86ce496ab1cc2a71bdd442e22f910b20ad501605e95a7280958de3a6853aac6b08f4b19c07b293d58c617e90fea2f706cc8bd562f8aaa157414d8116937f270c4df802c9adb10342058d6cac5b17a41f74d878b7a17242b44407880e361a68fc24f1a3d58ae0e78beb129958a624884a71b09589e2aa854d0ba958962ac85510ba9588e2ad85530ba955de0e79576ac433ee4432561fa41248b4172561d8b9e1d7418486e2ac3742ec32b4d87872e229420484051b0d554e2ef86049a7b554c68b815b1a79428e0e390a2812b0254449561989aa49f2b0bc4592b8d5856066849f0cca11cab09c03f013d53be3b086568fcb53bc3f25611815e1eaab07c69d0d2a15a2b06c6330e8d582e85d865cabe30524af8560988960f22b03c365110d581603e83ecac0704448755601abce15a41f18514a38f0ecc8e355ff82961c0419d55fd86220e02afdc6b12085226644c86caabf319cc83555d9872615fcaec55f78b9a1972afac3b323da1d1422055f380820e9aaf8c145005957be9ea8568a38f139c27281ad0e8a111a1bad1c706e957b60d58516abd71bd428b5169829645a2af4c1ab0885579e37c86fd0ad10eb695683acabcb02041f755e38b261ad42b455e18eb2196aaefc03f2bbb01e404f55db8bce17a428755d98bd215a2aebc5550c2d57563ae958eaba7130c9b655d189724252ae7c4b925e121064198840ab9b01cc03c8444826b1ac4835406f9f9201bc11481350ec5572e00e81ed0529572635a8c7887bf17741ef55c78ea214eaa0ec1bd28395716a4692bf0889570e3498699271157063598746ab7f074c13f51638c16458a987c083261d56f62e085b50ad1076e00a81daab77005c01280a0ab733de410155b7ab6e28ec0498a12ab6f023c0488abeab6b1ae427555b3872a11e486755b18662473aad7c62b1f16) (ReplayFast.packedGroup 6 0x274c2fc88870a3653d44e684c90d362772212c02b0042009c00c89bf118a232446081bb11a214643df875902d225842b1802b11ba184c2af89d323760f546308829104e26ac42388550dee0d8429d87250e5e1d3480d89dd11fe1a6c83a89cd05321acc212455f8c2605a4013855f07260e548b4824504c1237646488c1037605a44b08393072a252c04891a722e61e241108827135646ecb5e48d1ad861efe3ac88c9004e006404f80a106d6184c3df89cd0a661ca437b89ab118214cc1c993f913a605a44b0851d18c2271cb5c81ab034e485a3dfc39327f2274c043816912c202bc0dd88c10f7e23164e38463116d1efe29091bb07aa20a441387bf108e215420c853b09221cbc27f48c18896117c22a89d7116e271a212c4ef084922de1c883932381221e0b489610c422324433c1bb08be44322acc45f0c851096a2989ce86b70e3c1c988a1138505a60b4842510ce221c82c835b056e00842ac88b7040223a49969625263522de1868563056e00ac14c80270abe00646af925b2c761c8412188ed070302745f5435b856e0d6c82c916b11d10d6e3b080210abe1564102820106b6559c1c0488790ce221c0b448b185aa0802443c75b20b223dc0e1963e90cf05a4212888710ce053c1c096bb0eb643840a78027003202742af838f07260d74390824313f211946c095c5129d159e88292ea87071d6c8334381804e157c1c193c10702069c1ae824322110e0e3ad85630056009c2af838306020a646af82431e7a442439091be87071d6c013855f07260e542b3838306ba1c34121924f2bda44222b3c62b034e35ec7c5874705aa159a443d56702d1219e010855907220e5443388e10ec222c430990ef2c760d9c44381a71f1608441008f5b060a236427888e49163219c470876120b2009c2af8019116e027445882432212069c1c1872117d522c643388e106ba46aa433c867265a2392433c7510a32416445881b72d762344229853b10ba187c1c883951aea231443388b711ba218c35386a511823d6c46c48dd87260e5437386ed11ba1d6c1b3946d0a2d219e6ba88c50ea2146482c88b1036e5aec46884530a76215c3ce8867223935d682c88b12d7623442299197116e0e541c9916911ba04cc3a88519036e14ec42b879d117a14641aa816510cf024c466435bac0e0d6cad7442582d235d489496b311824cb447286a722521d34b5d88d10ac600ac1c8839320b2488c45888dd0a3e46ac1a093e506ba22f4462828510ce3ba42128eeea2535aec1c7839129a935d60b490591ae907060e0836906fd3cf687782112b5d35d60b480270032027c6ba49f988aa117c4fc4d7b804e157c3a186f7048609f26bad171103e5aec1c783932252488c79e846508b635ec0478d75284a35fa79ec75b004215643098f3d249e0d746af8381110e4c0caaa524f80560084013855f0ab256bc121814d040244240d381ad070a0b548694f3d8c26009c2af86f70e16090c79e8886a4470e4c1ca931ca253241cab39128a2e30e3c1c988a1120e44a41b38266a253488c4a74f3d834e44226bdc3931216241c92789149abf1d6c1ae946d2119207e3ad915082d305a43158f3c82d30e541c9816913a645a44d596c50a322324b5d89c71386114479e87591f261bd429688ff0e8e145c4e6808f0262068c0d4881f13ba1d348948fea903f1ac427789ce82d35b1428c88c903765aec4e389c308a23cf405883d502d217e43df841d0122184c4a547bf903e1efc413885b268e10aa0b4d6bb138e270c1ea96c50a3223240dd84511e7a02c41c98169299a14ec42a885b104e21149f98f99085645c44a587351356024480d8d7b11fe5b041b18d5ea99b1d243a690ef0b9a27729f9d6bb138e0f544138845085645c439a89ab203608aca6688fe82d35b1446481bb2d76271c4e184511e7a009c00c80a1013e06140bf817302d243bc0918127035a4fcab62d6bb138e270c013801907265b0c04f855113a614741ea8ec4a9eb13c4b5b89ce82d31474b5d89c70e921cec29d94f510aa05a44d556c3871e0e4c16556c1849e4712b5fc5d329f53cf64e188c92d76271c4eb8457071e0e4c23287511e7a17e47a154978d36525ab5dc6352d755af68b489d2ad770e441c980bd08915ae61c883930c521122b5bc391072a4bda902c22122e5470631484408aa30504902419b9222066c0a089fd027e26cc0d5812d0aa2273446a8755037a1bb48e089f308aa59044f451c187220e4c22486350c5225b44ff877513d115465b68550a2e747148b987c68aa3066c0d5814113fa0e441c98551088627cc92789e88aa327fc0cd81ab11aa04fc4d9814113fa0e441c989e908ca1dd42a847b9817a1ee20cdc19b131515463dc896c8337158c2a8855f03361a8439596b70dee48f48e0872704b21d6430b56b78aa2158c0cd86a1140200ac1c88395053606fc0c78e11023a139c27889fa833748144fe856300565adc4ce829920ea26cc3768285072a57f409a89cd13f60bac1a186ab03364ef2b5bc7570ac600ac359909f05361bdc91e8729238248cc0df810f21a65642b5ac54b0aae16d4b0d467b8cf6120aaeac5cd2ba951361859124a47f2ceca268b489a4f06fc91f4d019a4e3402b59c1c30ec258fe18183849c0704e4b1f4d8d9c06366c1528d8c9c070a8c1578e02ad631c543848746ad5f))) (q (ReplayFast.packedGroup 6 0x4fc404f490b8b1e428a483c0351fa523fe25384931e8d23de25184a1091e3d2a47acd3d218d0cfe0e881cf0e020cfa478d4d729cd1a763a9933e8d2b006434a869d24c523b60dd88e188be46b2187c30f2c7523663ae90ee91ab149480448478eba4a8a414c2552b611f0629387c08f3f024406345638ba6086a1cac08d044234da1c9c7430e4d0e4601a92c2871f1bdc1b090aa86b71d04393419b9b1235f479f84031add05a6226835a80570bcc87f402788be1902010c1c32ca90066b5b80190336009c1c7839509de13c41c98a011236132c07282512446282c010834111c10086099838f0722058c01087552c125aa2010c79f0fba00843ad91510042070c0b4897b0ac600ac49e90cd0aa2269c087830305be4f941bf455185da52221c9c01909de066c1c9855112210e4e1c9851f0032009c1c883951c6213547234551804e525a1c9c393003213bc013838f072a132491189fc87270064277802724461a6c4fe4019804e0e3c1ca801913f6132434d819b122600644fd81b7072a009c1c784cb131a0394503874d2446280c099851f072642fc1a883550042559c4a94393871e0e44b044019891a066c489802b0032149c0818027071e0e54ab6419b90520e4c013819b2d7e154450189fb0a36211c4d08937131a0bb446a8311004253e4225900891ab009c1c783951e2e1244786484786163e1a0cdc0270726053c2b1802b09de066c4239309213d211e0138393029e158c015819b133a0d8c4d9829b13160a144b048298726211c41448bd8c3e594a1c9c027071e0e544a5402791aa5adc45e839309de23644ff8027003214cc04f48d9ad6e22f42778393004e006446c89e911da23c246cc39308b223d446c8519004e006404f8189030a57f4010917920112366b5b88bd09e2236442348f58726009c00c88ed829e027a46ac393004e006404f85332d6e22f41c7839111aa211a472ce891d1a0fec74b48bd917a0e4c0138019013d22f61c9818911e9072e33681ca916f06fc84d818a908341e426a80cf0cda2104238484789de13c4500482993f613cc50344d78626049a1c9c4d709e213bc45b83930a320e543908847117a23b42998828917b22dc26b83930e42211c27888bd011e277245ec8e5117a0082414cf9310512366299891a919b099c1308359048923063a98642916f135c28c84f113e253ec2d285cd13de230499e88cc87270e3c1c8839511b222dc1c9840311ee35a246cc391072a23644df83fd1b0613546b948fb86ba57f247bc4d51ac50e4e1c7839107260e544eb48b7882a0fec45b48d9871e0e441ca8f4909aa3cd245bc39107260e546b884d51aed135eb5b84d713f614642798a07116e244c46c89c311ed23661a088fe916f135c47a89fb071e0e540c3871f1b75135e4b284d7140e1d3447a88d91225135e47a89130a321b04afe80210a5a280c26b89f513c222da47ac519071e0e4c1ca853327f227ec4f58a0309e6281cafe802111ea22dc4fa83d51e52124478f48f58ac613cc50395fd004206fc0158027003226341a189b520ea0a64a75830b025123c6299890690530e3c1c88a0113fa57f441488d58b9a0f32414c0210eaa06f44ff961708b2215442d8827108a3e6444288f111aa27cc89e882891ab27fc1c783912d7625b446a862115f24cf2478c3d513e65aec4b688d520fe100c9e148ed8a3213bc2788911123657f401081bd0eae14b434d891511ea0d3c1a189d311da23ec1ea86f712161c9485596bb0bf224644e388f0937f0e441c983951eb213547a94847908e26fc1fe89ce91b327ac46c852d140604cc28c838f0726023c22d8feb01ca42bc38d8d0091ff23fc4f0c351131927761ca89dd09aa34aa4eec3911a49275e79c84d51e65274e1c9839513a6135471c49d387220e4c71749cf871e0e441ca8f2109aa3c724e6c45d2cb9271e3108459221922de46c915f2302281422588b6917b0d4445e49c3871e0e44b049180937f0e441ca8d5d09aa35824c2d29d2ae5253e047937691cb57f4472484787220e4c1ca8f2709aa3ca226bc133071e0e441ca81b709ae27c434d95fd099e00840728755130a0d44b0490be89af06dc099844d129e008442395fd09ae281a4a7c44d07aa06dc09987550a762154422894f104e20a24a7c755036e0e3c1ca8a070d36133c07290bf06a2253a423c169004257f44bd48298a0a140439a84d5084d135e1ea91bb0c4602cc41491f9108e135c28049ab8d661b7a4b2c38f07261c8468089ea92c30e441ca8dfd09aa37da4a7d6b71319204e278825085c31acc17041cb819e0c640e58fa120c50a36409828c929703f426548ffabfa008247bd32d004123a67de850e91c30d448d1802091bb1aa422f919e91a3133c38f84ca91931accb0e48c5860e0a62460c6210c3e2594b5d89e0910f3f7c1cf47bf8aea09343008fcf11251dd63a0873b0dbd07962c781e48abf1d0439244258bf22faa1adc51d18c100862af922313a60d6c0438169084a275c4b088c900560084013801926ee14744df455f86b6021c21289d7119205a44b0851926ed0d6e21289d7119205a44b0835b0a324ddc46483950eea274c7c9855e8eeb23243df84f702d2258421289d71192146482b8855206a416c10f89c30a6a1dd45e789aa8f7f14cc2afc9c3011e23fa1adc42513ae0e3c1ca922306b6) (q (ReplayFast.packedGroup 6 0x146c82c8b87037a1d5487f87f510ba14ec8668b9297532ea407e89648fcb1f949074df39c3e0a9c6f950d9817600b2867c3532301433622d8a30a18f116480350bf8e3e19cca06908ca1774954ac5869b209e391c9bf50af8af612fc33986d70d41428e25f9284a13701e483ec03f014141ee2ad85970b2a016c01650798e8212e425f8722a0e71bd43925067836e4bc2831c4b9211d41561b581928f6f1edc0f245b38ce612ec84545b18b2e07342bd86d31f5e19c42f985688a7b16cc29e85b0a0a300cc031504d8b3255f26dcc2f7200d006600c8db8a06f0064b4e502780325a1a7fec01929b53fd600c96b49fe300649034df9803237e26c3c0191b0d3f7e00c960e9fab0064b004fa18032579a7cdc0192bc53e5e00c961a9f2b0064af84f598032582a7a9c0192ac5326600c8c989e9700648a94f49803256127a3c01928453cfe00c92349e7b0064aca4f39803255e279ac0192b853cce00c94609e530064ade4f278032458a790c01923a93c7e00c94e89e3b00648dc4efb80325162777c01927113ba600c8ff49dcb00649d04e4780324e1a71cc01924c92de600c8b789c6300649314e2f8032463270ac019243937f600c8ffc9bef006483d48ab803222aa6d9c01921b1362600c90ba9b07006483e4d7d80323fc23dac0190f6935ee00c9050825700640954195803206526bbc019204d044e00c81129aeb00647ca4d7380323e5a016c019005915a600c8568858f1fc43f687dd0fc20b1a6b8c6071b66552cad14d6fac7237626b4c2e113d60dac47c4d6389e2235a4fac54f13e91f060db87c093670bf44d948ff894623fa460c621118135861b091a49abb00e4b2344078896101a143c6f52275041e083828693e750644f949d380ee274a69ec62b2cc934ae1818efa828b06e4a824067828a019a5b6c6ad2b0120a603b88289403006413488b9219d27ee0db90be93eb155ca4a49f38bde3f524e9d4bd28c526ee2558e1492ff166c87848f18176534a190d1072801081e6df82071bb50c7e019905284d70b841b589bb06d222e44788949116a06e405782e106d6074483a836912920d0445c8947039a36fc6ec826b03aa0c7c1908a05128923c6170836b1172074483a89bb0442230cadd8d1b012226b22fec5750bf9238645c897f0442250209cc13923e10b866ee82e111e223841a2834313a625024bec45b11a9238647088f105c2274c4a48349130123c647881d1039e3db417089a913a627ec4a348f185c22db447842e191e24164170492588ba02442fd905491c3416447842e19a5622e447082e1068a0d0c45d8941131e06f422f86211402541417489f312fa00ac2b1825085c3238469581d1039e3db445c88c3137225fc0dc8621069e117c4a38a012a0a0be417582e091c334ac0e881cf1eda22e447088c3137225fc0dc8621069e249422f894714025412470cd2b1172073c1a28343117625044c789f511c134ae0e881cf1eda22e44d488c7130227541a4894929ce097c04385f911db1d4447648e1837a539c12f808711c12be6915903704dd27d63a8898e91e323c44fa4a0583a207343aa922b0fea1fb40d08a050f5d282e28f901a93eb07440e78f6d13ea37724a6c08f129926ee0e78dca932b024448146698c421d4482d8669004d0b864ca82e1137528063f988850fea1e3c45c81cf2a0228049e14a078686281a504c7ed206a1fd405781b90b1a0b0c0d04a0785d63b92170c1d1039a0c241704a058d46523a501cf9b0a7527fe0e881cd13fd23862fc88e0940317e4043826493ff0c1417049fd83a20734b5549ef810e27ba4fdc34f12fd27e6012856107da27b428e852914124fe448b49f593ea27e44a3835511f127e61a4834b11d527d64a0897f069a23ca4f9c1d1039a42e2492c2f706862492240c111090125760e6931a92b31d4430f904d23890e061238025039e005c1c04563839a158a45cc95d117225644b9846493e3147c8c0499f89d6267a4b9c1cd039e403a4aec8b9039a073c807895c92d3566c1b6495d917225646f2895d11be11544fb496382623cea4aec8b912b2117c4ae495fa2be46044aec453119d18f631e91112671256e17e85ab0d3922f60dc88bc92b302f431a957691df52e4b1545538ac2154c30b81cf2b762faa45cc96312ba256c4af88b912b2460428c85290a4a1474477896920e625ca45cc96308b622e24eec61f08a654024acd5bb13ba535c4ac49ef8bf252e24acc9590c2652e24e1c61329ae52e24acc95913ba23ba4bac459283925664ad895f12ea25641a889c322be22e24f5c1d1039e0d847b645638626158a4f4c45913c314a48c049dd92ba0dac6ee495d92b6257c0e881cf06823db44ae834312b1275e1b389d3839e59b24e7d6232a3d271e1428dd892b71d6c0e1838512b226fc4ae830312b60a140e88dd8938714a44b142c7ac7a0b1a4dfc1d1039e0d747b6433f82960cfa4dac311205d26ce2d5898a934f18d4a5449a1946e13c4518499d80321a6c3a0958526f926362f99364931706f4229861f0d3925ee03c915a92db1924328867092cb13cc9b9496186c6063a4a9c4951bcd252e2b88dea8ed700ec3b5493d88be298a49bd6431b55246e22f8459147d246601d80cd0ed71dac1cf49158dea42521fcc3f92aa23b141f88eb487f33b0c76783f91d61244e8ad90f29223) (ReplayFast.packedGroup 6 0xb8438e87130703118c7d6404f85c21c7c38e804f0702535c47794b911d622d41ecc08f2a05013e170836b0e3a013c1ec855312ad0f66170836b06d211ac3a888b90c420b841a095bb0aa623bc1ec894888d70b841b5856687b34604aba841722b90f5e0dd80c685871d4432142c19166116c497404f8896000402781e383c6237c22d89ec83c7117c22c88ca826f24e422f88b2809f18a4170871d2bc10006027800108b611544ef404f919e000422688ca80030b841a088b9026e18840f180af02a60004aba926f12be48ac57c84170fda1fcc81a888520b62304018804b0bbe09340274153837602bc3a88621105e209c4c887d10f222154440905b04de031c29d92710c86012c01884170bbe013e2b6820b0c0a4adc43d4001826e078c3e081bb11721d443109123270a013ca3a84db0002443427d84fd0585000645c852b07ae0f641c581c50002415c9bb937910aa00c4026856d0b1221143028fdd10ea1ba4037846b0a05000645c852b0a3e13ec27e8153037622e405783a90ea222e431081d1039a00043218fc31112220435184d9255640d408282c104dd00062d2856d0b12257440d887510f621dc404878510da4a242d7800109e20ec2295c3d903761d44310905b22e61f3c81a885d110214ec98892710c8600c42b692dc89b7078c0dd81370ea218e445c81cf132614ec27d84fd02a6021c16184652a6d0b0e1d488b90c4207440e692cf0c82308444486a309b24aac08282c185860b9c4cf4153837622e405787510c4247144ac87ab0f12169426d90350f5e257413782c30f6d013e0f181370f82448c0dd88b9015e1d4431081530f9e222482d826f24e2190c2c585a50ada013c16092950cd6206440a899310a221b429d895d0a5613cc2d742c187fe100c9bb404f917202bc31087cf04de4e14027905b224601c43a8888924e2190c2b6838b058219ac3b7c529129d19aeaa98fa525290b060a788b90c421d4444486430ada16942ef87cf04de074401281c5002e091c833824d013a1dbc68e895d0cd60b0443147c185c222e44e2836706d20d744a8890922f626ba0a9c1bb117202bc170878f018e054c4e2836706d22544046890882a706ec057878f018e1d4442e853b22464e1403684010f82136c27781a102a614ac427882307be4a5433447c1815e18843e08881206a416c13792951f8e3fa23e0c62124e2190c1ef8fc724f9078e09b875105c222e446781e3118e0da41b3835d115e22d446188bb036e04c411087c70f9e21743d1882d25564c443e0916d020a136c46d88d30752235c19fc47509cd078e46788b9026e1884170834112be48ac0de952d0fea1fb43f9882d206a22148cc87c711820f4c1ff856d03c622bc19f851f11864a5411088231f89159e2a988b4872b22e4057862105c20d041ca4425ac4625721cad57513de49ba19fc14f05c20d0445c8025039e005c1b0835d013a22d4463842522a904de4dc8395026e35a419f89d713d626a219fc2e10682460429489eb135904de45c87cd015e0e5409b82e106821f8c19f88eb11fa1d548c78902867f06ec17083411172159c19f808d234e3e643f9922b13521bdca49456785c20d0428f8567230225223f1c1370f9a0e5417087e306ba23e23f1c1bb11721f8c19f808d234e1e243c588270f3a26fc4d789b722e6466447083d3101614a44d6480b8dea0b841a0816502ce04b407685150a5a26c219fc947067e25523f1c2e10ace0d744a3456783760b841a088b9011a159c8d347cd872a04dc17088af11860cfc46d851f06ba0b841a09181118d0e561ca8137138626e21cac395026e0b841a088b9115e233c45a81b702620884aad87c707a61f3c3e6885d105a4aac3f1916d230a1cbc37386ed0a76236c28c852709b6143c469847511ad0e560128137002e02744dc880b1172073c484839512a1202e170831706da22e440588eb102e1f3c853916b123e075440ec9fd1289205e3c7894d2389202e45c822122e602344ca413785c20da44dc82e1068222e409b88cf118e48ac3fa882d23320f4c0f1c2e111720d8c1b593f9118622d489788da826f207445c80af05c20d043aa813706d625448c789de826f22e417083410eaa457491587f500621fb481a882d2302053c311919922da1f1c853840100da04dc27d89d503c504de026838b05c20d0491587f70fda1d540dd88b9015e071439c84d91fd22044405800f102e4a5409b851b0ee2281450481052206266a40ec2e1068222e44e2836306d626a44a482212ab61f1c1e987cd27f21f8c8a489d083c700c404388b9039a073c8cc916d0f8e429c0389295103a078c3c381e5012e4c6c6f2864f17d527568cc916d0f8e565c94a92d1103926e64fc891713ee0b841a088b906d20d8c1b589d51372255c9158221245d27e646f89f705c20d048c689d513f246028c6c2e111720d9c1ae895713720234902517986d20b828b8c36b05c145a645c855312ae2524310869ca2c735d4091515380ae4e6a89ec5c70b7615a2899c7512265407e047901ea277052c3809257090e0cea894c69708f6132288ec08d22b144160a5919aa1e332640c650cd810617d41204961827e2582129c0c70e62094c3c44f85837e44925d4c75713552e7e2928b9296eb2d9c82c8b87037e2e7c17482eb1f0a2dd25cfd2cd1f262e945d4869b173e))))) (q (q (q (ReplayFast.packedGroup 6 0xf341e8846321953d0e31582691172183c4e24f31835a069c0944f0788a62a4a782cfa128f93abe06d908a9c9f1c643a34e358d761adc2b44df384d222e411b832f13d537567ca8514952b40ec54a4dcf84d222e4319862f1fbe4f626c7c75704d222e4367960d204d35a62f88746952b116c54a4d63991a0f32696c6cf0daa1d1a692cfed25ed3476b34827a99e317ac2b44cb584d222e42f58273138932361d9846498430cbc5adc07f26bd2ca638587170e8d2c7ea2d827e95f33d2c3944a05940a1b243638f3081e722440794a978de215a2504cf3d0db9281678386c51e0927f63038d8093f30b843ac8f330e4922c62cf88b093ef023458549ef992e0b6cb52856893db57ac29a49eb9aea06ba4efc7570e49275e0d581a7031d27563a0873b0db927465c684f1170d20760bf8173035d1dae10890b4801712a49d9876b100a002c40e49af80ee26bc8f7493d927a32424e7d10708c926be03b8fd702ee01546fe496d837e3efa436c60f0eb225b438189ae8ffb4e74362886d0ff90a4e1498568938b3cf46bd49c38e1e19c24dfc44908c9009636284a7004a4e7241bc83725d926e6a3d8e46936f1d749fa865c93634edc05049afa12615a24d6d3290dc215fc79e49a98eae26966bb872293470ab46f747959aea1e524cfc80f177a2f044cdc2f304a126667ca8512932f1c2c9d449959f42143a4c8c73d0e8a196a4c7d257257d237e2f588de93073b9432d4981992e0a624afcfa10a29255e37a814c92ab403489b904492a313540668665255e1f024a7cd251c6a09346e7494d9baa34b41268e4e9293051c0a1802c928f1b7c356829890db21b429e49459a7e3ac41fb8eae92833d0ca878ec907e23ae249dc10f035d052601181491f7a145a212c30b0d661d5c92a8e530dbe16ec2e385d3204e35ec3178424927337cc6c749359f36491a494c3292019249621790ca9247038433f92f8923f12e499a4095806a102404a49178ade3e72484c57721e923f615393cc909712cc4258cb5276123e69d5816b035d23ce262928091c71acca1748e187da0fac2f8851291bf095ca1948db84e652ca46bcb6f16b609441798b5e91a75a045d14375836a0d1c1ba90c0919f06fc8c548cb861a0702463d5a727b5230e79e86de917f17ac12b823f1177433489b48b5952e33c422a8a908a8715bc2a148b3818a10247ed48af82665aa2456c4f1191921de1e485950ba921462a785d4909f15dc871481d8f02414240dc5570d4120661089324902f417c18b836c902b008c121477b8ef64142405c01103fd151641188330a891f8e2ca83bc8f9b13543e092ad24ed1f0626a8fe8812b031404a47b78ae200ec1d0479195fe147c6544789965213c4597468f90464a52331c283213d18f6a638b0a8acf159c293950c8acf2c7c28d8b1a8ac715742a786168aa711941e7452b8b02185a26dc01125c913662e7821c88d71abc35687451e4e49aa212c30b0d665644371859703fe049c7c390048733122433986f10e4d0e5631a940485831d648ed426ba45a48220f1c6670ae6177c347888d1f921f4c9744137816e02ec70a409d897a436a027c6c50732009640087fd10fe21b47db4001800222ec00082e1004a073c00b804f128204dc4c0835d06d22384479809d011a34da09bc755128222e405782e10682260c22d918e809f0004027898f05c20d9c4c0836b11e604dc4c1404f85c20dac4e14001872a13640f184250002013c2318de508b622e44cc81d50581078e26d81d1039a3bf40f18d6311c5078e0e681d11dfa136c1ca826b03c624ea135c001009e118c6f2862908d6196c13584fd818a346a135c2e1004a005c12d826b013911ae26d8395009e07440e6873d0ec2066423544db8002013c314875d08c657da212c8b91166075445f4395809e073415cc5d1042d077e20b8eb8838b18a42319166826f1d4c170834111721174047915c81871ac436f404f809e030c09b8425116504de0e68217009e237c09b82e905c20d0406188e3061a231c99c87f1112a1fb426c82050e9622e431085a50c7a0c1c17488e3115a22e40e288bf0d4e077c3d786cb00ca176c331868727cd04de02780c3290207344e788b28187013c45c81d1213e22fc26c82b903aa376c18988b2809f07440e68137009e030c4d290b9060e109449d40c3826e07440e680c31dfa42e4183962312ba078e27889348187030c027813705c20d0445c81cd132e268c23581b905f20dc43f98885042e078c2d288c08187013c45c80af018620744fe89a30c421d2c0dd89251331030e1b382e0809f013c45c84d903aa030c15c8ddb061a24ba15cc4d903a20ae2061c04f05c2030c68d8091011e45e41b388ea81870b8401280172b760d9404f404f826e0adc23582e103a2073410b82130b4a0ba40f18395009e3764061828522d20d844d643958b4a136c68d80c3011e45a48b88917072a23f226dc2e1004a005cadd836b013d013e02782e103a237bc6ec8d1b054e362c0c194d688d70c545b78dda826f158c09b42b98572376209bd32d09b2074484f88b908d604dc0ea845f134511ae45c80af05c20d0426d81d5132e268c0dc846b0c420e54912952b24de09344a244db917202bc1708341125224e40dc846b0c420e54912952b24de093448f44d9839a36fa235c2f705d6248a027c001009e) (q (ReplayFast.packedGroup 6 0x2a2422f8cf6aaff5694abf54938eae524aad2c4a709463ad24a9c9531b1524deb21893709563b7aad1cb29268d17962f295469c3b387474a86c51d3156567778446ab2337dc13f55859a7e00dc6d055818072346aabecb9708be28aa229cb2108a62c6290fd21f16f155ee59085ab1645485e2bf870f242d55e64258dd8aaef33e45c885ab19ed396e2a595d687e33a3c7448e5b1d16398c1f88e8caac707d42b44b098b562c22a4dd22d0b420c8294ad319268d1e4e1d587929d973aec1fececb07fa353a7d4c88f1f524a52a44c6b70d7651ae793925c9ccb290c22a8bfc812f4a2404b806d1cc949b60d2818aa23b0d4c88e51a7821e526a0f1c2a503c5256622989589233127448c469580021a5281bc001206d1efe20a87be9e7306fc79c43f388960fca574cae928d5138e2ce84e295d30d3c5744f438c123d0a8b3c627234d44a613891669373191c4dc484b8076212a85fc4b7217d054e22f81529fe314b48944f53a4da3fc24b9c9731ea53d1e7a48f4693eb15744fa4e31800238c26c1c0011b05448e33e94889843115c89146f984ae3082033c6f900cd556e28384b50a9a0fbc011854f0911555e30786092aab00042b44985836626123dfc5df0f7d5546226964080df0724037510f8e96443a013c751004d5516b51920898b706ec62d52e9837e55ea2f2c5e52aad3c760e88f1c9f6f3edc53d4945a5d2251476183fd1a8954de7e881f523ed547e5fd84f117e90a4e016814382860a4aa88c5df26b5498e67584551511108e6f08de31b7e37942118dcaa22f00049314f41acee33426ffc2a51bfd0b8e1708e2f23410b7e17181cd05bd35e61f98f551afe0ff47a043f387e635e275cceb9222e0be4a318b98a22f2e0417d8cd09d732d84a318c6e881310246a691171a8910262048eb1082a3b42204c40f08123ae2a87c01b03fd5436130832904cd418e0fa8f8a8a2f145c831895eaa07145c25a895eaa030d8480688d08bff3f3c2ff42c7850a04c416354fbab4e13a2a7cc36104890a4e170829306794d8e011814726c553d630589aca9d7044423c54cfa99e0942a74c69f1b110a4e11982930675539e2ae85f327361d1a6b9cd7309d1525ea4b906aa4c7362493154db92fe085a9f8c07f048941c6a6482609af34fc48388d78a9af1ac472954d39e961d1a6d9c60f0eb236cc6bb91bca6e71d640e693729f8b3f143a34ff58eba3fd2a66c111067d531e3ac933f0cb552f6a088294a9733cf4ac554b18eb21ca2a50c62b2a71525e3a08fc4a92b3cf49be54939e7a47043818746a91f0beca318beea9130cb414b548781020faaa40cf7903fd51f61969390a8eb17344db4f299fee3ca2a36c6712505518e17b82fd04a1518637b9368a8471bd43a354198e861ca28eac74123a9303ea0c942309de303aa0cd4191815516633a8d88a6b715d49ad8600a8a713c4b0f8b42a88f38d42d15405a9625012a17d09303f950964098bc8a84713cca0cc4f118095016a338d88a8031a646c44f5b9dfa48b47ad426b84d63bf29fed35302454fce39d87430ca94fc67a090711ad53596a889544956f14742948ab6869b0d345754ae9868a0d4c5744339867a050c4c083389267257449943f3881a0fcc2028d64a7d759bc9be4567ad4e159a9f3d3e5155e149455953e58a4e52829edc74f23914e5e9cb8dda96df006c918416996c22d745b18b4b02d22da223cd5a52b6a15a208ac11508f10bd65b782f4a6a7015c08883bca63f1cf498f522f96e240022f1d22f1e410fc61f884238bc601c421192db26a54f362f9823ea78315a471a8c97022d242e1c4890aa0032e045c79001169d3c4e2f987469aab355478953a1a7b2195a978c1cf023a030402081af00b601fc01648d78eba195c31292f085eb235c12882fd05e939b629490089b9b39b46e6539b8b261afa9c4d5ab047d4e1e29984d0a6e707bc99f53698eb21c929a3cddd1a3609246e5533f8c12183c6bb9148a64b3bfc6ee5309a4ba4ca2978c627204e4f62976c7590c1e3d62974c94508120fc46a152e58076362a742d009199134e669c84731d094b769db9368a5a3137c26542e39c6a0b8a967c1c327814b1e71a90c88c0706b4301827ea56f17042da92ad8da235ea951c07f27d54a7671a82e6a4d7070c7fd905d244549968a28f8aa4c717dc2b45255a446084a927c07f048511e623c84e68df71bfc37d913c932f265c8345235a7524082917c03d024d395e2bb94471cad488e2cb95b891c30ca47f688e10bed487633895a7099d485eb528616a40f09cc10952058e8a1cfc36f51f9ad1e3f428f8c5952b69476e3a38fc79fee3f1a8eac5f71f3546e63a091b8a3833cf436d51bf8bd211226bcc3f11af146ee3648dea866317cc19851b98bee38d2380c70127f946b60c18126a34f18947ef9486a34b05c49db943f002202828cdd0d504050cc6198823ea31b569c845518b843a461610b8ef1079945e63ac865692cb34c486548e38ebe238a05fc023017d234e4b288d2a2e73de40fd5171a12656e28b4d2c70531393e3868e4ea2cf069ca1c85552b71457630487590c1e1c2c8a4ce350e8d43d613d827d00a23fa2871c0510401430643283cca0cf1d5cae0505f8c5609a445c875d1e7a1d1a7f4d09304013f6e16a87469f8f1bec2b44fc5a37a1ae42b44fbd88b63ede22a8cc69f3b) (ReplayFast.packedGroup 6 0x376a920cf870b6226444fe8da3219148be17a8d3b1d1e03144d04fd787063dfa6f8c1cf007a01dc6ba8fd693fb2d24403c4f1168519fe2e18383024e3cc42d8902d037e201c6f889fd05ca587c7e891f91f7219fcb6a953693fb27f41e284630c0e2dc66ed8d0116e137c62e185b7039e17ac32686470ad2569ca4b49fd822244d410f899109d60f0443289fd1f1648ba65ac3c3137d2d9e1dd805a9027204c5b349afa796450a40bc751115d16c62d893968f7f518ca478bc08b63049c10385971e0204a40df89af002200743df85c70b6237c42cb81cd10d2205c65a85468b63081c3df85b11be307342124da3a64a5a1c1b645b19be2081c2cb87bf0b8e3c0409481bf135e007400881cd024e21a46d185b1102f48143178fdf020516c643485971e0204a40df81cd0a8e16c440b8ddb177a0bc45e04817902e3da26d1c20710d237c42cb87bf135e3c042e38129037e49040e6932517d609cc40bc36d047227123dfc2070b2e3c0409481bf135e490402c801b1be21efcb1385d520965bbc2bd96f303e648241208beb181e1234a12948f1ed2398c74b8d3b102e3a223dfc2070b2e3c0409481bf135e490402c801b002207346f885c30f7e1d14323862b0c4a3624a89924703fa0b7c33a829117d650941b68f688f7f081c2cb81cd1be21efc326933f1efd1efe31c82070b2e3c0409481bf135e490402c81cd1be25bcc0f992091b465094a8f948f1cc634ec74b87bf2df23a22a8fd425040e165c4d791d11e0204a40df9241219a5b5c1e28ec92a3d5b5eb6b8d0105f62fea6d1cddb1b46531c1e295baade737c47bf56d78c72181c7848bfb158e28fc69d8e971d123a3404584f325c13dfe17a8dda935f081c0e6959f228626bc84f85c71efe5b5c9024f7f8d66165c0e68d7a9ed33dfc6ee49af840e450c2cb8f01025206fcb79904b2dde26bc88380a317d653541e18de508123da24d7c2070b2e5bcc2ea857b2dde37c482591432b3e3c0409481bf034e073409389af2dee5bec1e19209181e381c70a56fb9bca1024af356f79bb64c946ef8def0d8e129c1b69463046e385466f56f3840e450cacf85971e0204a40d381cd0b8618acb7b96f32df30f14a6356f78c56165c0e6864d206e27bc35b90c8adeb3404a8f56f3840e165c7808129034e049c8a1862b04fa26bcacf81cd1be2376ca6384630c0e56ee6808eb89c0f020cadd4df1a72e070c094810d1ff6567c1034dc39b86381c6f848ad915a0942914c671245141be8378e8eade34ea42b456ef8afa42d2b76c093012228328d7d1af0ad1151e2cb8546add70f341e8846307795ba63a3904d0d7d5b9e00d814d1ef15b9601a8060adc715ec2ea4ef79dee0f3a707c3c32411347e68f8e0eadc348b41e456df8666053268fcd1f1c095b7671b84eaadb7147429d56d9897e495ab6bc6751bed58be8a1801d2c5d5b5611c829a9c171b346bd4e079c0e1f3470556d39f72219427284e70b3e38da08cd61f03f648b40fe81192b690a861508dd8aa83037419e4f4da8220a6a6fdc9811fda03542664d79854637ea6b6ceef088135ae22f8a36991357fc24248a599221a746394407914a101c6444a7d88b6113453e4c899ada3d342078d6a87e70fcc6bc95411911365e24984ab1b2d3d7e1178e349deb40245f44e718af216ec4e241cb9ebe39c47aa81cb1de95b46b108654ad9f15049ad56cd908a1402b65c2cf065606ba6face2d054a37d2b04c60d2c11389671684931c495b266c68938ad8f1c3c3819148aa83104caa0450182661402936c1a924d95b163b290caad8706040ba81ae932f1c5c4cb41e39d423b4c73f8e6703c63b42b60c17d02e206ba77bcef724595afeb5396bd9c3a09428dcc74523715956b2a8d8a9097367c74d8eab109639dab5dc6b30db55ae696a833304b95ade6b483e8ad6b4ebc2ae9666ad5744dc80656a9a8225302b53c9a31bb55a8e6b483eead3b37846f393751bb1077eb4e8d3f03be3ad2b4ed69d0822104c6a6569d9dba10546a4568f8c0e3402b43cbeb06524c922f8c5ed0be2413cb1346dd8eae1b72b40d20528b959ee38e925aa8471d6ca11566dacf61342b32d47b0ce135a62f68d68ab7b2cb422f8a1aab0b289422f8b6aa077177c6e54f37890a36ea74ecba108be28ba6d1c2472b79214ea5488529acf368c76082af1d3933beac2803b0072345a644cd6708023cda530d03b151e1154677445188a211742278a6088a329a42288c88acbb116c22c8a349347268c6c55655855e37ba9ffd03b27fd594e1528dfaac8f1c1cab05643ab823fa2b20c69b0dc153de06a94f6ac7f110c220923b034e06b4a64563daa1a0a6ab1cc5f30bde34b2b15d6272a8d578eaf18a42ac4b320c22f8a5e874340ac1d08d6f9ade362a322c757242e1b6a23cc64508f1588e34690cc9d93588cb128ec91a99589620783f51a85588e6a28ec308063b42764c3f71d9104ae09586e0ac3b1d5c393561b8eae230ab07d68d2bc1582e5b68ffc90a7214c3a356098c2a524ab00d08b1b7527363a589cc847b08f45f55563845e558aafbd10721021ee2af8c08304c51a3691d86068743377c1d08def0d1a3762af6cd8b095637baaf3c91b17f1578e22f8c08abc34c3caff92beabaf2d042d58c0aab8b111cae1c7450e861a0477755bda19a2faa428c55710a156ee3dc8464ab4b))) (q (ReplayFast.packedGroup 6 0x13bc5504b759a0e11542788d0296e316dc00085c310d24f048ed962e915b094427988ac940f3f2c70e49af8dc23f2c09348078cfe024c0488a1a8cff2c6c0468a888b6315f41d34539a1265202270c4e11d5d0e0e0c280a28383417409385b10cfe07041c18539135e201c17086e10afe41b49fa949320ce17ac0039085140d26be38e86e0900f19fc29c86e103821c7433f85390dc2049c83683831e6216c482e88071f0e25b407e800706762dd46ee84ef1f1d201e0e0867f0a721b842bf93f500022e1ca4945398b6214e45a493cb0a7216c48df89af06822a945a483831676070409380e5166a0db417c8721277a1fd43d18163168a495c23a8806935f14e42d88b4907062cec5528b3506a20be47024539838226bc38e87210a7219fc2d8812721b63874abf8ba2935f3cc42d8812720ba26bc29c83830cfe16c45b88e71000214e40e0867f0b62049c46990db0eb2183c30489150c920f4248acfc5292e1bc448a4b71800214e40e085b10e1e1c0c2bf8b8711a627860888fc508f21d14afc8f0a8a7307044f087170e160e0c09380fd06da1c741a0867f0b62000429c8b71173f387455d8b8d175e27a45cc4b718c12183c5b88291258d14e60e089e10e420e0c09380fd0e3a19fc2d880e505ea38747498abb04a22e3451b85370a720234a57819d2239278609380fd070619fc2d889e105c2049c07e838303821c3c381857f0d2e376c17a8b870ad238d48498dd6970f17ac051934696e318246c4914893c33da41288aa916be0d4c5024817994e514a11dc0412755070679885b1024e41744f0823b1f0e25b407e81c1102e0d046ed8b7309de2e9c5188b87173e457a40bc1c10476049c82e8f870cfe16c440b86e120da001c19d8b71140f2cec59b8b35140e2ce240bc127047603f4798905d12da16c446941c1838208ee8dd932d024e19fc370906d27ea278479885b120ba00048e683410d360db472990670d321c7c3588f3d000e4b34acd8f77047208ec8ee80e51bb62dcc277881696e72dcc5c282eb16c9477622591dd27f547368dd932d13c219fc370906d27ea16c45b88b47154a2cec510845f20ce1a6c59a8b3716820bacb304b719ece2dc499251bb870647341a089e10cfe16c409391bb16922d1c5528b3b144238748af871f0a4e147c1b68b412db22d128ddc38313c2049c8e683410cfe3cc42d880e520ba376c17a893b036246ec5c68abb175e28dc6b587552456447404687f5033a53faa63c52722bd514eb7483cca39b19fc2d8812728a63d9c8e654538cfe16c40938b71264a47365a48e1d239a4f2e2798b40a39b201c26284bf0ee641aa738ce1d146e2e8c5c68abb175e149c1a9915e96e33cc46f8812693c32784314867f22f12786738867f0b62417432c925d2aca4b3c2259329239a2dc49e5834117d627829e5cdcd067a2d245108aa516762cf459c808f0a524f6a5b8cb71239b19fc92e9329237f3cc42d8812720ba26ba5b8c67f24ba559473881270c0e2dc43ac889b0cae43bc12086270026006c01181032dd63bfe2638efe96e3196492e9329259e31e41df875921de587c5b8511b83863c824f0cb3b154a278459e4eff89863f8a738c1271e6219fc2d8905d24ba4ca405189af92da26ba703ca21167625f45a0478382224824ada82008cff19fc7038783239a3cc42d8812700023bfc9e5911b00023bfc2fc85a5298e4d1c38e9453240a39c41e191bea98f2d1c5108aa5221614a459e54538e3a481422285e91ce14f2e00085791e62049c01e8e3d014606fc2f1945b2b9a49061e18448a39b381c2d8922ea23706fc07d812920163c7a77fc5790bd63cf43ab86df0e064ea481347839c0e19fc2d285b120ba3bfc9968783220e49045f58b4714422cec599845f03761884460933d1112222c28c878f0fee4f0c895834102ba473455247838cfe4cb477f8e070b4a16c49208beb27f62d1c5108b3f1676446c3a881bb0c3e02c49bc80310c86228c444888b105a1fdc610912b25961e0cb2b52419dfe049c79885b120ba028c4b680fd03063d9c794511b968e28844ac8b3e9e532d0c2778b409dff19fc0938f310b62073c7948df11dfe06fc07e80fb1e42020c2e383a71a022e4c2778b909dff19fc2e3867f1c0e073c2d8922f1dfe43342fa92010c6a165c4e24eff824e16c433f8e071e6237c4917932d1dfe0f041e284429dff1694680957d167a2abc5cb8b811bca3bfc89083c3223548be9fd8ba588ca379240bcba7156a205c5d24fd7839e382a794ce070cfe3cc42d8811124821202703c5cd0cfd265e000875d213e1acc36f93590cea3ca233fc67f2c5619fc32786470002265c2db94c6932f0e0c33f864f024e16c44cb89af014648ba4d7c0fd11a5265e000867f0c8e04448f88db28cff265c33f8f310b623f5c7c380a317d64f2c4fe49978cfe3cc42d891091fae265c5f594531691265e7eb8f87014519fe798905d039e19fc42889af209641a4723966904fe164c4cb92311bae42340118298935f19fc1c181271e6216c46f88fd71f0e4f2ca8f89fd0786589c0e78da311a642e407f80f7135e07cc703802caa3f16c433f95139bca523eb2e957ca797043c9049241878644d49fd8de48cff073c2db85c31fae043c33f85eb0c9a191c2b48c9705bd19fe7eb867f024e3cc46f8838324820f1423186072b76) (q (ReplayFast.packedGroup 6 0x5bb69a996ebadae048a452cc73114a06e4531553da416401478287e294f354f4635862114f138967128491094e392ab6ed00918ed43969d8857721c939467288e16adaf05ec0b781ae94f329e4b6b8351069632cab6cd0930c6d41de1e8907707915b5e5968b0f037254aa53cca7f14360d1c53c4375963633dc6648cf9197a1d2c1ba56d5a75241a2accc1b92b3138b67168dc8939b09445788a63183632444e68c7cacd35794ada565d89e60942b2bc2e10c2a35dc3934335835e0cd47a648bd965a2c3c50d88bd1649044e08982e6aca71bd486b8f770a1e044c7ca88f1262d19ee37a867aac5f0a54ad68297282210e4a3d48ff803a4c0a47bc8f711fd57e6647851d18f95796578852918f93206292851b190138b625084a31c5957365878b2d165e1e244d98c7907662c92a9fc1bf2a7d56ee09a8fb9062956d6639893d20113d8e08884e91e9f1cf4a7d447990ca13ac39e847891ff23fc7a784911ec556ce292852715d95666310952aaafb16ac31f43b587a20ed41e65015ab4a405291fd23f18f90ed61da8464aac7328c14c810b024554fe0c9908326ad37266ff8e1881bf037ca9f44ad9caa082c6e444979bfe37d425684971c9554de53991272019547e34b8703209a3ff2a8ecb6b144a2d2c3b78aa8aa23133c7f696c89ca3594c7224dff9bfe3942a7dc7410e8a3f12a7ac5e92bc95226a088298a8b316ac648523f98362bc4648876f14c5405661f8a89194a33e467b9015172146fe82685689e4f37e4b124f2588b62a82789d62d0a6a0fca6adcd5b1c2d37e622c8f249ab739141578d948f7f1efc91f4cad82ee26c24abc17f02e650fa300cd5b0c011b7e0fe90930dee1b7a45bc54b0aaa155c9ab92c68dbf07f40fd91732126006c00e89568d6f2d74554834716bd173e8df88b6822f045c2e786b7000253d478945cf9f9e045e35b875d000216d42e781170c8e182c7938df90ce21b7a08bc1170d6d173e35b85cf03811ade35b945904364b3ca448dda98bb53ec62e82f905d632b2a7fc03500964b0aa7dcc5d193e0bbc66f504188c64102a57c01b26bd5226a4482f493ef27dc8048be693ef40244fb5497955a023c5145489800252246eb54598d6e3f3aa29c463209146be3aa88ae9ce34b8c7b74c5d84a231cc1798c5c9937326c73891ae8d6f1adc3278f12a7eb0f8c29a53e59aee1c929e0d153035e01ec01645e3837e02642f1535b8eb22be2994cd7500b51ade967821323ba3dfc0008dd70d6e164c7938990a3e338d46eb51dd842607028e6cf33215546fe04d80990f2946be64d91aea3772f0c5fd82f917cd46d69db91eea14303549c8506d802a46327e7c21b03812be60008af89f6f3d2c7f14f919b12196a219c433035d27de4fb8a7a9f1b283c22a8ac89e375bb4557808d1455045e2e781168bfb17f444b4f138426045a787cf1327013c362ef91b49ab73f3c1ce4d5980fa06ba4cbc9971ab2104c20a8f1a9ab3356c2088d589e171bdc1b64d53958a023c51e4d0997e2115451f447d88fa3e424b2d1532c4117f67e785fc822f342408b81c107a20f34231922d10ca18ac798915712c9342608b925d1bae4b3c99482f5022e547432c84631e623e2c967812724ba4ca40e082471aa6234c24680fd1a120f34785897b22b64a7c7109673194e393a684c6392002087c6844d53822e547432c83cd1e624974967812720ba112c0e0906b12da035c7868f6f1e16354a786d25d20d6559425c84bf1fc53c2e784929904c13c0634b869f0ad1398ea0e8a289b872acc5c293e52011354e5c88b812cc22aba5c3cb81155e2e5428f900896e34edc04f49979e1e3c3420b8d528a8f47c42b48f9b29f5045e0e081271e622e1c2cb8b710b82265c08b81fd0c9644247eb854696e32e1c2cb8f01025206fc798812703822dc480291430402170c884822f0c5600046e192c70eb2325a5b8cb870b2e070409380ff01ee4b3c5b882f51dfe07fc9168f01025206fc73180010b860f24325865327823ae494f82610bea34025b8c12716e2398e26384c3078a55747f14b718b862dc2684ce971d1254447314b71824e03dc07f848d170e165c7808129037e000431c81c1048e342477f922d03fe0f2400d864b0ca62dc49e0809f0d6e175c13090a11e123a5c9ad8e889a13070409380ff170e165c6848f01025206fc9678f3100022194acf81fd07924cac00d862b2212112c32994e707da027c2b48f090ce2569c7a084c90a324022550caa11f193bfe315921e9b870004ab19108970f17340938207170e370c1e083c51322557463c8eff11a52e1e0938207259e00040e08b8705ea170c2db8dd721720b9435b8d890ad21d0406a88d32c7a03fc702ce05013d370e09382071e623e2c967905d000207042e185b70eb23ccc785864b08c60f0c3a38fb711a6123407f80f71b86043c85c805b27223c749294dc3a736260433b8dc29f6f1d644b692f7237a428c06b87230972599c7b791171e12087c8004f0b8eb23824757cfad145939c61198568822f17040008ff50eba56644c8865b10d2045ca2c86de8a8f1d7400087750dbe57046fc854703f9381603c82350bed29f653e8fb69a13000408c96d308ee56cc2b4822f221117fe2ba85ff073d151e11785469a0f4824b6e4d038c563d4a5c3cf8705e92dd622a8b7509e613bc6844aa189e6) (ReplayFast.packedGroup 6 0x36a4212801f08ca000430680291b5244f43308f490dae1b0412383a104ae1c8482784311bd255fc1658d1b1bc6377c6ae958121ca1fec8f28e6f0a3e1a3a1d0c6d70d82097448a920100ce4b549f8802300f60a546998f6b2d9254641d08ecb265e1a463488dde9b5315e4825906928ba214418a8593234e2ca401192e325aa48046bcc46512bf29846f2491590d209cc8274067ad0a4afa014c0290e421c7412b825b003e084410282472056346c6e580671bbe01ac1e180951bc90e662b38de880cf377c68d902b2b0237a472f8413258500a618389150002007c2df8ffd0c1a019c2468f011fe2544408f811d00524edc8ad4029840a084412e8e51261e2854709802880cf007c48a80010b7e3ff42bc806725c63dbc14a96c913861c6c33983991af2127650a8ddc873316fc89c906512be36a42b382a31d49019e00f89150b7e0844000860d0af209740338399089628545309201257e4b549f8895f07e657d400980230ace5694242810309390e6600f89150ba6019c108857929f60e646ad92271af10e6612e85bf000211941e19065228a480495f92d512be112401185670e7e0a5475283992e2953ee033825d0b7e0844000860d0af2047c08e90051ca25c8c857870f079253ec1de92012e3e54f62b38ece80cf097400085bf1ffa0844306871b0a6a54f45309201257e4b54b8f806700263fb408196c8aa7b09741088e511ab65b242328fed24025c7a728c211023e047490597231ca124561838001003e16fc7fe85d30b4a17e41748f2704a224549ea8ddd18d618fc278888b18ea29943fb8144922b007c79380010b7e3ff4ad9891504b24b8c7b7953d0e3619ccab689cf1c7d55b6ab6923eaa7b3c9c6f289cf2a792456ad98de90a6a1c5438d801f1e4e00042df8ffd0af2084430689152a7a48045d2553daa3248fa48ac5bf0422000408f811d2e460f24b929201122a1d14a9e57259e4e4d2491f4915922a40fab91c25d08ca0f0c90092bf25aa5324b90c07b08915c7e95f93f12bd54b2698d82cd1add365696495ad04ee52f26bccd951af2385aad9d5b32bc909e65008278ae3b09cc5bc571b83d200b200fd567003d5c661708e150cbe01fc12e4b5997321dbc5ac57178136458ab8ac2a31b5156665a98a2f170a56645d040bfa00a4eac05f8102ae27047401e970916e140fe81f827eae1f3fb46b74a8f951e2862b05c19121064fc2ae6d107261e1ee2152cddd1bb20a946f7549f8eca29828abce152e1d3bc65a98b8517424894517495d92ba0c52644c0bb0405007e00f83d086eb185412b81cf191254ca00fc4650896527c00f81cf079a0ed4a78929907660edc21a960b06ea085c716d31b11a50dd600f81cf2c163ff412c82571de2455c1168375008629e45bc80670a6a159c70c82cb125d0dd6072801f039e3ff44e1960b04b2095c1749157045a047c08e8e2f018206bc0a695cd040a079c14a8e2d0a321424712837507fa22b2716d7131c5a22b2b89c2cb2e2333e42788cf2ab9b0ba445896b12afe370c6f48d1b1bba0574ae6549f87a2007c0e78465079a0ed4a7883b71ffa119421a949f2e1f5a5c90e549f839e047c08e949f1c295c3604c809b14f15bfe16692c885470a8c6ec4a79837e38bc8b1401f803e5bfc53c5709813602640df916301ea35f2b7fc09b04b60b841e883cd076a119421b960b076e3264b868217062a06fc49d4321a9360c84a2156658e1e3cb6b3286a094f35c2400f825b2e1a085c98d83d1079a18344e795310896185417085f905d20ed46bb8ffd2c160c5408796ff1c6a0b9c79696c70e2a403435b84c911ee29e2b86c3cd07a2273c778cef124595c26b84801eae173bc410b570984b63772b83d15b023e5c1608e93b6ae070d0c555570198e632cc1a58b0eadef38d40cc4a958886110405d951a812f377c68d9581012e0e6a530ca9514c124e649c8eab1b3e1a4474d55339ffa35dc3404a1598d6116450a51198a664152202c40522323b3a202d5331a7e10146a252e7a5ce4bfa184c203061207faac7c1ab034e062aaa2c48f1d654796815957f1bbe346c1cf8097a3ca025aa78c3d1086e0f326c1c2cb170d3306b7b83d0997f09ec6c182790e8a1d0c50080d529e12576aa288d29267280413e492f99823d04278938d197d00a672e92591d35007e306861504ba1c7438b836b003e5c040148217125e4a941e6492f939e0f42014c31526fa2db48e086b1002e00a4499908b020636ea00fc25d06d60d8438b87210e161c74306861509a2132406b9701003e085c0e690931ffa3fc4ad38477023e5b9c653401f862a562cac791c10d5e007c4ae892f1fde0b2ab80c25d07a21c5c385860d0c2a273cb7fc0011c6a5bdeb7b83cc866b0b3c16883350e8d37061d49384895b12b41528dc104163802a9cd22d03f654e40288448adfb40245af56fb800e3fb426556f9a1b21122431c62110c55b66b6c8746a1b302dc86c56f7ad4a54c43a34cb198de2c2c1a58cb0ac4b03f482a4a15ac4a31ac22f8a1514f53cb61488f6c9beb40247a043fd9c2637d41fe82a5004a38025c9c4f117250e4e39f8392951f2a3c53d915514a13c8e39f85a286b71cf41ad4db79e3e048a0ccc199062912767968db7093a3c8aa94d52926652d46310861f16a15bce8498ffc88674e0c21943738c420dcaa7dd4fb09d1)))) (q (q (ReplayFast.packedGroup 6 0x2ca4b6489cd1c7f56cc24f4d8d8b020e9c10b801523c607ac6c68e3f04ba08ac13982952d9200046bb8ffd079e3b5c86591bd14c256cc38a8ece9daf405c4564e3f84ae0d843909107052a2984a1495b31c7d36362c083a7002a36342324c6998d24e3463a4d8da20e095c1158ddd052a363412884f32cd13b360628d489d070efc904449f9daa36ac24f8ede83e33a0c07e81f09d8300041df81f9adf211920f8c1f903e21b441858e8301ee007c25e934d000216042dd9533133a0f841b0829483e3007c74181f9078a07c4000858128ba36561e08d949d7b04dc22241f9800207e49ec960883f3007c0208e8303e212f4add934d00020ba418a81f9059a4c6c75e9653291e2e1c55b8ece9d7b4c6c75e4ebf9f62352a75ec44b0002594c5c389d1156e40220fcc01f0b020474741811f097a07c400081f91d7a18348194ebd879e016477b922d2d0638520fcc01f0b023a0c0f88001077e07e40cc90330e8a17a42328137089107e60f88e83062a0b5408f80012e26007c25e85812a6611942cd81f9026e2ca4b8c4e83a1b6007a236d069209621442c9829b033107c60f88211003e01041e2934d000216041d3809d0b7e0f04183811d08da0d8490595330e8a36564af8b79826e111a236c0f7000244e4b2b82951f023854478895e875b07a4b8e433383d22de20f8c205003e01042c083a7013a07c408f80f7060e03f410b848d00021c2c38b8361212636547fe95330cc21d1476680592dce0f3c27b846508420eb41998ed91d82135423643ad9dae3afc74180cf07590cce3628fbb10665a720f8c217003e01042c083a7060e03dc08f934d072602740008ebd03e244e4766829506663de20f8c0010b4207ac0f883cf1fce385423280b71a6526fe1df89be9d9b2de41014ebd823e0004b89825c9cc3398475e8e7f0f9a3b3289cc35b2a6512667698ecf09323b3283fcea70d8a3aaa819d6f706293fc697c855726053e6e6b78f26865b0b4419687469e3b43642234ee3845a09e2765c59d23613a8e7a99691207d39be6b78e6f04a23a7e3628dee9cdf3adc6d68ee3109e3a0a728c359052d384e03f93c08527097414984432c7e050c86c4da98e12326e8a4831494f31c3ca8f4a15842e0c52014c4c90052122a4dcd531254a4e3c8a449399f3631e248ac3b314c1244695f963e90d30a5433e833c8d1f3a7c75284f91d4510e61db8e1487e736fc92c8dde874331fc60e8a6520fe32521bac7032469007eab3801e85270b8495f8083052500a6a6c84d0803f183400f800100520dac1ba86f7247a40cc83a825904620e841f9904f027e48f42dd913d052218dc48a91a101f610e21f9c57920d251742c996b12106047c0c943a186ea00a4000801f04221bdc1b5923d0462096409f9075206618342df8ffd0cf206fc8d080fb2c1610e44dc96b086eb0e84014836b0002007c1f986d71e9258741ba8099013605fc0c2916286eb00a41b5801f00020e841f98f490dae587429986d9218a16ec368824704ba4e2c1ba83c90d1e21a496a902b128a01a46f295a514c254646ef83b3266a0254b144869879200a41b5825d24025ac413a81bf2dd91a3e916805904e6590a1bac02906d6007c00083a107e63d2436b961d04ba4e2c306846507861ee496a93f10036450c1ba43f3800215e4825906928ba16541e484650d1e480412e92d500ce5c821d0c02907e6026c04c801f0c1a00042df83a104220f240df843926a629e4881812300a623e21f9c5f9003e183401480010b7e3ff41d085d3042216941b5825d00ce0f241f992d527e2006c03d886912da0ef2434c445037e468408e94c887e70f241b5825d00ce0ba41169201037e4d4c091910301f603d47a98a01275a1864b6b83f31e825a6c0dc952f19f50e86108800108ca0e84347c099013610e653c8d7511e10e86108846524020dac12e93f106eb06fc8d0811d2e4500a601483a1003e24e4000860d0d1e0d8437b86d7209e15e42dd81430da2097421c822b04620f249168637087e504c1db802d06ea010a347c361122110e601486f7003e24e482784650c6a10e421883c300020d842bc85bb02861b4436b83a1299621a4240868e90d30004212886892730e8400f90690b2a0f241d08029003e15e4a2e83610dee41a49d48f810b265ac48258465127209648ad9065210924e61b0825d062a0664861810f11e23c7402180ff22760e621d0c02906c2244400f85790c1a00040148361042216fc7fe8a150dee050c1d0825d04620f24000895f076e00b402180ff023e047464d85351272052c21f81ae993744141cc49398e2a14d464b95fe8743007c108802906c200042bc8465078616fc1d0891184b242140d181a9028e24421d0c60d06c23ff450a83a1127210c438d8f01226e0e6250ace3505225084846493986c2097411886f702860e843a2843918f21a3e1ba8043093b4ca4016437586c209741189201023e047447881af1c2a5ae41ba43a186c209741188ffd07421c54882930f089237a405d91570acd0e861188c971936583c0d58448805300a4000801f0bf236a436b8f490742096cb0e84250a324b8cb8386d70d820a543478a1512710e861d0849d1abb1c846f285371bd131aeac090e4893b12746f2468f8dae1b042d282e9052a24e48278c6b0c324cec804910b142d0e8600f80010052) (q (ReplayFast.packedGroup 6 0x3ec09f893b21b2119453082aa8293052412c905903e109661d086150292164c07d80f50b9e09646be8cbe8b9f03ec00081bf04ba08b479045938002173a272c5332c490e861d081491ed2094470e8213037e41747c392228557382472282ab1c2d0e8630a8f6907260944000969f0742204a0a4c14909ca58ea1c9d397216a081a0a4c14903e20e4c7b482511c3a15e42ea90b50b26375a1c9c14905ea07c46ed433d90ee0f4216fc1bb287906c63448e1e829306c40a441ef8a52147459841b183e23da20a4c5f9000207c41c98d9b04a21d34793810f067a09642f581ef043a18547fe85a505be0a448fb92d527e24afc03d8149035e359c0d8853b10b63e64442863f14d22bdc63b8c1f1906023c9e1433d83e20e4c6cd85f9043a084c12e87b5024e0874793825122b601d46ed833d126b1b1c2788ed31c1e30721d0d0c327aa3ff21c9ce3f03e2049c07f905d1e6217e4000821d0426172c2df83932b724a9410181b100364a7c12e85eb1ffa24d4a3c8f6904a23c9c3a68d670a7613c442d888507410e4e2e580ff01ee00046e28e31220e09f49ea846521960e4c9a683c885530aa46cb4e3f8c2a18340f881271ce2401410e82130b7e1ed4101825d045609cc91b8f272b6638fc1ad88ad18f20f0c7674e3f80021c547e288ac9b8b08b4b8d41438532050c14b4d9d8d8e37ba6cdc1e7042507be2df81ef04310aa66cd8db105523aaa6cdc2ab055a367a6cbce871d320abc6ce44e5aace07c2256c4ad1b890ee61dc84e489f313e4546495592aa13326c6cd97192b392c24a8d9a98d3179c068833905a25a9260ecc75183a3254634915515e5359e6b3934e98ff13c463f4d678a3a14a457a446d878a4df20f8c2930e420d8417181f10002007c2c0846d1e4e35bc80684cd074e0054212829488db007c171860d0eae11b46f2429385260b8c30687570e4e595c2ab8001227a55822cdc44114c111b6000858108d90a4e00f800105c618343ab85810b360a4c8f1803f0a664704aef809f078201cc6c6429384ba1c2417187570c1a166c00f80010b02359c1d2852d0ff2470498783c11bca29843b282930176110a6b3c25d003e1604171860d0b3607c41d380131ace0f046f28f271c7e4ebc6ee938b12a65694ade835108b629fa6b3c0012929356e5308d5a8b37007c1718581000218343ab846d878a4702171cd670b360c540f882e3202e095c000801f0b02183438b83610e421c2c71a84cd22924034a2e903321265154a4d83ce85c7405c2cd801f0b020e9c171801506c211b26b3c59b062a043c0f88123037e419480b801f0b023a0c1e282e308ca0adc000860d0e2e0d84390870b099a452480684311ade3b6c8898d6704a10c7e73f8e671b4e3b4c7508319063d405e2cd81f1003e1604825901728ba0f048a29055888e257a80bc59b2096405c4e6504ba02e166c0f8801f078a4c6c8a29065062a24ec74181bf1bba204c7c0835113a1405e2cd81f1003e5bbc1718315059a5b2408796ef202e096401f91031e4e4b8c94f95df1bca119476091072a35405eb64825122323c9cb6490651bca41fc8468e8309e231a27c0cabb1df713c455a497f90ca1ee4a9c459b8b360c1c0f8801f1df625fc1b087210bd200042c09239042e0f142df89391f0213348fb8fe79ade3ec67938de49f0316041d38015052a3c966b788ac92ff25fc00f8efb0b3607c417485e9000216042fc8217247216fc8a29065127215a479291e328f24a82792c2170b4a0974303930f088e51e430c8de515423c9467d8f41037254ba77dc97f0b3607c400f92391c7f45146c6c44312bd25fe00f859b10230f1410b459b902208440f88001003e160417190650b3617a438b87210e16133484991f70ad235bc33b90112b4e3c9cb5b84311bc9166e183821105c6007c408825704b607c4174859b12fe35e22cdc001074a36dc0d88f1f220641948a285810bf2112c1df89cf08ca112430c87430b3652b477d950324a6572c6b782511f02359e278934f0a522bca408c211060e07c4000801f0b0220448f18259228a5c24aef8d6712fe0f3cb8585a121964f5481b4d67abbe4a7c971803f08ca3b0488394ac9023084418381f1003e160412e8811261e0b8c2969105257e451483281eb28f240da4bfc211060e1d94b858e3e902309742f581f11ed608441838001003e16042fc82e905c645148328811079e57bcb62970a9023081422583bf08ca10846c6844912fe1864a5683930362011428c8f811bd6359c2c483af257620427c0d10d2db92a563b2922d15293bde86c8eef08893b66a03818c9c7f110422180512959363671894792b99273698d9512893f3e0401642e383e20b8c4e68ed91b1a4c6c00f8581291e38fc0f8800105d218341b583610e4240cc6e1900d27ce127a71fc01f23c6160412e85eb12b9363600f8581074e0054009801123c622c40ff82cd2a36155c8618d6f2d62422c6c68e3f247d3b664e682e31db24c6c900922e9db307c400f8581074e00448f182e911620b346b78f271db2095c4e78de49db3097413996b120aa23d45788aed11aa2baa4e6c31505c7007c0f882e313993b5e8a2827c85c716041d391e3002600441b5906505c536361b5907525a9273600f81f105d20c1c2c083a7042e005400885f91b1a52b410185572186167c14c908b2d62) (ReplayFast.packedGroup 6 0x5994af4908c901718347808e1925250dd6309801f2ace0a4c387860d0afe0004b4996c706ea3c7491386a1074e40cc2ab880a9eeb409c79e8f5d8b76394a791d441074d3c763068613052600047808a790c62154a783ce930a6e3a3a781c213254a0f2276dc5bf03d60852769d1e304b93b361e2821c9d7b1cf479145a18b6e16841e64eab9f3a085a149c2930c26025a74cc44d08b62a4a73fc1bf22c529962788a649ce350746374e6fa28a231a725cecd1d9d2576b64903d263625724f7c9ef258d0a4e72586132bfa0a4a725c0010c1a1854b0d4e458fc60f22676c45509e233b271fce09041a390271ec51d1625127e147849e9c3f174c3704e198d2e1c0c38796f29c2f401486494ac9c2718244364e0f9e9e51526adc0012b211ae639d8d5a8a5f02ec8ec43b98d720ee223ec52f08f9374e1ae93009b9306ac8944dc58ab63fd224bc5ef092d33c628c840691c3073c678432b8656238246ec75111b9078615381e08a2f3e8428b4c8b8366322a6dbc74523a936d62f794e69b2f1d6499f486d839a21b24f7c1d113dd23e601e88f89ab71d0ca3e4d59a5da1962694c51f17593486948845f1e0d33062bc8cbf8b7e15a202dc3c300b532662df83cb0b42085a60ec3b71e392c7ea168f5c940b09fc68e81ab2119255664c819086930d5457483491601040608080f900591e269a38788926b0a64aa0829690ef23d4a9d8af08f132f3422f8a3a895b391c8058cb4886f00047238cb487fb023c521404f8ade129c02743218bd651cc8c9431f84220f420d8c1b12bcd0526a7094ba812f468c04b40d1814612b41fe8789155e3c6c1aa8d20812f03440a48097063e58ac1908315023e0ba4000887719024c642c083cd07a211941db94e3086e24ec03f8e15115921de0a4831f000221dc2c0804121b6185ca2d80f70bd23b0475e895e90ef03440a48097063e58ac0518321062a047c2b18001079a0f4423283b729c610dc49d88772756004c607934711a64d7c98d9417054921de70a814726ae0a923c4c3fd16790c867b496bc81a3597c0a48321063e025c05185630bf23c9c3c482e9060e034486d8877163e55fc9a387150e124c642bc8b3081a305242b1831f0f120c1c651811d0642025c0518935118a15e4aa3931901a20d346ee49358b02440425e931906b613a49a39424918b085c07b80ff023a047c00083cd21aa0f44b858e1508ca384c883478986423c9c1288149063e025c051856300021e24651905d1e6242341a68a050af2391c8058cb5263209244cf8f028f130c84793814904a2025c2b185f9000208742bc8e4720164c6482e8f31210a255465a89351d1d0c86b2f81490ac60c7c04b8f69060e328c08e811f1cb6231410b87890b02010488090db097a185ca2d931906b603dcaed85e901a213a476096e706420f3a462c0a30af2551c98c80d1268e377468d8ae91aa654223c4c1490ac60c7c1838ca3023a047c04b8e5b0002085c1e883cd21aa1194b8583b30c6a53c488386bf035e5ac403f8dc91c2a4d7c8828566863f468c0a487892c5623141288e1d05d20c7c04b8c81263237ac2c0969f2a325162462d1a30f120aa418f831505525b2416681492c562314a718e2c8f13049c18682e91ee64514832831f012e05242fc8789183a160430b945b263217a40518f27163e26fc1244c1d90ee36ec6da8fed211a0d323c4c127061a0ba47b9831f012e05242b196c901ba0a5c7f693190dee23142c0857916620f446dd83cd0e2a3dd422585670766386477a83550f112c7e5e38bc12cc22afa4aac1e7043215e458f431f8292025c051800112aa094418f962b1c3a0ba460e8581074a185c98c85e91902070c6db4c819e4e028c9a38bc1178639b455f4c1d82922554128831f2c56387460e8c63a3460c5260ec14909a214b428c84cf12aa0c7cb158f2704a2025c0518e1d05d20c0c60e94e308ca4ccc4a289f71a8930768228e6e863f05244aa8f27091a158c8a28f73183a160430b945b263217a406e89bf063d30760a489551ee64514793848d0ac60004b4b84cf2d323fb459885791c8e402c65a9319063d2cc61e883cd08ca10d41d996e892ab05242b196c90552231448d85810c2e516c98c85e901ba0b44a7196b112a9246eb6484cf09a25444a7b852d29c6122a06ec299052e037484248c588ca356a1a6cae918c60d345e0487795e22f1c5318c9118e6201c0d9875306a61f22425c08d17851ed60488a12892f09d4a1c4259a9ea3564b1640978292158c04b8497030a00f41ad8e3d27f203f484a906b01fa09644564689990257e212cc0fd007a0284039817704b2047447c44978292025c0ed8563037e125c9c387b52c5621dc82c9075029e212c3448f8e90ef06fc24b81db0ac60a6414d810f179e349c91980bd24c11ed6b0188ad2d9223141544689aa7636ec2988488892f41f48f1813d0a66063a0d8c91b08b6291a04bc1490ac6164c344907501fa436c0df814f0f6a06440a0813d29ea42549af93470596025c5e18bfb092e06c23dac1490ac6164c29895d10d1241d407e91a321b638947c78ddc8d1303d407d93570b9e2f3c50085eb2871173e9ab8ca3021e349a2c9d26d21d50ed666083d1079a0ed464686be849334a46e982491c2d0b6616c821487432804155cdf704f909660df80011c220aa49ab80d51946))) (q (ReplayFast.packedGroup 6 0xed621b869b0d2e1c0c387857f139e07b40008e5b28b612b4aec8615228a32d41da46158d361c6c381870f0e3a273c01481ed2df628141088614886f10dc1898028886f273c01481ed000216845778111086e21dc2e58211078624e42f481f10596231243bc9cf1ac62bba21bcaef139e16840148307151607b400091452c06028c43b87170e162cc42e583c3127215742f48436966300a418389cf0c2921de1ad88772e1e41aa577c9cf00520c1c54787170e1618542e581ed14f12a3e4e780969517273c2d084ad09a12316815844b040a085c2d283c31f4e397c9618dde895b07b401480010ac611944628137095929e672d856328b61afc5944a658d8a37aa504cd1725fa353a4f7c3b31ad918560f68614939f00a44dcc5d10002182430783d10c92085c1e68759271e3f147ce495da14e163454348bfa6ce096236acdab1d020a9c76f4259978a2f0c5d88bcb18c22efa0f8c0a3007a32b20b4cddf03e237ba014c169005217340f685e4805305a40148b6d0e061b3c36a857f000203461e696a5237d00a61e8844b02d20c440f68b6d26fa1abcaab830b27d21ac49ec95610bf20ba41e6931b207e257465180292b3255fc390844b2c3a0c8428c8f51268e381ca9a402982d22db418582e906224df43579557089607b49f4931b0d624f641e6903f12ba328c07e80d10e420db401488bf0e010346174816906220c2c5b6937d0d5e555c22581ed27d24c6c35893d9079a40fc4ae80fd1946047c08e956107c20c842968c8108ca0964068495d8bf25464acc84d1270e146439095352a22547248dcc8708aa298a068c91b19460342461d10921c609ea3f1c5630d4110fe33290e487970b3ca0393f722a610fca61416982d241dc0b49523079605a4000871d0fc50f2e0b488c30c5218ac32383cb245a4c6c497ca2d1bc9230e461870b0e4207b430786090eb205a40009149062a41647e28b290cba4cc49cd8677099223dc60788071a35230e0b480012a461f8e3ac865d0b6e365c631437dac42197214fcaef08aa284a059c0af016629020b4c001053e05a43f1857f1186589ca2e837c91870f343f187030e1e0a7c0b48315209a043c0f6871b0e3a15fc0008563242e185c98c945b0d42576435e8c692206028c165892f1bb91f8e0f681692c561f8c08f83cd053e0c5408781ed02d2168422582e9012e119438b870b25ba10bc21a94f10e8e06bc16a816d26360db489b8d828fc70a7c18a810f024606fc0b485a109a20f34abf844b05d2025c2328dc30e2e1c2c21a8fdb26351686390809682d30a7c00086490c12183c0b4837dad8e0c520b4c60f0c121924328829f000205a408e83151b2e38d42d092510dca42820b4c64f079a0df430786090c921944231829f000213448a2831522ba365c71a914912ba168483186e50dea4c6c0b4437d8c1e18243248651053e00046d4429fa3461c740f691a306fa0c0c14f870b2daa18562b18b30878f0f34091904d086a4d4a14fc30323460df400084630c92193c82c86090c1e0d74390870b1f8a56b414f83cd209a5ba41de95a70992401214fc4d11e49095eb4f825083e355e46c541ed8002072c14f871d0c1a185438b81f103da174c50441ed839607c439083670c260a7c0f68ecd1e0e37947938aa305f205220f6c1cb03e21854390860d0e3a0d9c309829f04b6095c00088c303da441c76d8d9b14c238245368e4b042608741e48f4503d21f8c7078c5c83db230c0e581f10e2e18543068613053e00040f68c991e060f2421d83c683db072c39088c303e20dac14f825b04ae0004093905d1e62084c7819113010a07b470a8398932b004400e8c1c9187072c0f8870b0e2e1854390860d0e3a0d9c309836b053e096c12b83410bf2000410990931ffa273c109909311863bcc00091492b4e132447b8c5d1bb5230e00082131372084c225800108ca2654461957f1bb650d4a718c5c932b424c8a48c890891230e30c82cb151e33ecaba8f408d13299412843759e46466a14fc1cb00020a7c1ba85790c261c7430687170e16230cb6a43c793de47c21bac613053e072c1a08001272e0dd41b5871d0c1a185438b8a09173d0dd614f963a803306b400c429f839607c630981f0852713c4545421ba28a44220f8c3670e3a07c20e5c24700020a4c2bf871b0c261834381870f04360dd440583c714f21a842ab86730cea270c31a9529132a11945308213053e09cc34481cb1e5529e63068edb1e010f1e14983c71f960dd409343c780020a4c1ba857f0c1a1c0c387821b10163c7492d8613078e1a8417a89c30c6a11945308e8e878f0a4c000857f0c1a1c0c387821b1016184cb6a8e1914f2480423283c69017409c79e960c86eb086c14987030c1a184c38d857f0002007c6c78fcb06ea3b4c8f186a1045a064c2ab86731386269c31a899508ca2984a9e43758afe386434b91451ab5086e30682930afe00041ba8f7500020a4c1ba8f1d0e1e18342bf880b043608741098cc10b7e080c0ca86750022006ca3681271e4206fc70b421b8c1a3c0470c85bf04353c7638787030c1a15fc96391f10cea5bca405d5671efe0dd630982930afe000400f8fcb06ea1a6c21291e3074e004c00a92d52982419484643758c26007c149857f00020dd4183880b244e1a848f183a71da6155c00880132bc2080c96a88112472) (q (ReplayFast.packedGroup 6 0x146c56685f90e522b3c5b6869918f2430c1b68df7087644da711ca0f0b4a18643a2845f267a13bc2508acd18f20f041e18e229b9f283c0588ad10ea218646e790390b4a190c4ac8889105a10ac2008ac6a0731d14ac54dcfa89e2a943a88a0f03761864ae3933d233e16946e78abca0072b3421086290c6a18c43169003141e2b4c5688abd11d602bca278aa5265a2b14277903915962b047ef830b2409400e564874523da400a81fc1bb01621d3430c874509e213cc5668acb20d631e423a83a9159e4e94810c51d158d405e70f81c09ffb3ff4563500389e22b327fec45b141d3fd62f496509fe71d44a154e459c8a0f4240acbeb2d0e205414a4fdb8bbe08a27e2c03926ba46da7d3d4fd11813cb646091112455398e39f94188fdf1fbc7964a338c9628c67d7946c934326847e28a36934313cc517874d134228c432c844b24ba044490d8a331f4e289473191ab03860d04879910301ca22bc5064e63889628a48818a0d06a2147c7314fa785d24b3c7d38a2893433f1426989a09f8b000446b4fa785f228927cec74705a256b27bac1cf1aea090c1208a011a4d3d461e280289e8b19246d9401f8c26007a795c1ab01c505860d9808f02c13c8e7bc88b09e3b480431a8fda9e2745b4aac87c68ecf1d343b34f078be6090275dcd4f082a3aea781c74705aa5272779d1b905cd3b7e7e98dec8ecf1d4460a438d871a1d9a4c6c98d2466277a76dc33113e61d1a2ccc59908752e7e1fa8ec495d312d41d348bb91761c021a6c52d2b990d265748349173e0d32769d66d261d3a7ea0e8be68b3b15b433544df89be167433b86be9ce30b848b14e6f82da197a733c8512505397e8c08c6e9caf3d24ac14e3da87259fcb1a4e1981da2cd2704c1290dae206c8104e078e0a3eba5add32516b64d1a6facb6d2ac536a663c8c0e9b37012c6344d299a522aea6c7c5351e26101a6c1d27505ee0bb464f4d258dee277a1efc06d07bd346692a821c99ff0d445e34cfb90f2554a660cca519f20bcc6644caf9cae411a656c1cd00b200b264cd125213a56e2644c2f705da2f4240dc54b1035320637a941e93f7149c4fd4c7f843a070262fc2eb05f232ba4cdc99b18bd31a6b72803525ad318663c92f7097e42ca60ec51f23bd2e7e5ed834b15892e4e00f8260970f2e4c5cc4aef8e7a1d043b984c50e490d261a4834c8eef24eca088776940b0c4c4a549838ade4c524b2cded0ada37aa434d5612b051dde03f96de8dfb495c84082430dfa143a31ec8692ac50f2e1ae91a2878f52fc58b41ef83de33fa135c63d0a5238f2071c1ad01c643620f1ced11d42399c12581e2804300840148759050e0f1c0008a0507d61c9439184b9030e047408f80ff01ee09ac5b883cb0ba20c1c92e8657079a529c83589648797047c08e81872b760c5416682d11a06393c1e585c31b120a44838836c87970b341e68ca70796006c8a98291029909ae3ac802904d61744877918484d70f1c3ac8021005200041f5872309721c940c380ff023e047428c8a05050e0ba4add831504d62dc42e18ee51c9e196c16a844b08c61ddc1b68aef1a024c3ca43959a8eef0e3c13080671a0237d2010c029078e047408f8303062200848b580f71ba60a5407e91b50eb20a1c00083eb23461c8c25c87770b86260c2db875900020fac39184630c960f0c72792f70d7e15741f48b8721ea56ac1214b87ac6a2facb7a4b31907a521c7df4a8f8466097a4fbd1db2141252e8c08b5e84d72a3c877826a8eef16144a543eb9e6655921e3c029078e1ddc8a58759099e000432c865b1fca16dc2e186252dc247dc1f590328eef173499043eb80521d841e386591f5a16dc0e193fd07910966a388258878f0fac2688533014600a43ac82870a32133c1e3846308960ba43bb904512463fb435e9209264e5adc1e18d0113ee34645c347778052028c3ac846308960ba400087770b6e170c9f2906506da566c3038d0115df27dc68d477781461d64ab2925d0e4a5adc1a08d0113ee282473843c787d600a400087770ec20a1c6e983c70b6e170c9f2837b21e62bba1e3c7612aca53bc392837b078d1dde268876107d6028c9ee877695df133c806876115de192c7374aef940a1d84a7790ef291a2fac6b79424951f49747ce82e689173fcc16895fe87d700a426884cf151e1d641c782870a66403450283eb25c62bbc2e8864b07860c5490e920909152bbe50288c59ade23121f5c4cf071e40340148759050e2a3c2318a0515de174432583c3062a4874904848b00460fac6b78d0115152bbe267838f201a1d6414384d10a32118c22582e92aca497485596b7068234046b78e70951f00a4000900306ce4734a774a058b9a2812545cc7f04a1281692e8846939f5a3c5f5494b9dca53ba49cc94b1bbd231612888779d3e37aa3f1d2091a4910de38d85a086430c849a340d18c1e1824a238d968053034401484370ba60f4221bc0d1139e0f2421b86158766257a21bc9cf03da10dc2bf87e3000200a421b80d107a20f2438787030d2e0c1c72396e8895b15fc3f1443781a2273c1e48437151e1c8457783b32afe34846f24437805203441e885cb0b7e0f244e781ed00022a3c38b872109920c1c53c8e0f09be5a921dad00918e503464e781ed086e15fc1da87e30e061c3c2bf80290002174c367869301a10ed61da83070051) (ReplayFast.packedGroup 6 0x14dc6f24e7f95d212d4836464d8c121932631ca970e4d1936323864d000215e42db81ed0382173454b914918c529f645a8a7d05fa28b254bc5e7152d1f366f08dbf1bce1f346ec490989662422738c57d2be5399e35986dc9c1315b42d6917d1fb1381e0c1811f023a46d26c1d70b04391fa6b2a8ddc8f871be487a43578f861fa41ab472d80da4ae439691b699370f3421783d095f31bcc8b745d583da0dac82585830baa4c34947902119351e566fb94b28bab3f2c82545c9adae1caa23ecfc122f105ce1b5847d02e639fa2cac099013639c213ac2e10eae16f42e493e483f3490422241739b0615ec1b582e103f216fc23e81731cc6026404d85d3037e35d488186a123a619cc33a907504ea00b42ca82111afa07a464c459581320b8404d8d7504ea3d4c962825e84eb03d49e3417383f214cc2e991d306d611f412f81f902e6026404d85bf0af60b842b4903f0cea274c13a8d75103911f61b581ca83f30dac0e58d830132026c7038af906d60b84825857b08fa06140bb8e630f2a589c2ea85951c12399c25f8f93067a404c0fc4e6786d6360c23e817715f2026c82580990f2a399a704c0f91ccd1e56170869b1aea382223ec36b1b06026c825809905c211f436b879488fb0dac57c8e071b06026c825857b01320b84b13945d0baa42d481f8595212e0cf42328ed911e2063c01681a70892404c37a847d1ccd412e1b58e7f9b06026c395818505c2026473f455f8e7a157a823c1ed04cd360e0f6930c96e7360c5b9503f8e221c1433896f09c0f0dac7038533039655a4817c4c72043425c8814e0783da15f49868c9b81360e9a57cc36b05c21d643098f330e5242acaa687590c260dac1708f330e5214cc85585c30ba217348e996070c261d641b582e115f2381c64d5003aaba4da27fec36b0e5606141334ed9835604ec83d4e0795f2581c1b582e11cc63f043128627204e0c54087930d030a451440e4af986d62be43158e630c4e381c133817f02e6520408b4e0786d60b847e086250c4e409c73185330c56097cb39824520ea19d4941821c95f31d641b582e11c0e0b0432b8af91e9614cc51990aa9c0f45e43ac836b037e381c2bd946126d21d0476c90c9021e42840904ed98a96045c71b81289c0f3b64299917906d63ff4801875906d60b848bc8ed90a663ff49f28e0723a5400e3ac82e127ca409ca364ffd8b2e045a76cd1790eb20dac1708f330e5137fe3498f969be700046c3cf3f2ac933c60008015003a076c8784c6198c2076c14d4c619db2064a598c5550a9a474c4d24ad1a7022b42569ccc9197a0d0c63e49d58e46275437986f11b0d2b46951818c959f35bc8838bc714c6306c6478c910272319a566d273212a1bc439149d593aa1c8a565c06d1f892b26ad884970e8d2b1e944872d2aa52b1622d8bc295873cec5e143fd87fa2fca560d34711ea0a02334c581005219a255ec48d211623da552c1bf25d239bc92146698af231fa110c2210cd1283e37096be866b0cd4a4448ff8a9e152c47f92f893331d642bd87030c12191c4e196f0932f3fb492b921491d704749364469826611a2458c64f2a8d10ee10888b0880f0c4492481c085930b2419bc1d324010a06140812705d245142038acd087613c4569831306160c445528ac1158a2afc87f87f10fba154492595bf15790a062038acd159610ec07b80ff157e23ac174811f1ffa13c4569831306160c445528ac1158a402487f85190fe21f742a894a324962af456181d314020a046f98d33066e0f82475cacb0382101c56684f115a6195634d8e1e880f2b2c0888a0f15a2101c19f92f70caa49cc25e8021079a17440e04655880e2b2c088833f159e482497b8a0f15a23ff48018123024e070c1748ac5157e1f8c18a85d1158e0f3428e84b5097637fca0e440782222b2c2038123024e283c56881c3158a0ba47fe8111215210ec4758ac701461d646d989970caa40241e08cf0932f0ba41df80211e02402444d851925a1101e5078ad11ffa400c5698111215210ec4758abf080e070481785d1158a2b1c05182f90eb236cc32a9009077e14644cb4407823e2b2c5078ad1022242a49ea88eb236a2b1caab811f01fe0eec1d98407077e008425f84c520d622843a089991661101e20383c1097a4c7c8354407804213142034a0fa0062b4c5658a0f207e1af45609021205a43cc1748c611592115c82383a9270a20bc41387f711020514562830d221e2a92823cacb20062b4c81f86bd158240848798c610c724bdc25e94d498c34f54088843b11d60ecc09b833f08924bdc7df95cf29ea3182810c74b0222283c0e18ac505e6117c80481450fea1fcc3c7904715920ecc19f9021159d411e4428a0f238a564c20b8ac6a07f2b2c63c83a9141e04448218ac9270a209c42a921b159e4dec563503987aa3082565cacb09e613bc5698acd20071ac421d88eb0eae3d1c3a34e238eb21d1c3728d7703d656ba471d0671e7e238a079c667019603ca21dc74511d610ec56886250c4e388c5698f8da04e211a711d0031f1a2b2481f8a0e887718e421d90031592283c22b903e9b9f54ac3fa878f105a4fbc063443b95a62b4421d8e2315962b4450790031592115c6e750038e8a47b4801443b95a22b4c3a1873f0c321d144758a0f0dc61b6c174831120722b1456581b908be4024277952b0a32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37946f4891b0a4e0a7a2a3c23f0486180cb19419ba356559c1ae90590f861d840cd83c50a8d066e3e192cf2356559c1ae9059012a1d84010819b0a8f196c7f2948d01462faa0cdc463014637bc4e78ddf094e31f204ac7c3259e45ac996876123565acc000956720b20d7471180e51c0e0254225864b1e660f141e184630a8e2c9c87a8db50bea4bdc8518fe3004214640cd8ddf1bde273c68d84a70cfd066e1408ddf1cb22fec60584a703353966279874d17be0ff49ef48b3a7962d222a3c0950c961d840008f330e8e0f0c1e291ab06ba5acc71192cf2ace381c08e87c3265a070cb1a8beb0a8e15742fb939b25ee428cae78fe28a8f170c2db80010a8e15a43388021181d07560ea82851cb102568d5835d2d66388c90592cf2ace381c08e90590f864cb43b081c30cb63f944c88fad29922fac04a85c31dd90256851886d1a3637946578ddf1166002404a4eed8c4a189c0008ee520d63c0480280bf00823912711d32d1c4615ec3b091ab0e0e4ea43e181c32d6632fc4c880010cb63624339906b0c4a3c041ae95671fca52347d690591dda048c0868c0f1c8a52ac5f54eeda65a388c2bd876123561c1c9d487c303865acc65f89910002196c6c4867320d61894780801300365884a6e4cbf8c9619c465f87469c4746ac3b0835d2d66070c3e18e230c9656b46b74e239fca3eb4a728d6e9bf74b7412a803d21392dc601e818316e132fe879939a90db010425e90f88f8721b432787c290db21b432387c38c2646ac8b5905926621f0c68d8c639e360a04a018a20964f45ac3b091ab2d66070c31590f52b5e4a8c9ca47c3a2d61d848d596b303864c6ca50870b20b21b7c3e19394889b11642268b269373172c65f49838cd24c62463d547043922fe2bc88bf0e3a1c840f68d5d28b6402c2bc88c51aba231c1e184651e621122463d57f2b4a3792462d5f3024d22fe45f85d303da35742568096917f07b40e0887183da193632685e490db35748c8483d9aba19723ccc48d2c010e7613394f904c100de7988444801b00dc1ce88050f323f1400680ee81b74a5c283855d107a12249d180da8cc340447ea42098412421c776453da09e070223bc2f91799015602692a924f9014694f805100aa207216cc307295902764dc809d08ee18246ae860f1d9a0004a5c84c70eb2071470e88b51bc9027623b934d013a131c436864908c62044a9486090002183c9b9931d0c263574a5c82d90a7a37246f48aa510ee07ba29ec2d91aba0814309848d0c7237bc45f95a31bd6167c36295570a7a1984438887f130522fe6f480fd1d5121b623b86091aba000430794b9098e21b43148de510ee22d2436cd5d2ce911de46284770c1e1d646ae800110da3d64b5083cf288a4a92436c759038a183c3048001118a3d3c23b861305b2112c1df864910da3d1474187e31652388c19088be918b11dc309860f05b218243ac8d5d0002231c1e7864910da231245fd09303d61c2438586f50dee064c6fd96c9117d2316a5c88c50ad2424c0f587090e161bdc9e68ac183262b02462cc971189231e3ac8059077e0df223bcd5d042d0b6630980a30a66136c30786090eb2357400088c70c92189c31586291e02318c0be8363234a06b423b94bd059e0b6223bc0011b1218a4772847729860f3a463c6130146231c0149182918f184c05185330eb241f484d803f00e64fe480c89b12156231c07e907f0e3a1332855c5330c1e18240008db31e9e0ee459484bd212d406630994089e0b1ad47824ea9850214a480c4ea5992e35ba631c0011e02318a740c193050139a67528e81063239a274dc4a12a89397672e804b1d523a6c2ba839095f318bc57c50a989d256ec39e90e0a13b403c05f5085a3c600a27c3d2c104891bae1b58aea85131bac14491e69beb1f8c243418ba702493c0c548a5914a0dac6fa4dab895212846d54df5914a06fc00090ad2e2e164a452c1270d9e2294ac5812706220d7c6fa8f8f1bba049c4528df52c8e34b40008f351a422e926fac1bf1bea0d047c3507f837e41940c74f879b16254c25484a50ce6377c6f496590a6204ec2444df59bba1c7c4facd8b094a37a2452d07f037e4514a26835f297a053c0b483c51fcd0d7e0df835f024637d42e68df506be049c18882e9210a16940a780010b8e1bec82786191f0e42744528f271bca11941e28eef13ea05a2452cc9114c631f422e88a4a13b0d8c3f44f879bea171c1af8f87210a04fc2469519126e0f147b88de523421c847938d6f2d0e06c2842cdf506be41fe36b8126959301ec5644d099a12116c2268a409beb06fc1af944d1bea41d283dd18114fd3e1e08681bf00025c34b56435f86be3e1c08e80fb000206fc07a813f179e4f0469390d920ea0c2c0df9563000e19e436d875d0aa50d7e7c3811d1a4e03ec07a8a01179e41ec1af8001037e04fc86c86fb06160cec82795630b9a51ea83dc07b092e3c1c827507780023c827c3cf8701ea000483a8007053248142ab854f0cf235ea4a3c007128d41c6220849708850cd664b8334a0db17a4295506992924212831c71f0db9412e34d8533099940867c98b68935728945b5937716951d7e39e82d113010c163af8305135532c6658902116060d0c5765021868e0d446324fd9a2b6049a0f8c1ad03e245124abc4db12ae028a6aec5d10c9b193c6ae864c9db3) (ReplayFast.packedGroup 6 0x346a778cc51038613c48168c4a9ddb0be460d4e6987520f3a345c6d70d1636a2732ce651de9373e1948f9c829b1bf40a64dbd8e563c2c39149bb937636f46d84d73ac6656c2079c0f31bb1321e5318c9118e655bc6434c1d83be4e2c6804aa5826630724e3c7590dea4ea20fdd21b08ea550a0a3c0011fc6226c78040dda83a2cea052d37d0eae23bc000869b0d321a4c72982e906260c440fd87431bee50bc98d80a5043e58e411f94a506be004c01181470206530419d871f1bd2362c2528ef0814b394c18988ef0eae07ec3a186990d2600046fb942f26361a6c4e3835f26c6037438e80a52b3606a4a0684e91e522fac7039064814b0004a608fed002a02946b98beb1e51037606e8f6c938f394c18988ef0eae07ec3a186990d2600046fb942f26361914477928b06220c4c33d836d138e2fac70388a4938f2ce459a89c7166d19ee7b38b3b16722cd459b8343240507ee729831106261a4c34d88ef1a5a1c0c37a86f72c8e557c945867b279a3d9c0fd931b16822d1459c851b1cd107ee47781fb10ca0074240908b1c9919ee7298d2d2abe591c37986f70dea1c0c18883130d261a6434d875711de373c43284810cf62a947b38e4d9bd239345f08ddc954b23bc6e48f0f04862a943088ee980264d826e7d5a11ab52b2e9ac812691df000421245e58372187c0588dcf0289178e00085e28a8f3c247448d3b1d1a3a542b88aca820b1d047e340b5861a16941bd8095265a0c0c4289563020a3bb418685e511de0d7405a8beb17862f7418189c717a502d605a85550a9a589c2f792ac816b090c11f924f016a34ca082c30d0bca3bb41b4835d06f61d6c7748bc319062bb46328beb02624cb4b138243047e151cb198635020a31ec52f81b3011a02c422b87aa9ddb0da40514ee99bd635bc771c70724690cce009802306653ade0098eb69db706cc0da8a7a9d8f0cfcae64043874a010a75bc0231dc50cce1998f529d0343f46ae8fe48b73184c92e85b891eb17440f6925c8b73184c3ac94d30cad13862dc8d5d00021d6444d84e08c234c9447a8e808c171844305875d1aba00048e04e598bde1c1c7d7963918fd395637b8f0e9c9b2f1c293851b05023e4c5e54e498e461bd45664e419aba1e1a719c6290c05104e04a8314801b104c0ac800c8da71b4c36685bd2d4a409a711d2a51f72432a706d53f26d9382e91d90cd20e11ef62ba83fb0f7a223a702c61308f9201e40383fd0501380610293132635108e6f68de307ea108a6fdc247038132b68fc8cac87af02bc1eb42ad85323fb400e82ad194d371e31593e09b5b13546d64db5842e06626d6d2af24f51b8e9d486e29b4741b499593169a5f199c8724b09a1b2110a583c4bb2895255602590510d8a421c4aa4ae9a79e03ba555d6d3293529ce3af867529824d2c38887050e8e3ba491a49a1934228d24aac20b122d22a62178f569123199c87d483595562c245834787878a196a030c0c500621e043c3806100123f823e0c2d322e509be310826e8f270bac14282b08b8b1af444d44e189c2171481f89548b0f556c25a83a700260054b5a456b80fa43641f64471830a4b8c47942af813e59cc05140f19d8e0ffc72680f1055d0eae299853114e50abe76383fb1d6d03c676383f51c823b1c2018d2f007e03c4261818525c6040a078cec71b5a03c41df8e32855b5a2498540f1880634bc94782af1caa15ac1d480f11c9212d415686671bea3802156ce5509560ea46fa94271c02032c44888a881e339542558033019a19940788d99055a383426a83ab08e21de441a92cb1f6a08143e088ff1b8d0abe01984031a5e00fc94783a715d20efc2468e491caa38cc26a80f1019a199402683ab08e2366415782ad0ef220d470d8e0d25963ed40c482050f820ec494f8dc70b0e4c0a078c0cd006613543c980f0922704449db8912939f130c7b749ad9aba26b23cac2e120d1148e0e7879488d3148c23445658aca273a270cd5d26b506960d284e0997f3c1c8a7475f8e8a1d7a3c6c35d0f191bfe05b9586855708042ab81cd0a960aac0fd42df837a0b7a195c6ff065531a670280a2964f15ec7054ac3848e368a55fc11f25e10e4e10283928bdb17b48124479839a11e2300c5750c0127f62c19228916f568c5f543a180020e822adc55b116d273e2ab8f0492ab0b849f244e1835a138248dc57b1fad1f0e2548575216231a23b0d0490c5251b233fd0272b05197634d95828c0719746ae865a848358cc120429f85c206fc4aa419b86261b8204ac19b2d6645ac3e1809529de5284996931b10260a7c3e1809529de5acc8b594a1263645140cd87c3012a53bc312862722d64cb48d596b3038600041ae94bd1ade3c0446944e7a10e414214fc19b0f8602548b581c32d6646ac99692cf023a53bca50876121de0a7c1ac94c916e2098214fd31b24ba43bc76d92dd17d627f20cdd05923560d743e1809524ba4b3c0e1819b20d643cc43684bf0041066e3e1809529de04443b090ef03865324b59916b294218a432c925d235631e487983bf1bf602fc00994a9263609845f58d011679025604a91ab2ace41641ae819b157e2efc0988a3b265a09448d583410e9a2b0a0cdd2cf2356416404a87c3265a1d84b5981c303361c1c9d4829f0c960f0c5198cbf0ce21d1c25f811d09ce4e6a14fc71f0002196c7d686251e02)) (q (ReplayFast.packedGroup 6 0x7c12b81bf09b6151e936934721d217acb19824289b7095c83f853323c600a46ed42578b26136c39585310a323f04ab4801f20b205fc9d381db014200fc12b85950f7e151c9b481b10fd2597477a45478e76151a2cacfc10eae277c2a3d6af0de21bdc14d96c91b762f1a12bc0a1007e076c2af8fc11ece095c3ab8e5513bd095e395851904ae27e423e42578fd2094479382570a8e5b741da85ab1b7637ac42884888a8f0ba489282f489b71cac28c855f2ad2007c82c8593010e136c3f485471ece01dc9b2898d1136589c70089aa8a8f2f0c5e08bc714762ec4279897d26ee0944174958d1799007e41e8595003e03ec07a836b02e638142ea8247000241640a7846503da4364395855f0b92098c9be811d021e4e2c17a8546803f175468a801f0bc520f60b985d507a116560df836b03da1cac2ca958f24da5baa2cac36b037e16522b2c1c10ba631fa1f4c3ab1b750df62f480010c1e1c8438e883d0c52189c3238d8907d252a4a9491f70aca006c1be83ce935b4174289496d823a047c47c496b8c161d7434c80011bfd182e6ae860a92b318244d6460b8c1625644db460b8c16259e3ae86cf2d4a1b5c2bf80010d263624a4949598c16256434d91e292b3192430589590e0634b24acc60b1c26045a305c75d0002182c4a7864f0cd218248e0494f9aba4faa4a6c2cd285d247e2bd86710ad1221e0e190f2910700f406b915b1afa0282412c3b325ed1e8638887468f3f0ecc224476da6b219d49b683631c191bfe2b8839e8a8315047e946878c92516a01cc0390aea4bd230dc6b32b1917863898ee28b9f451422341d9891e146424681d901ea03ecaf98fcb25364d340c3854d0a9e157cae8906b00f64d5c2e7861b0bc2280411f8dcd04b238441898c0e8bc3157c2f0461d9c2222b230dc0f501f6061c2af800121b217869be85c9115a23ac70845cfabe6153c2a685e100f703ec07a9075179e173c03d8f748bc357cc2a795d11f96061c9a6855f20d615340b7929b01f603d40df937d038204740d78a01047e37346074521a562120a0ecc48d091e017428c81bf2c06419487591452a0e4684087810d06820da438f83630e421c3438c94bd03b20f3cb688fe683b3049c7b5844b077e148426b93d92c864c6c09381d9140914862468315115a08140ec405d837e00041e083c50afa580c02e906521d645148d0810f0e3e0d8ca5e95c500021484772895e8a431c847278de513222982247c48d0c36123c02092e8891f1bbc24681bf074e5924343854b0a9e160439583bf21660da41b192e926fa0a6c24781c10bc239ba247c6ef0a9e1cac1b190b326fa31e424684890a9a081430e84650c723f8c4b9823f181e39ac4a7894d1a221624251848f0a4239cc6c28e091ec9187697486ef037e000430e46ef837e03d46784687891a59241d3858121661cac2a7854b037e0004244906b079e4ba40b69153077a187686c8e6f18fd186e2be95f325d117864558198890f0514a429384883f06fc00090ad22c50ebe0dc87a086eb0004500822d13d5090671e82410aba558a0eccd991b26422464a419ba1da43aa02ec91f228a541a016c37508960764627802d265a30d402e831306162d4c6128c1b0336312c861848103fa0f0c98d419b94a606e43a982e906f21fc43ee802d1172528c9258c2b03a64c6c2d286d10db21bec34e86190e8d0176016805d16a6017e2e9821c80bb0764627802d265a30d43a9820500ba4c6c0e9922d023217846258a53005a4cb461a81b906f23a2c3f884d50fba3a449258487083d0176529802d265a30d40dc81d906ea112c0cd81ed189e16941e183c50bc24d0434e8e971d163a2430e805d00be0ebc2ba88868bc30bdc60d437583b2313c1ba8a52883f427c612441b862258ea0cdca5303b2313c0cd837588be37920cdcbb903b2313c0168a53117230fc23285fb033602942d285d30b8e3d24885853d0a323cd4a2f419b805a1d043a2819b0ba614f20cdc02d0d5e1d043ab88ef0836066c189869906ea086220dcb53285e4c6a0ecc02d0b9a22e45b681d91ab10d1630786092925076601685cd14a622e42258463187e31240588095186a1d540ec8bb903da235a0ecc02d14a6463c88e834515be0d7c615402d805a076461a43dd9ee20f32016ca5303720f740168c5121fe1fd43c78c3f08b64024294851d09e21d6456f8c4d18960504a3b90c312da555c05494ed0f3e2ee21eecc5103b23bb461a41d9812a00b6628802d186a3bb461f8c4f005a30d452981450fe622143fa88250f1e07645dc81b918a21174b2280910bf6179430d80c70c7e55f405680ab000a018c3bc87811046201444e841f083614741ee41d9805a30d46278c5114a607b42f0845f0d0e31240ec900909e2146462591ed06d61dca343ca53189e117c0168c3518a23bb42f28c3e8d0b1a0c85945e1989e00b42f08c3515be294c0a287f510ba415c2948c3e8bc300b461a81d99dda3142016cc4f18a2259c4b58a53103e2d4c77882e9060613c46128c1b189601b462491ed0e8a00b2036c6a70b56117c3a5861f12b2443c9bc8fc30062220c444805d0fba225441681070d963084343868500da13ec2f081d90eda49a4377402d8606430c0fe8111005a02ec5b3402d87664bdc35a81110386048c52988b9212a035c37f802d1c5e00f456f8c3f011e) (q (ReplayFast.packedGroup 6 0x50ea07cc0f91ffa03e400f827b0e563f042af8335048213840f14241866a03e413d872b003e11f40f1c16f02f6000418380f501f60474b6b8a0121b209042328a610c7a4d240f1433581f209ec395816f02f6007c000929b2202085c2a58f79060e047479c95b884f703e400f8001030e0cd47db827a866b03e40c3937f22f209ea169cec1079d09ee0bc800101ea03ec73790d91af103e607c802884af0c4c00f40f98b0201042ea801f0002436c04e80f92a4a158c8368ec11dee257a0ecc7bf0a8e23bc6448b3b05d62cda08dc16b027e2d6a00fc01f03b1009e8698538803f009c07e801f21b600a200fc01f004e34540ec825706c605e408d8beb1cde03d407d811d140258d208dc02701fa009c12b8187216605e41a081d9003e000482c811b16822fa491587ed206a1f842ca8e6f01ea03ec08e8a0121b200b45fe90a703a60b9caa7411b804e095c0c3801f023609ecac186f51bd2146c522427b89e6292208dc02703b2095c0c3801f02da05e41b18d1520b209ec18a893b01ea03ec500811b181d09ee85987571c9223dc68d80c508da126212bc1d905d2009c68a801f20b24c94ab48257054a088212bcfc12ad21cac00f80271a2a4c940ec90590756095c3ab89df0dee428212bc315021e42a46074221978228ec5e1897d178d076600f81c080bb2fac28c90591e4e379472f83c51839009e0938027003e000482c805d0a664e1c2be819b0eae17343fc8f49209e54944d2405d804e076412b8363029e088413d85310e4201745f58def1b1632bc6ef8c1d123212cc63e8d6f201a379a13dd2e9044306fc0138257000241640c48171210a088449d8e570629088600f81f0804f41640138757033503ce86482f4804f009c079822104ae0d8c00f81bf021e35ccb1a963313e60a2c9af92010cae48ba013c0f3004e08846f582571b1637bc15b83631ed609ec6b781971b7e403468d8dcb038e162c6f3806b00960e3490c427b84ae0d0482c8b5f24561fb43f0827b059f1da46ec40f3804e088415b81d904ae0d8c00f814f2636065c07993c917d637bc6c587211ed637a42588891272e0b346ec40f384424c6c07982d5272d0a2e1b1963304e24d7cb61872281e7007c12b836303b20884013931b0516065c0a78e4f165225946f48def1b1612c47b580f285170b6c9c88747116e008c8e740278442076412b8363003e41640be818902e2009c167828b192e3182167cf792a3609dc49d428b8516416400f825706c60764110817d0312009c0b88001059e1c2c8d4915d165214e4791910714c2119471f42cf83b2095c0c48221003e41641b1817d004e065c49b808706821c8c32b86f510520b3c5678c86859f283c26882d3276e41f2145c1d90442007c82c825706c605f40c48027032e021c15b834116be06f43aa922b0fda1f8413d8dd91b1637a46f780cb0cce0a2c3e9888d114e1f2213dc36316ba0d04141900d1ff240820cbcd6f059a5a9a013c08706824c6c013937f0e46195c37386f5105209ec1678d6f2d4e268c14183350152065c5148b7b17162e2409c8b4c832f065c5d58b7d225e2d5a0cbd3390fda1f840cb8a2708be49ba0cbc1971ff22d52167cb5f16ba2dac0cb8b4a804f4c6c0438341000217e41678b5f144a2d7401381bd1a3a45745a5958522ea2daa167cd6f2d4e0b3c198d3b720fa00a2110c2570682007c82c82210e8a1d0c19885f90ade021c0be8171272a4c6c01396a7062a182c05240278c322d7c512922b0fea1fcc3c78885238a009c5b1862916d515be19882570e4208843a18363029e37a42f18fe91ed600746f78deb1b160a542b784b11ade03ca2f1c1d904ae0d8c00f9059263606fc0c68141294e4fb44c6433184421d0c0ec82570682007c82c937f0a3206040c48175272a4c6c198844b1d5e523a198d31b129635bc5f585ef102908860ec825706c6007c00090592b5a178c110873b0e1a1bd4379883d26360cc413d898d9ade2d7c5ae8b69225e2d2a198c74106622b2413f483d83b2095c1b1801f107a2fac0df8ad0907b007c12b83631ade05f40b8938122e6441c409d3ff17491cee00f825706c6076482c80012b5a178c11087230e8e14640c081750e76167c9c9473b86824c6ca478d6f12950886ad685f90e162ca46b7873b263634745128b6b16ba08845a5473ba85e167c10094af21e9178e32b8b290c12183c6b78f4f1e7a0c549cb881289b7361cae041d989b635bc12b8363003e40347c981d904ae0d8c80685c9003e41642f1904b17d1178e00f825706820d8c80685c924561fb43f0904b0b2907666dd89bb031207622e4d059033516561b18bdf06820a0c8068ff91f26301a26dd0590336007c12b9059178228ec1b180010b2a23bc26d45958eae007c12b834120b22f0451d859524561fd442e80010e461bd46c38bcb179a4dec5e145958a322b148c044db8eae0d0491587f3110a1d5459a85f90e16136c5e6845f24e2277431f8bb1178a169498d95f700b23fa226dc7570c12183c82f8f3d285e3f3498d4257803e416412b87e909b6151e5e08b350f7e0bc44778bbc89b7095c00f90590fd22f0451d81bd0eaa43fc3fa885d09b62f3422f95c70a3241fa26dc759218a2f0c5e5845b2db5095e26d82e9003e095c82c81bf0a8e41fc0ed85310a661c548f1912505ea2dcc0618f3689b7) (ReplayFast.packedGroup 6 0x64383871301f601ec07e876d037e0174000905921921d1c10e8d190af618bc405899f1bb5026e07d807b037e000414f801b1e4101ee00c85330e221c1404d810102ea01ec0bcca31043901ee299805d00321d140bc88ef2192474c33a807b26b105e60b780fb0032001c83a874500321c1438881bf00ba00041098d192792095c78f90d282eb04040b780fb00323f2c07a809b0e3e01742998711264a1c140df8001029e0c1c18988eb23a606bc2b58a0121b245c4684821704b251b451995488203026c00c871f03e1026e02e8383024e01741c181db00321c7c29981bf060e0c4c8e994c120ea062c7b3809b024503e66ee82a31b15026e0888c0e80bb07b41b5805d04cd02666d08da507f636ba02ec09b06d6107c0f6801f037e05cc1b58019000203f407a80fb23a601749fc9273261a23cc04c8d7d02d61dcc7178d752636085c8a984ed11a501760df856b1f0606bc6ba80992be1007e00c869303da05cc3ab80010d323e5c1b5801f114a0d7c0df80f501f6099c12f816b2c720dd4962401f80321a4c0f681730eae000434c8f970d3606fc1b588a51ca603ec0ca877308e2098c11a90768033007c0be810100ba03e400f80192536087200cc17b020201740c281870a66146400c801f040a05e463e8bc714c605d4048863903c635746a58d4f0ffa34fa0bdc10100ba061c07c8f6882f3040402e8185030e00640bc8181042a15740bd817f047e4d1a0bdc05d020205bc0bd801901f207a400f4215830a061c9ab8bcf271608549928d01178508565e785eb00f506060bf8321264905fe2778bc882f305fc080805d02de05ec00c80f9003e06040bc8fb9194506060bf810100ba05bc0bd801901f2007c37886b50d0206040f4c2911a3106067dc920a82ff040402e816f02f614cc298801901f2007c06b83ab090a05e67e88d1880bb040429985310a32006407c801f02f2017439087090e2a158c1548f2702ea05fc1d5848309123f4400e949d042505fe6dd8ecd1bc905d6648802d18fa2f1c531809126ed017602e80f92d4d0176080817f030205d40c48341003205e429980f9003e08542e9825100ba07a210ad6bd20c6399c35795b9042905fe07c8a0f003e03e400c81010a660aa413a825103d23d9c992817f26ca155464c821283d313cc5e341e39f82157c171417981f2007c2e88a0e8203040407c81268203078c080872b02f205b400f80f9003207a405b893b1a3107a600f80f90032040439590b3051605a60008e2e820300640b480f9003e078c0f4871702da05e43858101042a45c416e8b290cd2516a16ecf7900020b740d780b71c5d0a2e0bc816d04f504062bc816928b6040213dd3991a3104060f4818303c605a407c8001201607e405d80b70202436c16588be83d305a407c801f06b60a2a0f1cd7902d3000400f81691aba3eda0b4c01f01f2087200cc0f9003e05a40f1801909b209ec46780f501f6340c0f4829f05ae0e3213dc1e30032007c07c827b05af357410e40198002007c07c8169066a006416b872b024e0e360df818302da03f407a80fb14023efc1c68e7104390e360ef957f2e210cd60df8169000204fc5e78363046e0cd40c780b91c5d00661c6801901f2007c31788c6803303e400f80011a3a09f40f48018871b03e400f85eb118d0cd637b936e85af1d5c4ea428b812e174c36e416982d20a2c3ac8e80851705a412b876512bd09666c08ec31d423ac47688d45049e1cb212bc531271609068838d7083c7007c0bec0f902e608720b4c53101f2007c0b4875908ca57341e1821c82d3007c0b480f902fa078c11ec5d10439078e70f809682fb007c0b48dc70a6614c407c80010abe1c940f191eb0de21bcc4b995ad1372119436e95cd076618720b4d18701f30b5c1b5836302fa08f407c91fd12bd03e60b480f925d208f40be82d706d6095c07c85310a661c6438681811b8e119472791071e3a4804ae6828b0766138c75288ac847b05f416b836302d2095c07c801f060e06fc11e92e90a661c64b178d6f2c0622b211ec17d05ae0dac120836302d237940d8823d14c1090616b816901f209020bec2d706c6095c07c801f0eb205f404e870b0c1e18246ae8259165219246f288772299096600087451e9e3e74792417d803e05f42e8925c82fb1d6416b836306d60d040b480f905d2007c0009059066a4dfc314862b0a3214c429996b7291a2fac68482591dea3a7c6b7817d1d925bfc40843359c9e3edc8bc42e389c211f216bc16901f2164a0f8d58f24da06fcb75417d87d254ea0b4c1f106c605a41b5801f03b60c1c14a416982fa01cc0f8836b20fa03e40a7816882fb0b5c0f8818926fe05f41b1836b066a03e400f814f060e52f46b78f2702d200fc0508079137e37920f8c2d7066a03e482c872b2ad21464298817f03e201dc171881d05d200040888d752a0e00fc6dd87e92b690b8e0d680f921d507c616b872b04ae03e412f8f6703e220743f4811128490b5e19a825701f24164171838d05ae1c5c84b81bf06610e3612b83350b410b5e12b833520b20b8c16b835b2d4a14ac01442d784ae0cd482c82e30e1605f41c687470052160483e93b705ae044453c438d84ae0cd482c82e32a4a00a219ac01f04f60274842427b8eb2007c000827b1f6e3d2c9a8427b8eb211f4a05865684831c8497441e38dee)))) (q (q (ReplayFast.packedGroup 6 0x37408d807b00ba006482c873d0e821d14518865702021dcc07c85191e4e04847b381d920122f02090d381114a474a080c01920ea026c02e8101027a4e02080c7450e82026c08d801900020404090858321a217dc0ca41218136062400c866f01ea03740df8d91034a0482080c09b02e2062400c866f01ea03740df807b00ba41640a08f23062a1a8477e85831b221bbc96c40f5a0ea026c06e81bf023601ec02e801920b203d4339813b0202050418a9283021e05b4389870702e2009c35e82d51c59009e013819882db03e47b38bc682831b3c36b896b014904ee00c867300ba0004840938127f215542a685ef23a6120c3588d7a820301ec82c810116e6376a080c0dd1f0903d682c80dd037e01ec07a8ddb224a2dca07ac11b00ba006400080f50d9e1b5c0c040f580ba416483a8f8f0136021c06e81bf023601ec00c831523a6043c9c080f5015206ac0808f230e7a1d043a28a310cae4c6c74e8a2f170a3fcc8ac41018356206c0cc948104ee04e46ee40f5903a5b040ba409b81ba06fc08d807b00ba006482c809b01ea349c0d78141027638ac080934b02da0d0409c89f317d607640bf8ddb02de2f7c6038be921fe1fb43f0920f17aa0c2c60584f120d630120c0c8d7014905be00c80dd013606fc07a81af0276349c9a5805d02da1c7c0a08e2b02dd05fe02e811b037e006406e809b01ea06bc080813b1a4e4d2c0b6813913e62fac38f81411c562f1c0b7c48f1b2105b608d807b00ba41640b641018032037404d81bf01ea349c08d807b00ba41643378f4d020205b699280f903b20882080c0190e3e037404d81bf01ea349c08d805d02022fac568813d9cb2474a080c01900f6416402e81d91bb61b3c18a86bd181d03d60d5958f0e3e063206ec1bf023601ec02e8019000203d407d813d01ba1464298871f0e221c140b796d72502592c9928a0121b214e408087451462195c98d8b4714422ccc59f8b45167a054ca85410180ba342403d905903b2046c3a396b7092e34045e78bc317ba2f9c1a18e9e81bb017403d813d01f603d40df811b00324164080876d20ea03740b68191028249cc9928e4c82db41d4072811b00f6017400c8683000241641a087130e0e04e40b6802713e606bc13c82e717d643640ec817f03022f045da8bdb03aa2f420c0d0ff0fda40d40c08a3b17622f14acb8bbc830343fc3f887db056905fe0ec8b3516762cdc59c90ff0fb20aca06ec0fb003204043b6907500ba01ec09e80f5037e046c00090590e7a1d043a287731462195c1a0816d035e02a450090d90a7258d498d8beb27f628845a08b3b168e2ccc59f81d911aa0374796851b16a2054c1b992250b3a10aa080c05d00f604f408d81830ee6040209ec11d038104060b5818301f603d40df811b00f6017400c800120b24edc47c8e2f14023de409e8bcf06be474c080413da4fe4d2c173867b040e4c6c36b81988237017400c90590e361c740df811b027a05fc0c0803d023a26c20c0d1e3037e425c4eb818f1a4e050409d934b1c564a846c880f91f1e1a3c647417f827a046c0df80190e3a1c6c02e80fd212e0cc209ec07b00ba070208dc1bf00321c7438d807b00ba41640c98f890322420c07e8141027a046c9ac935f03b205fc73a8e931d0e2f845df417fa4e61c748548c0f0d9e1b5c4b380a482f30faca5841759bd2379c7b38d8b1bba372c6ec849b06322f7a03dc175003201ec38d871d0afe064c7c481790cde06fc07e92870d4105e600c817f00ba060433986930d2e05e20c0c01900f61c0c38787472d4a15fc00085691c8e52d20bfc01900f61c7438d805d02ea064c7c48f7d023606fc0d7417d8cea03e20bac01900f600040ba83130da608720bac01900f61c7438d805d02ea426416b80fd095905d600c807b0e3a1c6c014902f210904e638987070e8d04363258464813749b438f939e80f701ec0bf874502ea00640be809b02e21c1c38981bf02720434319821721a64d4c6e383ce82730c1c31a94da821b0c1ca6d407b82fe05f4189809b02ea060c00c80010af6580c2e8807b0ce62c1c77790eb08ca0434722407b82fa05fc00c85d10002026c0ba81830626580c108857b00ba0d8c389834100f63e4c0c092011dde18b4a349145202606141e283c31b2238840168cf519ee04e4345418588860f046c883f9005a33d467b8c0f02735a6c09c8cbc83030844183928b0626060c2c881bf024645149a9917714c211943f7848d1cc105fe0df809b02ea05c400c817d0e2619c4383874702fe06bc0c1914482ff0c4c183811127361afc2cf821682fb026c8d6817482f74b946ef417580ba01ec04d81bf0002398c3b9817502d605ec0be8df1127609f468c417d82d603ec07a81bf00e6280413d8e2e82f7006403d809b0ee605d407d80f501fa01740df8001062604744b691d3276e04047178f6700a636a20bac07b20fd026e03d92e900f606fc00c800101fa03d407d809b060e0c4c8e9881b02ea398c737816d1402436431b95b9057105d602e80f501f6026c08e801901fa0c4c8e9810117d60c1c03d81bf126605d439e8713032205049398179a0d6303a0bac81b28da27f48cd8216820306fcb198f74813703ec03d801901fa1db483a805d01361c4c383810117d6087451892072919040604d80190e0e1c4c07e81010e8a05e2080c09b02da) (q (ReplayFast.packedGroup 6 0x7a6481830722122bb457e8f8b03a60b149348283160635bc11c8f00810b240c07f80f71c2a28040f481a3023e021411b822d19620db474341e9822258cc88441e385f22bb20edcb2103ab12041d48a1902220754afd8b1883ab02c49c288a3105e16943fb814505d2535a0e7c205062a12044329264834b5c4427984ef19f9008e0d2802318fd06962f588b08047008c3288982804717aca1c923100fe008c6998f73047e1bdc00d949d1ea2085a011c5eb047e1bdc918807f0046006c0e786690796069446f871d0e2e03d48198f512381069637b833b0ebe00a429594490dc9066e0f6826482ef16246d6416b841625520b4c57b0eb226647c8414785564c6a06cc73f0e8a5a94aa340a19a0217b420440578c161d742e686570c4a49746e2805700021b6c7ef83cd0b060f7204dc74f075d0266309811b014501de04a805707860efc231807701360284051809904aa086c014956524ba4a7c8bc86272932588406c871f0042161429a947f222d03668bc86270eb2559492e8723028e03646da970b245902661df809b00520f0c04c90912e1502661df809b00520f0c04c931b212248b204cc0a1077e026c01483c3253e118c02b80990aae0ef4848854f0aba155c91694510825026604a844b07860efc03b809b014200a40519673013e05a412f9299043e0ba4231800102d605dc8488dc303360264800419b8952377a0bbc54d0a963c020b5d3bb22f105a6014847c81430efc03b83c300ae0254b018eab0335026e093807788c60efc1e1803d0136045c86580770142220c0f6925e80ef432c03980772212087408c409bae0e05dc0b591532e0a05a202bc057007a118c04d929f013e59f403980751a66563204dc46307861d7402b860b02ee05ac04d91532b1a0474877943e80af0f0c23180572cfa25ac423405780ae43ac94f4193a712090a0c8d5570e45063e3349036831b2de42e7418b8986131c39141878e8e3e84b51418580ba028a0c1c40109f1060664b963c82ff129c6f741758a2e4cda0b8c1ed2d4a551c322416f84a213c4579416d8d6e05b4556834b16f505b61a89702827f1134229412599fe2fa2090c023051e0912070c0d90e3e1c7409f8ffb024a038409081c081c3036434d869f0e3a19d40e882d10272362477780e108ca0cf2092c12506c24d647b9412581fa1c74070805d06da0c5c9a180d90d36123438f871d2d0e0c1c0ef91bb2149036606c816f0e8a017433a816d2506049438e83d1079a31fc21a81712636085c0ba934301fa2fac45941758cea05b494180d918fe05bc3a28125079a0f4421a8171042e3fec945835d062905c6166892321964f5c274416f8cea05b4941812501b21c4c3838139079a31fc1688dcf1f3a001c1ae83151dae5c2a0b6c12501b21c4c38e87070cea1a640b781712b824a2c194816c82e31c74389869903a219d406c816f1f2e1d14052416f8dae15920b6c299003a3fb49eb934503a20f348268569055a3fbc2fb41258e3a038206cc67506c20a6c00a96490cea0d8414d80d900461c7c14b93590e261c7438381d102da570409c8f9d16620b6c07e839d1f4604920b6c67506c20a6c00e8297201a3ee40b6857b194d05b633a8361052e074421286a0828334b4093413f81c25bea090c3611595038638980e10e0e04847ce8aca8243160c33a80e1053607447778297201a3ee400e94c3027e0f3c2c18675024207440a0413f824219d4070829b002a0a5c9ac87070e264ea42c183a71ee6408a070c0e1024319d42c181d11b1204841e2917882431c4c32d40e182420054b24813f027219d4a03871f024203847bb828f00460d841ae83290b0603f43898707068201740e8869b02da05bc08a8f4f07660caa0b7cecb0d7e15541f7844114c2390c4cf8ea91ec23d546bf84031d3d05b61df83c5022a1afc8498a151f9d04fe33a871f02420354011836106ba0ca42c180fd068201740e88eef17d60a04232813e824305b433a858303a205bc7778465024105be33a829906c21c4c09c832d05b647720b6c6750532160c389870703a23624ae0832d13fa049a090c6750532160c389867503a23e4402e836101fa0ca45f582810b063f2c33a812106ba501c38f87130e0e0d040e8813f2b822c1c0b6413f9dde52a47648be7147e2fe45f884572ade3b3c0ac8da68243160c33a87130e0e0744090909305b615a409c8ff71dde35e2090c5830e261c1c33a81d102424ea482686bb0b4636247778552824319d4389858300260d8419480fd280e1c7c02e81d117d6048409f9649097605b60d88f771d523b3a09fc1d10cea1c1c3898583065204842b48361027e17dc0a0ceef08c904fe6b482d1027b0f1463f41219b121e1c7cb40fd80ba03f41b080a28203377c01a8ede81fb19d402e94d081eb424c0ff40dd8002362204dd1532cf901ee13488b91bed006603d801880bb006402e807b8d3603f403d85c880bb026c02e801901ea03745e781db2695037604d80dd037e017400c80770202474c9c086f7027e0d8c0c7871103b6530449d9125092e0b443a34101803219d43ab869911de0d7c29195ac81eb026c02e8019000241d408080f5270215542a685ef1af6474a07ac0f520ea026c06e811b00f6017400c9059024206249b5813b9b56377a090c0f91ece07645df8e7502825972080d0750136) (ReplayFast.packedGroup 6 0x6948e989e1048a15ec1e890911ac50d8e020803d03be42ccac1957f1fc60694ad290431749019e2b3930f1d6a3b749e88ec4804f00f4020904703da09840c0811d023e073c38c870d06c20d9c29a806706160c1c01381a4839f10241b18d00804f3ee435e900d0a12009a033c041007a411c0c0870d0e32099438f81ed04c20d841b38247005e00440e7820100ce34046ef8ded27a2378a0e7c519023e0474174803d03da09840208313039e112c1b18d011bde3a142538dde839f07b4020803d081237941e48085122a06920c0c03d208e07b413083610082005c00981810812077c680871f0e3217d49d7929900ce389c1e692f70b2e428415088ad0b8e27120c0c06d007a411c0f6826106c20d9c1a08015002603940e785190e3e1c6422482a12c7a060414a867911b6375a224cc6f14be31943aa81311309073e036803d208e0d9c22684491bb6174c6f481cf0a4e332417c8c7c8893113401e904706ce005c0088449040e567c2128eb91bb5113610e939708934f9c6f442a19bb60a846f741878862061a220c66125bd0a3668d8de31bbe0a3444f443580022c22216d5810062348a215c6af1ca510a62de8b26883f18ac31386292a1e52a21bec5e90c2e1c5c1be440185ca32b492343f9a63628b21f7ce9924c50fa62469649126d0f7602e806c877b58e481343ab8e9e1d2c5f6438da7fe382c3c44383826248321b9c1971b7d0d8e30385f508650d6e2208b0901aa570a1a2c2472c46373219bc49310810cd66b684430ce619d479543318e8a137c224432ba48a386a18cc13722c10bc6b2688e885cf091c0c242e3a5ce227216ec04700921eaa16dc0d90a790b5e08793d685a7023c0488280858b01b43da8280856704f453042ad80ee0f32155c10522850aa62328e448547116c67b4253837202c41299158853f079c97991f5232a42e43a2822b04fe42848b0428f8eae0a1a145c2670c2109ee255895084ef103c6a5427581ea4c6a11bc15900d904f60f6906d2a4a110205dd6cb1e9902de0f6852b0bce175c72d8983077e512483683c501c604f423289bf08421ee40d580b70176444c83e809704ea017498d8c631a9234dc6a18d4b1a822adc038823684eb512472d852b0bce0efc83687b90176204404bc3091e061c3c38b8096827b07b409e4265a75241341e640e383da1c6c21b866913061c540b886b30d62405c02e81ed0c2e17a434387090ac61c543908465000200a44df934d1cfe24d40d589ed074a038a04fc03f0146027c0f6967284c7097c0514259a476244212bc2691b0508fe3c2879702b2105c57441058eb2049c11f8d5d0ba2041400081c10b86095c1178095258e3dfa12bd10904c2097c0d381ad16e108fe3158c970ba200040e085c30b6e15a41178f312211041611f862b00024adc11f8d5d0eba18ac00084db047e17042da85d10c560004461891b0eea417c1178104847f18ac0008220846f4b6c98342359d6e5a320c9c6a30f5d04163ae85c10b6a14f446181050be6064a110c34511ad086e10d886506ba57da10dc05d0dbd086636781390d261a646fb42158fd24a2c07c41e9840a17346e290ef03fa4c6a0f1c7050f41076e0f685cd11b107562e88218839f149c67c4115a3ae1ea2042c1ed229501b60368b1d09e20452036c085012a286408a86c112022414590881f0222070c5578ffb205a048cabd8afd05d21f2c5768adb00da2c641d980bd0f724bdc7df968310da14341e6962707dd045608a82e9039e2c84591831306160c445578afd15da2c2c42f81d50fe22c743ee924b0aa2076c0f44115964604549968b0a822b2c8c0e78b2103aa2c7408a84ef0caa2c6a08ac1cf16422c8c55781e31616075458e8115042a2bf435582f110be1fc43f687dd206a492c7ff81da842b2c8c0e78b2103c62c2c0ea8b1d09de5a5458d41e9839e2c8458c861f1432117c0dd81090d560bc442f869d0fe2082ca0d4115839e119450c8b21155e078c585845f022a3a3a0f1d32d1645073e0e792cf2b3a073a0edc33715b5073e5858b23039e076c4648afd05d62bb20edc1cf1646232457e8b0b21fe1fc43ee85d10eba240c0ed958d286211ac58e924b03a63f3a0edc3131645073e5858b23155e02142e68b1d039e43fc3f884ef0fba2c6cb20830b15fa437492541cf85d20bc4ac686b315f9045617b8aec810b430c585808516461ac40ed95d50b9a56340e78fcb06260c2c9f4931b155d021658581e30e9e1b0450c81b906f21fd4416811507520ecc0428b19270a2c8208ac74f143206e41bc87f3110a1fd442e87f1112a430c00092f718f21d142798b1b022a07a4590905708be14640f885a5079a12ec1d183a52166383c2f482d283e31a8c31f86cb0bf21a120f4d2f7039e21b425f80211bb5073e0888903024e048c8a2906505d2070c58581e9201214640e78b1b0ace128c25284f30dea3ddc23f8db11646500469641cf96160ba448181cf0e8a459c0428c7883d32864088844b08aa44d458c41cf96160ba486189030a3236cc0f8869b1e0202142e292f7062a12eca484085a1862c8c3a78a1903720de43fa882d0f1e21743f887dd06de0ea41dd83b3163202c422a91c522da10b42148c5b010e13cc56d861907a6146458d8085024e45140f48aaf024e430c4818db303e23c042e281ce83e31d6401083a31349))) (q (ReplayFast.packedGroup 6 0x6c45fc852d182211c40dd811109d60ea421391ed180112261408471148e028c20e8d4888e30174238447788ee305223cc8ef17ae0bac5e64471a8de0a0221cc1b120111076169808d17f10b1616295b708e110669bf9178822b04c408a43d5a28a07e2124c2fd0b56256c1bc87371131090e13488b91c7204e20c8c05d025105c605580ad254d04a628c8ab70a524f9c506845b02e204a423a8f80831f119421783cc825305c4473818f025242cc8bf8f8082534c7437a8513034606a40948171088a1a7c0c883e309e22ad4add8095174906464738f631df5063e37a851303564c7492b90d72a52576c0f6824301460a040c7871d1fea118c124418f83da132426684391b4505c647386f50eae1a6c32e818f21ae4c7426484cd2a52576c2c08e151e7a47440b8418f8dea19742fc869b0eae2834473847b21761abc0f6819118c62ae48e188ed15622a9c05e818e833f153c2ae85571c6e11e2007c00f167a116c510400f8a32067c0078281036e1464510852d0dea2cf46318b411c320f5406391c5033a02bc59f948b166618d43a68751284611145a386af0a7a3d0ca7743d58f161e740b384f3068257f4222400f801e28820cfcb3b03b24022007c53505022d140998519167a318c22d800f0e5e1d543a68751167611145a3869b033e406c42687a50832499a0cfc13307a60f5459f8629091225fc0cf8c8b08330d04afe419f815202bc7c58b32801f2cf422d8b45026606dc48e89210a323fac29d885910aa216c41f88451f32031c8e2819f015a02bc0558005167e2ccc00783d30f720ea428c84190a061ccc26e83b31685106648e8921019a4a9a007c1b70a76215c4108855108a04cc7f5848d0a02106420e80cd0aea003c402839e828f08140a34523931e4c3a287c05d2e0d074606a875f03a1143630580570cb11426a7184648a0b08f40e044f98d921112276d2111bad13a698d93fa89c72f0c5e98bf70fca2f72126c031049913861a8834f0501109e1ea813309c255442828731109220ac21344e18e5e1cd4a2b931089b70c4c70f446ba18617147078f0107460082170c2e108d50e0e1a583828893112486643d788be0f5a227c44f0bc913660d487c089671abc371428f8d360a3a258c1ed0145036632380d8895b160c58344ab8c1a2be2251c1112151127e964939683a307444fb43898e8a385a02ac38900a912662b88c8484bb0974560424d849a2b1a125c24b19f5124e170849e891f15ec81f448993fe238a242c653146511f633895d888e3212c52f445385a629240498a1e888b017455d8453175e11c42228b4906c235ac23e8b8d090a449c694964f230112162298baf146e01745ac8aba88fb28dc23884451692114c5d7805d1576465c5ac444580ba2aec2228529173111162298baf00ba2aec51b844522c911c65bf8b9908a628dc02e8abb02623fcc79d834b04a1114e02e8abb146e02545c6875508fa11c42298095171a1d543098a3700ba2aec37b8361296209442968351175a2e64241c1331e7511c62298095171a184c51b875900ba2aec5d18527090611c45bf838f04a20d44a0e844b08aa1d845ce447180ba2aec3aa8471146d120e229809511a60ba417a8d311f72587c7e883612a6d11f65bf8471868e04c479d8b9888d711ac7e0446d8eb2400c32d846b8d2e53a2229ca371732116c5a4805d157614a48678095171911161aa825087f30d548b24183830600a2190c3f91bca0f1419043f987f20f0419043f985b60c842be81271e6257cc99584bd116a4bdc676829286430b6c0938a07043a4e5c5cc42db85b60f144d742db935e174c2e683c11bca29842be81271e623f2cb4084468307060c1e28581077e02dc3248651000207b416d83f903821114304805d082603446cb914922ba0b340fa86f50e120c847548de8888b060c04c80b687f30b6c0c180b70ca219241e28581042e0274709937321b60e9c00a89811ade597463e42db830602dc0008649078a08820c1c1ed030a060c16d8de50e3614dc725430983fe0fe216dc309088a3574b3782db0002379422990db034a0fbc49b906b2c0614d423f8d5888a7060c18484451aba0b6c6f2845300024f546ac445399da22d2222cd5d0c5259d2184c2db0306017403681ed00ba028c6f28aa314c206c409e808d07823afa16dcde503060b6c222894f0d8200042c081ed1cb6516c98c906d00ba2a5c827806d014629840d88421132a441c04683091a8634dc6a58d351a9e4c6c95a886f122d111616d896708890b6e00082db12b211167e585810d363dc40f6871b26321c7456042db83da111400085811cb62a5c37085d305b511166ae86e085270a4c548418383da11140c18de520da28ac5308a95027a0f0498d4445830607b42c086170bce1584836931928b637945308995027a441c22283c11e62396c04bc097042d060e2c0861300ba28fc03680a314be0d5468d8ddd0e160df43908de31bd2549c4368de70a1e060a226c05d06d9112612a95e0877b3a6c76a84911d690d8e22f826485571aa482b426584ca328463b82ef19d1099662f899a839f073c0ef418191360e7207dc2ab022d005e07d80ff002d019e6ed92791bdd009e74b8e891d1a17744834017807a411c123836103da09840c08027008200f40ef811d005e005c00980670dea0d8c3898265077a) (q (ReplayFast.packedGroup 6 0x2a241778bf300da201c0d9838d1992439c1b887f50f1e031c0588ceb08c637921c6d16b03e10bbe0f8838d19920bbc8b58cf685df0e346648bf303e22a24177802d1196597c036835d22f632f2177c1c303e20c049248ca519f20bbc63e438d95120dbc1748bf300ba01b440390e703721d5426e922a860b01b41a88c7c8597146485991ec83e307c49968cc90eaa2a240dc805d00da0b2c67b95a51bca11941c685a518fa0c141a892011f4e00b21c6cb9126360c160e9805d00da07c49968cc91722279463e842505ee520c65288650fe212043ee924b19e50b2e3ab89e5043617346f288d70c9208820f8c3051bca07c416589e5071a192c2e183c30c9e0254664852b201214640d294c529d50e365c8931b03a607c454483051bca118c67580b119f21d341658095199214acb1883af0fda40d4853805d005a5624403430583e20b2c10dc44b1c660fba0f8d5a51bca33e467b874b2aee2a24232821b199214ac8048145034a14643f887f323da225444281f08437379423282cb038643841c283032ace405410d920085971d643ad873d199214ac5448cf72aee4d0467591ed03490ace182915d08250ab615683d082fb4ffc6f240d982fa174c0f682b32cf60174387871d00021c6c2df857b01b2270c23e88e101460b2c6ed9347237503660f680d882fb17440f68fcb00ba12c41e083c520da1c740008de5071a166c0be8e468567169415944739b6e46e49cd43e19aa211cc77c431986325652182c60f0c123cf459441cb86ce3812096c12d00ba2ae2096c12d1742072c2778ba6839728d40d9812d1742149c088812d174228d400084f3088a57ec4da8f470eae1ac42408b9b27f62e2c3a383a901621d5430c93a4825b072c5c5812d06fe017455c83532456152c3fa412d83962e2c3aa8a35025a0d041b583610a8e2ae20b3d0310a7104b60e58b8b0eaa059c0968a3507c21bd437b805d1756545c5cb84831571072e0b3830506ce072a182d5fd0259072e51a8b9706fe02440c88369014635220b3c12d0d3628d428c85330a5a2e5ca478ab9175604cc0b381cb06820d7479d901f16d62df439787e7060a14fa0e5c533025a1a6ca478ab90a5a2eac09995fd02cf2ae45cb8519146a2e2c3aa90cf1e762d1c1a095170dee072c4ef412d80ba2ae47f98b6b0a7a15442a98a3503762e5ca478191011e14ec42b879d1e764bac0b3812d02622eac0728f7716fa34ac7f68d5e8aa70d2c1aa8b7d168e07b43c645518a7a017455c8ff3146a14b45cb8bab02663cec1a091a28a7b2e2c02e8ab906a214f49de87f500ba2ae42a5ca35172e523c0c8901e8a8f2df40988f3b172d14fe1c18b768a7b0ba417c82eb088a5a545bb4539836a147c977452b97220bf467c45038a320d048c0450188be1d4c0dc808d277e0d4c26ed11d0fea06743d1911502bd128e02e8b0e89131ab4340446d80ba4db21cdd1eb1ebe4652173d20723290b866588ddc82d305e430989f900ba099c2d2809f02d105e66ae817900020b841e083c51bca0b9c684862903190b9e17083c50b9a0f046ae817905cd0b8602e80a31aba169417042e7932236a2170c23f13f105e6173932482d30acc0bc875900ba08fc00085d10dae0acc382848905c23f940b4846d0cea19cc07c8095062a3d6c45642e18ba201743ac87050af6192c24283c325c64a7c3a3848d096e29cc21d87cc847f0acc36b875907361c149d4805d047e099c9928281000218e42448cef05c251b448f848d0bae37746ef85ff1a9a055c6d742e180ba1d6411f839b0e0a122413393250af61b5c32582e10812489c07c8bc28913174426290af146240142428629094639121cdc23f02f300040bc423f8c721b5c38f81df047e33bc2448ded0736175c2fe8dde87371b5c38f823f09121d6438393a90002247c780864b0c520fbc6f2423f9bda10b436b90a30e3e0ef411f87590e0e4ea40ef80010c720e6c6ef8beb0bfa175c48f92a3092e34ca1cdc42d077a077c29f887b10060e6c6ef423f8dae1c7c0ef80e10c72091c11f90a3077a10b46f6853f10ea21ec43e883310060e6c69f8e791d6601849ba8de507863ab211fc1df091237b429f823f10f5122624692851b2108fe4018cef07363ad46d0823f1a7d0ace0148deb078a37941e083c51aba0aca23ccb75154111de8a192b32dc111c60c88b6088731884a9643db884220dc1ed44279436147c54d441d80ba0a021bfc427083a3034238932d08720dfc20e8c0d17da48ac3f887dd179a11dc17484f1182a23bc1898bd7168e492c8ff81d305064c6c36b8d6e88ef0dfc093443986fe10e45f68bcd09c20d0c0df8be30a66258221cc3412bfa305420e84f118190dfe20e8c0d08720dfc1a095fd08e10dfe21c847700ba0a0420e8c0d06fe0c44238c4f118290dfe0e18a4706fe0d74238447788721d9c188869b202d10e602e84770a32131421c4477948e11dc1408479097e51bc21ccbed083a30342788439182a0ba470f81d888f3107460684c909e21a6c60a447781ca2f345f684e1050248ac3fa87a302c630443aa84bd0986495c238cbe302623cec5fc441d883a109e604805d0502149c2138bed087211e423b442789e64cb460a441d80ba11c45238281091214b46088bf90362107409984270d621d9ca4580e5024e221c174843917d9109e1408a470912) (ReplayFast.packedGroup 6 0x18e4720823f2b52028c634802f012d08fe2d2823e84bb16941e2823f08c907ce780862d1af107362e8895e836b0d8c5364173837206d450e40678c3e40a488f405182e615342bc8067042201448a1801b253e0e72028c05100ce084447f83670afa15e42a7854d039a05cc89e85c3062a0b541418e4f0422073489e831503e60b54151826104e208b46bc81f923da09741598ed303be0212159c11f002e38549d542a384aa441c6bc42838c6a09cc5c9970708ca05f6530942902f9097655e88f701ae54ea033c0671bb5088694f80fa80cf08842a7825d024e4d5c150806684bb2ea402883670a9e15340e6913d13720bd2028c57902e60144108820184ce59cc7ec405184ba15e4110826702e60a0c2bc872b0abe153c2cb805125c631b410042838af2099c395825f02e6112c2a68221258a09c42af8fc10afa153c2cb82e911fe5c1cb6492e302d211941e181f91a0e1e6476985190a6a508c1da425d8af2099c7e082c12ce609740b9915b2d923ec212ec5790442153c0b994d104cd08862bc94f3039a15342a789b922860d8413380510e55086e0008f3f1f5d0776806819883ab3cd409c41c5a0b600b2063c76f0109027604e80c72ace027602e8b2d044233740e2812d153a324417b809d201107160ee8313153a017459681c506fe02340ea8cdd0eaa0d4cab987f50f1e47146828aa51a1a1bd40ee87570002086c12e8f350d261a6421487471e7a417421583e30a2e135a12ec4db03b907560e280c780ba2cb4063808501460752111c52903e9077654e809d1a1e01745968c91103e337417c9007010907160e2956719b907160ee81c5000232441758425195507760ee8d0b044613c46874223862607746858a9d00ba2cb40d9800119220d4426b84251c3e41740038cab05de042466282c706e107760ee821b8626174ca6b41dd9a1e086c3fa8d0f0e9e217454e805d165a06cc0ee853b044314a4042421b8e9e01745969483192107d60dd8a0283e30444afd41dd85462a72063c0850a320dfc6488355153a02340d9845b03ba067409880c7198a3e6447d885b2c6e343a0eeca9d03863cec3a684071a1d07561ec8a9c838b343c17c8c90813b116c04240998e5e1cd43214097848e37b46e58ddf1bd21044786402380ba008a014c1eb2401008e01480970b02008c04e8759074e004415c80990c063a0416c4099812e008c0148581013a0e9c3ac81c50c12004c1f680152be600041df864920ca53ac8c695eb13da0e6204bc099012e37920c1caf10a362bd209ed13722820db204bc02903da41b42c080990002008c5308e5b2a4a2a5c09e852f0eca0f0404b40d180ba21b2011c02303ba026605b8028804707b44388001005216040ee944900465ac430482211c6a104a011c02903ba008c02e81ed1f96512404a818303e20004159872703aa3772011c02903ba07b4a2483bf10e2000411082b30132104c12e80d11b2e07d401141f18ca237920eec1831bc9076e05b8de4830707b4326805d03da076c014858108960df40c184b10e42077468d41db805212c40ed858103da07c410d86290c4e34241848b6f268d086e0f680290b0212c40f8844b2ce907c694a81b083b7076c22596a083bb0fdc2068e3a83b707b4014844b20da527a0eac6f7069103ae27e8de481170d5c7ed40858116086c0f680eb005a0214a798ad2810b02140f881db043607741b08cbd00ba01b40ea8cf9010a0ba40458cc9151206e41b887ed0fc21fd441687f10fba03ac0168c7d048e0a1490792690646074c1418fa9046a39f20eec1f1010a0c1c65282e90116332454481b906e21fd441687f10fba03ac0168c7d043607b414194f31cee0a1465e40eb80ba03aa0edc307194903ae5448c7d011633240dc808505d207c410289e313ce01b41a883710fe21fb43ee87e103aa33e41838ca50d4e041c0ed80eb060a32f4934828503ba0c8c11192a6860b0214174808b19922a240dc8c7d00da0d441b887f10fba1fd4416828301ca4194182428383e202141838ca515120ba410d82831fda47fc679906b25ee23d41d483b319ee4e14675430585de086a0edc1f1010a2a241838ca505d2022c66481b918fa01b41a883710fe21f6c10d81db023e005c9b693ab03561e4c65e82ef86c242320edc1f1010a2a241838ca505d2022c66481b918fa01b41a883710fe21f6c10d8d9f06c21e4c65e41d5810a0c4c0f8408b83e20c34042c21b2c76086c0f88085005a376c0458cf711ea076c8c48cc081173324177922b0fea217410d81f1010a00b4544863908be415c02e8de50a32159c798812720ba11946e3827d002e3ddc90080d7075902166648085151206e40f8821b03da022c67b95050fe62214310875303aa569432141d5951207c410d81ed010a022c67b8621199206e4a8287ed206a29ac2c6408b848e081431c85d106423a5474b8e892d9e1262042c1f11992086c177922b0fea1fb43f9878f206a2214045808503aa118c0e990a719d5022e6648755151202bc67b95a500ba18841eb826f24e2190c036808b0ada0822177ccc900ba0c1210dc2ef071a33dc3ac821a871b0bbc31c95a485df0e3467b8bf300ba01b417781f11512028c403847d19920c3469d447d836e1d440f8820513c6279c9df8353223a1fd40ce80ab015a001495387a302be039c63e438d80ba))))) (q (q (q (ReplayFast.packedGroup 6 0x4091830987d63f8a182d25d03310bd6877802f0209015e091805712d64fccac14171800a05c216cc12324b90b5e45d836c858f43344b442c18ada08260188208857744dc65f93cd23f50a8e24a8084806f048c01b429d824645e214cc12326110a5e7018b88819301240648762852b12d4946423fa30228a211dc1230cb106fe091914a833717448774183815e1ce483087d1057616320bec44b2cdd048e6ae81ed004631fa01bc44b0b02008c0f6906d14c2516c01b410b800e081a069cfcb01a6047c37083c1078a069c902905481a700740be802301a621a47e5810a81a70f144af857d000205f400383c1078a042c068804101a6570c5bc85b08217042c0be831301a6427c0918007079e219418989cc8247048c2dd817d0046000400e857d0db22692091c10b02fa0c4c069909f079e21944e6410b82fa008c00e83c510d205f40918183077e120408585b30626034c00e80011b1637a407c84a5043213643e64183877e120408585b30d9e017483283c5003a362c6f484a51eee562c0c1851f191d05f6093823f00ba034c79883c1078a15f400080d10476131c6f295c514c1034e069804100ba4db40be80d3098e48143708001078a36520bec01d01a60c2c651867d004600042ab855d0cfd034e00e8001228a51340698127004652242ab854f1351034ea2696a8803b034c0cd9145052e06fc1638299053a034c0cd817d0002119415193d905ae0b0419495df06160c4c0118757052a2604b43801d028e003a151cf3505450b5e14e802302fa55844ef4297853a034c0be830b16da0a5a0dfc29d01a6066c18581bf06be4514a5e4299858e034c0be829d06260c2c3ab8b6d2abe0a6400e8fe913990b1e16380152c9605f43ae829d00464e82163c0d3053a0c2ca60875f108d066e020805d2ba5034e14e819b0546034c3ae802302fa195a151c6cf03c5034e163858705460a74188817d01a6112c174851905ae0b646b78d8d07690b6614e830b02fa55841898757285e0a8c23283bf06990b5e225831106260ba428c8d6f26365bf2163c29d0546034c0cd82c1a28a26fa069c04100ba047c08e84c322020344081854d01a6119421989ec854737947cd817d053a0c4c18583cf10ca13a414e817d079e0104261805d0206034c068811f275610f44f6419b82fa4f642c1928f054605f4880964b20ca004c3a28b6d0e3e0294846807b2966066a151c7450002189c3128f8c84f7017408f80be82fb0f1414e86d9000e0c2c00085cd07824a6c8a2827b088e413c37d95ad02f909ee3a1929b0b760f042e683c50afa0a7400386d90da20c4c00082a30b0e17c42b486810e8637941898a61247625346f78de11b7e362c13d8de685470f141e0929b228a110c2e6895e853b0a7494d8126853b1b842608583118907de58a8c77196e32848f98ce4833f21943c1819f18f207dca3540039f4a000a14ac3611a490a2e9d9884309e90a0e01a839e84c7008c0e04121824258f212ec75307562fba0a6c32f029908fe7e586e0811701ac04541f380ba2bda0e6ce1d088906b668f86c9065506a614e968905290696011826702f1068604f826682b7001c0934143934e1662080c1a10f9e09ba050c68d0a4501fe31681f880873ccca584007808600bc011871f000e0f149479047264a06c46f240078dae00bc2bd807f28ba017402185910e8a1dac0118101215e41ac00397070141001e26291d3060e001c02e90050e3e0c340a192010551050e02e8205004639740ad81ab12da411ca39834882031b5c017857b00fe517402e80430e3e0c3418382050b221d0c3b580010046419408081a51cba056c33a82d702863bbc4ab825d0399056e02e908d0692056c13341a581424b8c05194c102b7274c12f41018dae00bc2bd807f28ba1dac900810d039901fe02186d7005e0004388848f0e0a51b433885552c4e1d1c25b83070d7e4bdc1e18614808708fc03f81a50002008c2bd80430346069c0df81c302020a2c2df866102b63bbc0fc930f04c22b04070896882b71a5c0d24101808606fc0d3807f034a15ec080815b0ce6132c1e083c50505056e0008eef2bba07e2080c0430af6000403f81a5074a132c33981bf0046028c123815b0ad2175c0808de91bbe10446f6415b808606fc03f802f004616fc2f08ddd1b16377c6f68de90822056c03640438af61b5c017876b240201fc0d28001004606a400a8043074a598c8799065088224ec2df859107aa53042f0844920fe098a0d4c07f034a07cc09180010af606a40d6810b022235d403c81f90c6211041e083c5066907ce03f857b005e0694000828b0b7e048c8799065021611041e083c503e60632145c07f005e008c2f0828a80ff06942bd86d7005e1dac000802305d21a0c072811d023e017426380ff047e04dc478865f1c2a25247ca807f00ea02049ac8beb1de6098445084e300da2f741a58bc2847f00bc4af802f08c906962bd86d7000208fc857805d23a63d8c15180232e0e077c0d242b3877a0212151cfcb047d0a0eaef8442847f1b5c2bd802f047e2144350423fa0ca1b5c2bd80010b7e1a8402e8d770ce6144c1cc40978e9a1b2c85b853a805f00bc0708168805f15ec04a85d10dae0c5408780011e661d64017946d23a612143158477253900be02e81690e3e16dc0008f3300463c04a02848d0eb2) (q (ReplayFast.packedGroup 6 0x1969bb8bb0808f0174005c047040a5c1c005821100ca001c6c58ddf1bde36fc484804b0ef50196023800b0ba24b8caef803f078a0f046f2843514c1002e011800b1bda4a7c97195a901465c1c02395df2c2601a4032821700e200fc1028d8b1b9637ac6f18dd9039200cc1c580cb21be4a9c6f7804d251e4dac25d8de107d237a46f383db1c4501961028247004609a46f68d8b1b9637ac6f193b500661f147e4877f10ea4b2c9268de1077e3792005c02300de37b413495a9220e028c02389392e0e05ec10282470682021c0118ddf1b9637ac3de8de31ae201942ef8d8b082237a42838953001501c67bd96fe8017002c37f406fa316011a032c17b1bda377c81d8fd280ab14241e8404780de0154b8395a9253e362c02380071bde01946ef80711b7e2064039c84f1bb101c66ef804b000e37bc3bd890880cb001c05192e3253e008caef961307820f1414a8de500ea108a023c0a32e0e362c01995a91b9601bc02a80871bd6011c01f964b1bde05ac86f90891b7e376481e8de0808f377c2548ddf004637b46f5856d0bbe14641238341113a002e40287810ff63f24005905100ca0024023804903660454114406f80aa5c1c05182472b524b8c94f80231bda362c0378def000e4a3c49c931b1bbe3fc49d984a90ff61ffc41988792572378c7758aab2d3901beb838d8b2b524b8c94f806f263601c4b098ddf109e3fc46ec40719bd64c6c0398147056e0b34167406f8146008c6f685730d065c1c6c580332b52372c2ef8055048e4a7c06d8dbf00e201a403c8de300de379c09d80cd0cca0f044858de080df0e2c6df804b1b1600cc2ef81c90146091c04382951bbe54641fd806e80e3028c94f824700aa56a46e597071b16036c6df804b0d0600cc0118ded0bbe072497180872c26377ca8c8387027605446f183fb00e201be970940f00da1fec41180c90ec64ad407387c3036601bc3de84572c21054694b855d0be20084b33413b9bbe0e1c34195191b7e008c6f685730bbe07241238de70cca04ec3e287ad03ae223c6f18235099e00b209dcddf10060a0a06dc5a5004637b42ef851905d2074c8a188192b3e083c1348dd9056e1eec47e87eb0fae1f5441d8f9f111e089c1128de3228e01a473d96150a0e379a03ac57d007e450c40c959f274e3bfc1d0874309125bba02ad7070146091cad4834100ea036caef9613007e01a41f48054825303c41e28de508162e7a02ac0231bda37a46e58d8b1bc637440e4803307160ffc036808502aa054402a8def0ae619ac30284fb10ea3f2441180c91fb6089c95a84212556188c3e787e712ba078419240558066372c0e4800709764c6c6f58aab1bce378406684d500a9036e011817b1bd237b46e58ddf0822177c7e94075ae0e021c03a8de90276362c094806d172228ac0d9815109a2001c49c85371bbe0b741c84075ae0e028c12395a90046577cb09803f00ea0fa46f4812900da2e4406d84bb0a22147c5ca40db9bda37bc6c58dd10ae600cc7d58a2b036624b4498807300d2021c0a880c90a6e3794b088b4f220e442423240018002036a0eac00103a9067e000819e82570004095438d8002446a18cc00106310e06000846a86fb000424e436d80020e6a1b1c00108010d6e000835a830f00040c3435f8002501210cc001043105d60008174831b00040c64357800216e21a6c00113dd0cd600089b8865f000433f432b80021982194c001091d044e0008112861300041f543058002375217ac0011e010ae60009148855b0004963429b8002271209bc001026d09de000899c84eb00047a4422180023cf2103c0011ddd07760008ee483970004723419b800238e20ccc0011c290656000819482d300046bb40fd8c7609da077c5fb010901de041807681b71d747cb40778dfa4c3a01dc03b01de3ecc40087b7112e3b82021c0010246235a017c18500ee00bc06d836702d258ea017c077008600bc94785d100ba088206dc077024627e402e929f00ee1744021875902461c34ad480db0c563f948078747078a10ec07d402791ca009a06dc05d00ee4a7c2e89143021a036c07e410d8eb2048c1c040fd8ba2045c10383c5125d036e09180430e1a1d6402e8077030a0e3c94f85d1228656a406d80fd00420f141e084231bc903f6aef8021022d036e94f85d122864ea4971851902464a0494685c301fa1574312829b222e196c06d844b022e36ec1748d6f076903f609180fd00f20e041f640fda51a4b8c9408535253e4ea4091911701fa41944f640fd8ba2450c33b847f2b4e5884314810d1bca173453e81dd07e101de03b81230eb243bc02e82b9253e048cab2949d060e08f203bc759024643bc02e929f01ea048c02e8185055a068402182ad0eb2048ca298a2d0a32061494781cb00ba4b8c4e7812705d2379403b850d0682104c904941d13a103d6091956504e9015e17b82f90889010e09180571cc645e409180570002010a02bc0f5047a015a07ac0570eb203d4383805d253e048c0cd82b9060e527207ac0570ba2048c20c40578002048c17a805d25c64a7c051836701ea015c7f190b31b0e1ae40cc405780ba4a7c05180f506ce0bd409180fd005e015c18242f58002048c02e929f2b5203d408b803f2bbe0c243ac8001024659242c1869b280a1a5c7cb8473027103d63ac812306521c1c17a80f48653) (ReplayFast.packedGroup 6 0x54e34d80dd0002034c0a0869329ae423c1de40dd8d261a640a980dd040e35e20a9c7051a5a049c38287570e8e1ac43578faf1a5a1a4c34d805d211e401400e8162828305040b4875702a61d1c34d8faf1a5a1a4c02e86af0d620074093908f200a058e82e8fef13d905060b4875702a61d1c34d932d006e1ac47d78d2d2b82086c349805d0e520d040a0812701ca423c4d681631aca0bac3c8416382c60bac5388ca915fe457c8d7817d0139058e16f8a7f161e327c66c8cdb02c60424099879b0f3a1dc442b80b120ae334c820809c82831a6c996816902a600dc3ab872901c20d0402e82df0d321d1c11086b11a5a570410d86930d060504072908f135a087466d816314fe2c3c6b28c9f19b204cc3f2879b0f3a0424659877110ae41741b0959b015e415c2828239187108760b481531a5a1d5c3a3805d0d361ac401b872901c20504349908f200a26b41a08faf043a3c647738f17019e19b40bb8f112cfa410404e89750109087602e869b0acd05060b4814102a71a643498207006e05a43ab821d0a321ca41a0869b265a01ec06e809d005a18643a2821b00ba1a0c16f8d210ea2054c12e837708723e9c50d87ed0ada02bc937903504da105c126425d8682146428f8529226244848aa87f50fda16942b6882d206a394c0ac8427152646643e383d30cd6091c09e415985d244c43f887db015e49bc0ac82b482a71a6c349869901ba027410e8519265a01ec016820700ba29fc6b28cd302a630849c283d307521204640421d8d364cb4349869900f6037404e802d040e186402e86c1043a097416f8d21230241ec0a9876f0ea24cf4899910d22ca334c61093850ada467c2ee87b322fa181212ec21d0d364cb4349869901ba0274103805d14362c3c59288bd03721d4c1bb956f0fea20b461084030109087634d86930d32037404e807b005a081c10d932d00ba0d0410e8a1b121a243c5878b2503720a543a9834f08ae237429d421d86821a6c99686930d3201ec06e809d005a081c10d805d06a20d544e49701139629fc66984570439086e0b4869b265a1a4c34c805d0eae2bc4639821b06820d4c1a38bc718ce098c01b87290a320972131d5c10e8e0ce4119822084bb26244c38a63040e01ec06e93ff005a027410ec8dd2265086e34d932d18e601745788001013a27a404240018d261a6406e821b000105a634d932d02d231cc02e8af10dee319c1a386f5191e298c28f915f043a02720b4c6f70d364cb402e8169052a5c020b1ccdb02c62c3a0b4c69b265a017416f81690fc21fb43f3885d0dea087404e912b14fe359482b4169a65a1bd437b86e70d36017412e826302d10976b808cb319b609747fc8663193d098e1b7805d0e0a0b7c37a87030dee1c1c373869b05d2001c185821d013a1d44a8287f50fda21743f0826315e224f49888c8e84c70dbc16f8263052b0d0c1a88b0484c71d4475382630a7618ec79742638ea2109c22f826304ba1e42131cb052622330a12ec383241e2caa0b4c69902d21d047ae4245821e13b211ac00723b900060918000845318e412e42278046099a028c57b00a10896091835e843b048c6f9420f82464242105c123061107e60918fe283d3048c98c41e1806e537a0edc12321dd046e08d901c839b048c32b41cb824655920e4c0371a0106ce10592bc830300bc0c041a781aa251a0c3c18710a50036257800c82eb1af41b1416b8ba20d5a0aac3d309fd040615e82bf0201054628f916482771b8410e93970399036605b806d011a1d344578a8c816f114c0368bfb011a2a4201bc02303da04ec06c8023006e3cc409181ed0cd2185c2f486870276008c65a821c806f02dc01b812302a210dc26884c903da396c2b180231bca2a8c5308e1d0af2072c80581f9069a06ac0ba4037824600dc0ed4151827602dc0118654827707b4131412b9fd6038e0ce81f4816f07b4091812b01c602dc09d957f004603640e0413b80ba048c09580b703da061407180230276098c1028e1f02a20f0c4038d3f1a9e35042bb804d25a60a0a0a8ce1d153e2cbc605808d1a7e35246a58d4f0a52013a09dc1ed004604ec10281c0827707b4091813b013a0174011815101b3036463f4151945e2e145a08501156504ae6f2803703da048c0118e5b00ba028c0a88945080a17a4805812b086d05466f28037004622fc1e841478c6a52b209dc0232cf504d686682ba822b5aac17840db80ba027a064c75d024607a4185861a80eb06445c04071815e1e9a037c0c500c220c42304069a53e07fa02ac0690dee001c01780470046017494f92e3014653cc12f8055042e01c419d95e1035601bc3cf8d7880df085ca798e63295a42fc7dc4055804601a4023805d01462a3ca7992e3005e01547318075282a530418a90bf0269015602e92e300d21bdc00380231a5a01543c68d5f03c60b44a60405580ba011c04f802f00aa0c52034c0470046061402e929f25c64d2c034807500de59cc12f91b3296609146968555062a07fc77e406f808e061402e8069253e001c011830700dd01d602391a280df59cc12f8f87042d01a602391a300de0174b83807500d20c5424086990d2645144328d5a80eb011c04f40698626061402e806f000e011c011891300d2068c0d387450ee61ad471883cd04fe5a2c34f84df13da22a418f406f8d7a01a601791ed1af1))) (q (ReplayFast.packedGroup 6 0x166021823b00420efc16c81cb0e8e1894314862703b6016402680b305d200bc0918beb264a37ac10f8497294a50cc00d80f503fe025455f90011b1634e40c890df1bd21c7c6f74043804201643ac8e410c4a0f14740810d1bca15f40598179000e00bc0918d0917d637bca4694a528660c5c00981dd0b6212f42468dd91ed6414c6c540218042010c091804d0166026c0178d01004208ec225810d018a28ac59e8445171e02c43a6809500d6017488e806c818b008402683cd01f64c6a010c059000e048c04d802f1a0200840bf80848167026c0178123018a34040598105018902ce02c8095009a08ec02e802f0246112c16c80c505d2083c3ac8181003603d40598d1a820b026c0178123078a3b22062c3dd012a00bc091826706820984035805905d23b6c1b887ed206a1f841b081050eb20164174810d0416031428c852703f202140038225039903163aa9009018a11548e48cba820b1d6410f8a5f14ee04c41918327050a1b9c537810d02fa18ac107822f0b860ae202cc095009a37ec08283210136013408380590b9a3ae2083c1230c723a347448e970bba050202cc10506420f34026810500b2041c07dc20f24590166082810700b2013419080fa820b026c082802f0246080a082c1050b4a0a640268105041a13e2082c1050136048c0df83c502d506fe01781231a01041604a81bf0642041c02683d1020a5b820dfc10d1bca026c017804d02463554a3a8a7c834b0d0403d409b821a026a059c1912012525a04dc607013600bc09182610a09026e02e8607012a026cab5954b290e0a74091802f04c201340d2904f089a25a420987590659026e04a81230c0e00bc13082e9037e026c00381a5089a1d6437a81f9050e271c38085191a1239946f285c3078a192c0e895188137025402681230c0e00bc13081bf07a618e411d844b01361d7447781cd29424c6c4d08b3f18c62cec59a84e104a5026e11d844b012a01340918607005e098417481bf0c720a74315841f263626845998c6316761114059809a837f06fc017812317d506fe0868606809b00bc0264141806a1802026c04d0ba2083a026c1231bda087402681e50b1237841df81be809b07942b68221043a06fc10286390b5a0efc435887310121dfc11c82050ada16b4439877f10d6208c4048de31bc2050402683b12c3213dc82884d31bce362c25e852084733504b0c804d1a8e41440688d16844317440868217047a072c3ac81cd212652a400d9442843b17448c542039d2e34ec2018e8c8127000411040918122024c8c08a1683cb17446f541af850206dc0478a3914821d542949213233105f652887c7150d05ae0788ee082bf0074266414188060f7a08cd383086658140d7411784a2050453682f3011e2b9a084c0010dc1041e190811680d704240838cd100d604640838cd12cee01ac052810708260e04084c1072cf23342083c06b17020324052406b80d60974668406b814a17441078107060e0174b3c874d014a29ec11c81bb006e30cc035853b0a3209ac112875902d61bd44cb82d70e51041eb3b805d00da59e4861874d014a174453d82390642045c79890d5020e34f48f48c33199a01ac98841078ba2083c101406b814a1744102810d198e29ec11c89bd1382216442a885b0fba40d44138f990f8e429c8b691c500d6012c2c783a900624a9c03183cd0ef20c8440487b105d20c4c93d81e519a2054c3528106814b08746198ccf0ea229ec11c81bb021233447a0967902220174036824b0766029497b87b9067e14ec23383d3199a5b3442a410994f608e45d2821d1866333c3a88a7b047206ec05e81f1199613bc042815311de3274084824d0a7621643ee817d02be1a5426d417d97021aac17682c882bf2f9c6678a7b047201746f28465084205f453d806d06aa02948b240e781ce057a12ec00109b50876667862114f602bc3a88149037626f44e0821d08ca0174052853b03ea4cf443388551326467c2b690350fc2416c2c6858b0096067a126c05d014b00dc036826b0a4e029404281d51e81092e232821d829237920cfc5df00d600c403192a70ef21df47e4854904960a247ed41198d823d0453d8239006e049c07f80f70232087466383b323da4bdc39e90788233070419081170232041477f819e84733ef40868148844300dc03d958304ea591a085c10b02ff05fc6ef421d88422e920a9c05d15d62974637808f02fa054c63b845701621d44111421b84ee19720bec15318ee29740be845d18dd05f60a0817d00f60d040a98c770ea2297463780e38a52023c0718f3a828331c4128805d15d605042798c73043213c463a42198766044476341d5876653320a0c15318ee29740a08c1682a7054c3a682510b9a010a0a9c05d15d629740a9810d18de31c40478529016207d20bec05d15d505a6099912c82c7011c093415394ba115422f8c71021a31da0a0c76f18dd0376115825e814f06c40868d08814b0a3c042407b800200dc4ef82752ac100063ab80dd014a00dc00082750e5100060528007024e029400381530382000436681d502721a4c34c807b0eae1c1c9d480a7006e03740a0869b00ba401400b80d3060a05a20a9c5d3014b037405289f50281029600080dd02821a6c3ab80d3006e054c36780a502c61ca437a8169959a0ef20b1c69b0d9e08640ea801704f5) (q (ReplayFast.packedGroup 6 0x303a046c0210112023464692cc811b017402280170502018c38f871121c237740928de70922377a044c05d00c6047c00380232756040c23681ab29e2035c05f8001103643dc39e874101121c7c870826706760d246ee408983be0aca031c4c7000e0f442638089085a018c9aa8007097e13142468de91bd6346c6f38ddf1bb21bfc06787fb0a8a20cc6f1927709a62492044c007098e1314246931b0046077c1f940638046131c262848d085a37b40ef8ddf112e1fec4048de1000e12fc6f596191bcd011602e8023264a2fac08e80890e7a1d14367811f13fa1c7c0e78ddf1bd212840428023000e37ac04487450e7a1b3c4fe93250e3e04745f5811f039e58cc6ef93b9100a1e043fd88331bd212842168095048e12fc0cc80452d3a018c046931a8113047408f8088811b1b3c38f82d51b92026c26f80c102990226011824717d64c944f9813880b302246a4808d00b2352a046c0891a92126c066803f00ba01b429b8de5077e350426a96190a3e4bea044c4c1054600fe0348091007e023468d8091080602942078de51bce02241df8de0814b161c6f14089802a02942a18dee802b3f2c6c580912c96005401f808d0112346c2018de71dd6378a044c0210122130401f808d092a027407e8de5077e37840448d1a811b4a3c04640a59bd600fe04883c51bca103c68d8021251e0f0401f83c51bca4a6c052804703125a9caee92e3086a1142052c021251e0f146f2929b0fd237e2048c0910b4a0f140948de5081e102c0548d48812302440528de508160fd476280a980ba577a052cdeb077e3784048808d007e592425d848d1f9637a46c58de7019a586426a880d0a3a20e423740919a36105c6f4408d8276011c06d40838c7637b2033c0470a1e1fa2029c08300ba028c2468053012612e426186c1085a019a03ec02105d20d040d880b51d3d019e6ef8def087e379a029c05d0146024403e808300ce0d04029808d10ee028c24680b703de353c6a38d490cca130c6358d3e811b0084072808d05020dfc75480a5016e29240b48c12811b008401b8ded01ca028c5f5930f1a36378c201806d01b202342258a61238e0a4a052c0210b4a0a041bf8ea903621d2c6f2846507865734010837f115e4cec3108bba812301740518ddb1a36367405b4083804200dc02e80a300ce35bcb5380830e321c340488de503622984b438beb23fa52347ce4083806e37b402e80a301061332048c02108ca10846f796a71ade0174051806700a6123438c8091078a0efc6f58d1b2b9a37843629307016e20243fc8b6d2d763eec8b4931a8123017405184cf00fb008c6f6805300ba01f404184bd03be346c0488de88107014c02e808314121b5420b80919d5201b428f808d1519020e82287e30766032203ec02100a612e46b790451fda1f8c1d9850912bd019e7b480370e564f8c28c805d2346346c6f682e900ce01f487f87f510ba4c94010828106fe06c4899407d804202940a480911aa5019e010824f09c2354c05240538a5a014c01b872a80a700dc07a847b08ea1bd4296828f050e1d243ad844d027a019c07980830172014c380406780420a1c3ad844d0dea14b409e90b301ea11ec23a80f3010602e43808ca303824e640cc83e50551014e65183d3089a381c08f80bb00fa5a1c01080a906fe066409b8053163e0f342d28067180613c45ff40f58dea14b492b8513089a068c3ad838500460a1a05cc52d01a2495c01b80b90899020e29680831ed2008c39540838dea14b40418515027a1be405cc75b050d020e079805d0a5a04d499185f50106420415092a306ba008c6de811f01720662079c52d01e635bc3f49323022903ce07a80f31bbd03d6010852d1ade1fa4b538997022a008c16682d121360a1c9bf88b701921d6c22681b102960e8c6f2832b078a0efc75e40f38a5a0e5c2684069806e37b2025c58b0096139c2d740558022011c01e801106c20dac12d825501e6015407a96a7002e03dc9ab920b0ab619f49ea8245293622ac034873f03160f32034c27d00d103d602a82a100790156008803d01e601541b380e1272e11147bf8fd11bb60be44e840f38042015407987130e0e4ea4b7140f386c2049c010805510a24d5c150405580021d5cb4a96a7034e0a8201ec021002200f400086970d3e0d9c1a0805501e60c54003931b05aa04e4103881281e700841c9405580425614238894a807b00440b1802100220d841b3836b04b6091c023897b1e4e3cc46f2803d2c82481465a403d80423c9c6f28f3104a2387442883c5196a4d5c013874501e5004607a803d007e0054008807b020a1a5c093815b05d2015408392df0a321c143888ca707a2205c0f1844b1a560b4407c80fa820f008407a803d020a00fc0ad90650dea14b428a8c9b1af1041607a803d007e005401084cf20ca049c01b872b0a5a01ec0828dd305de0c5482287e90a123ec2082c021024e0ba401b872b0a3250dcb648f272ace03ee804815281eb00dc02e82ae819300846bc40c580421192059c43501ae0d6a04dcdc91a650256b43935880b30f1476c404da66a572484a40438782382a017c00110d100863ac8059008608ec01083bf05b20134059802f18f2025459e805d17ea032468d84f1016d025604a805900860b640e587470c52076c11d844b016600bc0918ded1a36100c02e81af1aa5) (ReplayFast.packedGroup 6 0x1a0c1248470807b02ac032808b007a2d94ab3808b011204e40a983b522be0694a31403d8156022482b88610fee019401e81012c76054c8af8145068201eca3184e502da052682e93708203022482b88610fee0ba40a280f180d2054a055c0ab00ca04e4180815320120ba414f40ab80ca559c05540ad8d3e1a5c71840ab815a022482b88610fee01745738065006e054c8af965b068202aa056c089027201a40a9915f20120bcc1a0814880d3559c032c0ad00ba022c0178bc700d22f2c1288a3b0112052c03281530ea204e401b8281103e2cd42d582c5014614b43ad86f50256352c39180e502b501a60178a3b011224fc4a1805d050201a40248bb080d301940a9825100ba1d6c017828100d228ec044814b20ae216c4428855108a04e48a88b350b56443c04c8bc514160f4c3b287b9078603c45e140ad820201960568089005e28ec1b7808b178e04e401b814b22be40240328341176206944cf92f315de3dca0a5c02f00ba519414040ad86de022c0178bc7027200dc0ec90090a32052c22680ad0dee19720a5c07b015b00bc0448a3b06de076487f87f3110a04e459a87ed206a052c5d8808b178e0944a1289b304322f12045c02f011602b420e414980f60942045c05d015a559c0a981490112284c8af834101162b5409c81bd2b8e21843fb814500f60ba4128946305e62aa414f8ae68117022c0a4c4f302fa0942074c62110aa216c4309035110a1fdc2c688c10c820b041bc408b811202b409c802f01d2054c0de90092302052402cd5c710aa40d442e8621221a54543a89377233e416c2c6808b06360c7443180590d860bfc3ef92fe80cb022409c8153037a571c42a90350c4209a488695150ada40240178a3b00ca08242c640e9acba02b4074414980ba284a074c02f00f6106c1b48280815b13cc128932d02a613cc12881b7011204e429395c710c21fdc03d8341245502ae06e8c58800b04ac05580ad000a03a495340fd8bb61ba47ee4089827202240a9802f2ace053206dc08f044502260c082510eaa0dbc06d81bb005e05340c1885b10c23e643fb963106f204b41748149053e03f49e1816b011e02220c1c75501b606ec29d816b0a5202220c0c1a5230205f628c809282e31084064414b8c4246744604101a65a054a077c03f1a0102de07689fa80ef2a14060806b02a6017458b876f0a5230ec03b814b26e20fe45f7407781821d445428cb9299e258a02cc621015e04040c1404387c6031201dc14d005f091c0c2802f007600dc6f78beb1bda01dc6c595ed01de010c6ef88d1109e24a46ec4043806e00bc6f78beb048e032402c86c51bd60f140214059816e01741238058816f00bc12380371bda01dcaf680ef00a6362c6f786c1012600743484077805e00dc6f7805d00ee1b0499680211586377c6ec84a72b0234ba03bc02f006e37bc02e824700ee02dc02982c51a3502de6f680ef094e39c46ef4077805e37bc02e82471bd61b1402cc0b71a3500ee01b9324805f091c0179325268e15fc0f4402f806e01dc003802f1b160174000871f01c2046c6f48dd9094a032c02c8ddf2a4e00ea02cc4ad046e01646a34077806e049c38f80011bd2046c02e8beb1bda091c7e5806d18fe032429390a3084201dc14640ef81de02720a1c03f08110486090826080e3023c0b883ae8093117c3a8931110b622147cc88550fc240d443081330a3e06ec310876f015e01c4137905b07ae467c938933d0092162c2b6819e823700fc0ef4079825a017408a82df0ea20004049807b0e1a1c6408492050a320d0425985a50b8e0a6c11f915f26f24cf45568b830e6a18848b28b4d167612ac1b083d307c60a5c5bd40038bba4ae40018fd2801f01e408d928f001e0f4208dc07902fa14b400091d30e221c7c00787050e36046c1f68181028619c40c38de5020e029c1d98dcd2dd2420424581ac8287050c0c3c34502fd060638d871f04cd046e1f281291bc901e60be852d0002474c388871f0236142c00787050e364a0c518867500f20604774815a8303269caf094b71bca37340534079a51e01e40a183c882fb4c3c38f871b04be4c3c007817d02ff029c6f2417d8e3e1c6c7b340d3a61e0902010c02101a505e601081f682e700840b941438042050a0b5c02103e505a601081b482c7008465a409d80420272096c02102590536010837e829300841324141804220d209fc0212bc504f601081488277008419e413980423c9a09ac0212db104a60108a60824b008409f41238042214208ac021291d04360109626820f00845514105804242d2081c021187103f60108c1e81f7008466a40f58042314a079c0211505036e0108a6881b3008450e40cf80422c52066c021194103060108ce8817f008465b40bb8042339205cc02118ad02d60108a548153008461740a58042344a04dc02115c502560108ce08123008462240898042320a031c02118a9003e02e80630e3e1c6c04480a3046a4c9498d800e81130084232842f00ba022438f871b0342097c2fa83290799003e10b800e811b00849fa846480c702240f1871f0e36018c260802108ca2bbc0ad8c9a80c7008438887052126022400091d300c651b40c74089804210c423240638b06592c0ca8013030d0116287802f9f9600bc00383cc805f001c1e88021008a008c0468089002e018c003802f191a)))) (q (q (ReplayFast.packedGroup 6 0x11e42368095088e0e2410940b7878a019c0938de5006e0f042be8129031a0c64261946681330b9c1b6409780ce026404b80b380b200a4050c0571bb5025e033963b012d026616d8067878a37940038097006e0f041e2857d01320e94014806704c202dc06884c3014202cc09440b7806e02dc09440998afa57cc1e283c1000e15f404c87e31bea37847b880eb1b1a379c26a8a988133001c04c40b784c20964a8680999ade00a204bc3c5005e05fa04ac3c52475022e0148d6f1ca21fa2044c08d023101de01f8f1480eb02740178089029901a6a90819880b301a401b802f00f6017402c8a3d142e0d840148a75026201d454086ed027a03cc3a8807b0682000405b88af239629fc072846702be234203ac0f30ea201ec1a0828f027a02dc53f405980d201ec02e8341006e00bc02c8075029a033c05d8361051e024c05f806b027a027428c8131011e13bc6458095016207c407d407580021d5c03d803708be01d41408b130dd60d841478b0100d62c3c2778b1111de07c406181a915f60314005828507c101d622f875100f60d04071806a80b301a403d805d06820164017813d00ea05341408751011501d603d834106c200a403a8077019e02fc28f806b203e1f9c90788ef0199022e241806a80ef1d4403d8341012609dc28c806b20ae21548cf87e1104e40e42418b0115b22c34907863520ce2bea03ac02900f60d8427b82df0682359403a8cb3013a415c42a87e111de483c64f4075805201ec1b084f7068201dc82b885510ae1f843ce922100e901de03d836111de05e203acb01241e23bc57d406980ea025c0348077150a337c673851b20ae2154413808b01d22a14a7192091b82335a045c05900ea04f4034809719be1d44542807719ce146c82b919f1876022c2d385a910b6221442a8845104e276c4ec802f09de338c088809919ae187c9c29039075213acac980fd0325026603b8ce7005e2fbc04b80bd23da2094069873d06620e54376930f0346494c65c408b950a01dc673851b20ae216c4428855108a4de404c8cd7017a022c06980e989de338a069d1ed104a0cc42338154811701dc673810f29c6338c85e84691972349c58b4069812e01a42798a7e80d301ac04b80690a4a14a42514069837601d4b0b88570f3a01a4047809709e6128a034c05900ea16ac9bc81bb0ea2025c09e803703ea067403484f1011613cc3418cd319b201748f68b0f0abe0d040b2406980d2016204bc09700ee339c03a8751005e2fbc54289db13b204f40448b17078e4c44024885718761e74035807719ce04cc3a88a851e760584072906526e2533a04bc06b006e025c29680d2812f01ac01b809701a70174060c11b00aa028a04bc07500b216ac09e85190a660b7ca8a8621012e01549f1409780d600dc01780ef012e034c5da4097806e025a028c0510209025e9878260811716ac99e8737012d01d6017814d00ba033c060874d01e601d41a0836100ca02fa03ac075005e053402a802f208e0532044c05509c901d604e84f3018101a617d802880b3016403a8069029e05b203ac069068200dc045807504bd01a602e808b011200dc12f806900eb022c1238927125628a4096822b169a01d4155408b805e2cea044c36100ba01a65bd812d14521d44556806582623cec035405980ba2ab201ec1c5013900ae6dc8029811600a45318065027200dc02e8a13005601ec147841b0682299c4f88152805700a402e8a1300560194044813904a201a40a9803d05d2518c5368a25053e292c3648621036e54540ae8f2c807b00a409c806902a601745098e6d14bd00ae02c802b0052017450980f1027200f4128808b14c6019401b868901d2299c28f93db2012296c174814881d314b43b9917e80b300a402e8a1301e20164044402b8052017450980f1011200ac02cc34113d2297a015c029011204e401e825101e2022c531805d142606dc525862112b628941b780650ea200dc344805914b229b401586a720121fb43d785190a3e1b9c3b981fb14cd01661838d311ee6538c90486bd05ca3f4482e86f723c203fc09a83bb092500f6014805d1426022c5318065027200dc20d807b051e054c1a08a6702ce4baa014c05d020203a401e80591ace00a463d81d5151500a6044813900d2054c014810104a201640b5814b015e188407481bb0ea21dbc20b95712a56074c0b782e905ca045a0b5cad50a5230620a5c7510c4202bc1eb83af0f1e1b2444482c280b3022409c806902a61d4480482e900b2052c88a812a80b300a40348153011204e4804915f037600bc02c8ad4829700a40348153011204e404780ab1831040601e806902a60194044803700f6007c14783411ace457a074c1390842031e0628de4815b16943648e69090d02ae0dd875120ae03a49bb403d811600f402e8af0807b022c0448029018e00b2014c03d0052017428c80651ace1bd40f04029807a1464032808b027200dc0558de500ba359c6e380c50dea358405e8029220e08bc19780ad0236021410c8a8a815b019402e8519011600dcad4872b05c202b42948af0815702ac0be803c8157054c01e81bb0116094405595e5037600f40a9808904a202ac28c8751027200dc6b3814b0a520644080816e829709440448751027200dc5b08a8b02030924342917e8157022409c851900ca1d4401b836b0e56) (q (ReplayFast.packedGroup 6 0x32c3368176800b0374002402d805a001201ec269007902061348080801f09a4007401584d20052047c269024102361218004810f0dd400240859d6e001203ecea3000901ee90f800480f328040024077a402001203ac19b000901c613f800480db1d94002406b83d60012033c27100090196116800480c709cc002405784fa001202ac1e70009013602b805880570ea40a68c0f076600aa024d5d70299010e1a18351028100ee010830b2181000e1fd8002805b0b3406a8045006e005c90f846d04f2280408f873f050e1dda000c0010959007e0bd8ddf2a320e7a00dc50f208d00661b8933902e5003e00d801500ba003c00c844b018a111446994e309e631746e1400f83da00bc0028055001e006608a8de4801f017416f812d0c42111402c844b001e0064515400f9bda00fc08d80ef001e3aec36386c50d3900662258059025a01b44968931009202ac5ca851900862e1a00ac02f000a00ec02e8281002a0064510401584ba006c0178015181e0174014801f1ee641948a2802d076620948f687e306620b1c07c402d805e029c063402b94862fa42438bfc803f00bc00a8c0f014e3794062805d1dd247bc0538de5006e538c1d9882523da267c026847f01a21cf43a08745079a28c439183351bb641cc28c808d01de01f200ac03b005e08a402e82df000a188401480530d2e005402284c71e6231fc10985a5066a074c00f86430896342403383c8803f1884440888b206a1fdc2c68a3d14920be4a8240158052014c01d802f006e37b402e8281000a049c003918b0d0600a400a806b014e28fc1a881590155006e0029567103e00bc510812d00ba0a0400cc76f1679004e27984ef0149001600f800506820284527810300ea1d441b5836115b2019400c4005803e001400d802902061d44527801900ba2b641a58064800b007c0508a4f0206117c3a88029000a00b4009808700ba2b6429380ed0255004e00f904700e9001600f8075002600ac03c806318460c1c0028c3702ea03fc7b9400580f613c4002406380f6007c03a8005006e00ac03c82b700c613c461b40638dee4f5486193d304660cd4aaa82f50746161200fc063000a01741b782df006e00a4031801f05f2025c22f900909e613c428c802d00e201dc0628085187a02b44c54085803e018c04b845f1cda113c56e4071803e00ac570896f12e201c46204077a3da0ecc41290b3095a12fc0ad83cc80e31d4c22e8071025e05143fa87a306a21d4c22e808f01ce01c2031c02b04ba01e200fc0b5007600dc3aa8077005a021400f807b051e026c1a0806309060242042c03b0eaa02d4042834106c20dac00c809b02623cec0484085810a02e405a809500521d5417c94830fea217403b802d006e02d40dc853b2622146403184f10ee645fc07a4077805601e4279825d0171006e00c802f005601e418688cb2cbe58ec1408341029a28e409887511e762eda00cc0a9003630c4526845f0142309c01482f9201213cc016801915ae14a4614401b815229340158079006e01ec000801b06821bd4ac185190a62457c56b8c2722ca01da00dc01b00ba2b5a00dc07b0682293401580790036026403bc30f1765006e61380a900ee2932009c013003608c43ca4005812e00ac05c897712f2028c016805d15ca311c293845f0ea2023c00280da8147028461d80b900520064572835113d2311a021c03708ea010c8bf83b905ea42ca021c043227d02863ad802b22a201e204cc0a902a230b204bc02b00f2025c0178a3906ce597a04bca57005202d452782f900ba28448638a50812b116c0484075805e2ed2015c20500ea0254015805d01460b4c68d402b840a559c0154095805600bcab38a38810b017404d40818606070c01b88cd04c2022c08e963280eb00ac996807900ba01b462384f3005a02442d584f11882044403a8c3d29c6024403c8c470b5600ac0e1805d00da13c42798c41005a430c08890f303fa03dc07f8075187a0ecc8f68825026e0df419880811f7d01d6528809101624de4451851f07520cfc621402b80b201e401582f7005100ae01580850122116c02c8e6d12fa01d404d408580b21d4c01b802b037201e402e808500da117c6f280c500ee311c17e84f1049240246208683059501de22f807b00ee0d04a63802c810b016401581b908ba021403d834122561fd442e961700ee149401640858056117402e8059006e01e4a31897d201200b428c80c08057016403c80b514a201745088459005501e6511812d08be01e402c805d154e02148c08351005102160c88b4e80f3559c0178b3280ef00dc03d85030435009e01481270ba600dc6f6802f00820174996807900b2377c17b8575006a009c03b8d3b11261fec402880900c237941e180c51d1610842a09304804f00bc4bd802680d301a42e58367016501fe050805880d30104225813b006e00a402e81270252041c0348255042625ec883926b1282376c17c806a80d3041c2258041079204ec09483b7076601a419a80370052049c00b807f05f2021410980951ff60264156829100d64afc0e44095828e05a495283330719021601b826080ff355c837829280d3010422583c9024e3cc402e812900cf157402083b300fe0f9c1f1897b00d2363c99b80850a6a474c47b4041812e174c03383c1078a017479881270082379406892f7016e) (ReplayFast.packedGroup 5 0x20cc4028ded06f60d9400b824704c2346c0408065010e018403c81991bca016c1e180632d3a037c0b1400f8006002c186800702460c0c045400b8016006c02e800b00520d0400180e5000e0ba4020800f0d82174c02c8ddf1bde006401a84a70fe21f6c69782b0801f000c0078211040a002c02081ed000e32bc009cded1bbe004c20a850f1a35004e6ef94ff1b7d003e00580290682000c02081ed000e32bc07282e900b2004c00e800f1bda042c6ef8def003236fc1c380352762366c3f887ed038e075c3fd80af0fb640d415886670a9217642ef826c803b004c005811d062a005c001800700820214016811324a21d1403e807b01ae38943e6401380a2000a005c05d00060104003800b040a08440f68caf002305ec00f92bd1b7d002e001800700161fa4014400b85d2002c02c834100321fcc44287f10fba000c3608029000e01040f68caf2a3237bc6c58ddf00220a9c14591ff0eaa0c2c00380410b4a448c7f6904f099e186404e855914e1002e01480030016001c3f4400b8006001c0f68029062a0b7c091810d1ade065c009800b011d004e174805900ee001c02085a52a3245140388619002602741f7869c80270104a8040119bbe37bc0398d8a8007559c00181090022000c0108313008a00ec6f58ddf1bde36fc01a81b327390046093800303da37b46f5856d1b160c2c26b86c1001b003443283cd003a024a006cdeb2636012c6df4003800600a4649804c800b046c04480ee8007376c02e8003000a085c18f83cf04ae07b46f68deb1bca00fc31d800d2bbe01b4064400d83da37b4123800d1a3500266f58de125961de4404966b01890016001802900120c1c10b81ed008e097c04f83cd21aa095c0028067042a047c6fe4009800607b41138205048e37b46f58d1b0ada00c40008ddf082a0e44004804f1f8a37bc022871f2a4d00061df8de121124b2c6f78779008a0004070883312a65a72001c00300520c5402c806f008e07b412f821f1bda37ac6ee8de521fe18ec02183510fda001409280d9206a0044a718013007901be00181ed048e37b46f58d1b1bca050c31d800d82e201ba001c00d0052112c02c81ed048e011c12f809f043e0f346f68deb1bba377c1d492990086378c0028f1300050036823834103da00a402c8091001a039402280399bda37ac68d80191bbe37bc3f880390d8a129c3ed8801056221fc33393c4801b411c0f68315048e10b47148ded1bd6346c6ef8d8b007200340d98de90e3e0dca048c31500b20efc74180191bc202443f880e501a21f6c15882b51bce299419b4091862a00fc6f08b871b1637ac98d849f059a00046ec89531bce))) (q (ReplayFast.packedGroup 4 0x40178029004e376c011805901ca143c022805d004200ec01c4001840a00dc00d80010082001c108902b00260042000c05d005200dc00d83131bd600bc01a80831bca00042878045023a047c6f7803f0d8a00140074001805e00b40148037003637ac01a80831bca08146c5803301da00240008ddd013e055c68d4009806e37b400d91451b16085c10282e9062637ac00a806b005e00d40418de50ada377c00493b3004a000c3ff8def10f201d417a92b900ae17d46f1401b805e00a4102805f1bb6084c00d801500a900260bd80088007000c01540438006012200ac003002900fe0018052807b000c226403b8006138201ac003029900c600183fc805b000c14040278006076200fc003038100760018c0e8037000c407401980062f9200bc00317b1003e0018bfa8017000c09f8ef48007002cb1d8003001601740f682008007005c001800b004e01040f6800f21461c7c0708ded1bbe0ef42ba82830ff620cc00c969c801f000c00580270082377c6f78035273a20143c08029001e08149658de100330f0c0348de4802f002c093400f8006002c013807e8017002c18880290006001c0078017003211b4152836700150066007801b00160c34007850f001e000c086800b06b2048c9ab80f7023a123402081ed000e32bc6ef82830ff6) (q (ReplayFast.packedGroup 3 0xbc00b82850031001601780010006017401691a3000a1c7c0239526800b00bc0008029265a00fc443801c8007007c40f8001800200bc01480271bb6001402080071bbe37bc01f8009062a129c00e800324110026000802f0052009c6ed8005000e017402c803b1bba00fc01e86f71bde01046ef80232b061464253800a800b0004017803500b200a401381bd2a0a1fc43ed8ddb004637ac0418de5000a0174016803b0122377c1e6800901da129c15a40098052000402e80590076377401780271bb60c5415b804305c600fc6df82d52ce20232002c001005e009c6ed80231bda37ac2b686c1061600140068d8a800b) (ReplayFast.packedGroup 1 0x40178029265a000c18180050a1e011402e8d1b005a0f2c01f920b1bb2001c2798030800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38692 : (runProg 6 (evenMask 217) (s38692,get4 s38692 0) p38692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h18 h24 h48 h68 h72 h76 h82 h88 h90 h100 h102 h108 h126
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6177 u18 18) u24 24) u82 82) u88 88)
  have u95 := (R (R (R (R Z6178 u18 18) u24 24) u82 82) u88 88)
  have u47 := (R (R (R (R Z6179 u18 18) u24 24) u82 82) u88 88)
  have u111 := (R (R (R (R Z6180 u18 18) u24 24) u82 82) u88 88)
  have u4 := (R (R (R (R (R Z6750 u18 18) u24 24) u68 68) u82 82) u88 88)
  have u44 := (R (R (R (R (R Z7210 u18 18) u24 24) u82 82) u88 88) u108 108)
  have good : Claims4 f s38692 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z967,Z4668,Z967,Z967⟩,⟨Z1933,Z5394,Z1933,Z1933⟩,⟨Z2776,(R (R Z7224 u18 18) u82 82),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z238 65),Z3826,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1181 u95 95),(R Z4854 u72 72),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2128,(R (R Z5554 u90 90) u102 102),Z2128,Z2128⟩,⟨Z2961,(R (R Z7497 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨Z503,(R Z4153 u102 102),Z503,Z503⟩,⟨Z1425,Z5127,Z1425,Z1425⟩,⟨(R Z2317 u47 47),(R Z5814 u102 102),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3166 127),Z7629,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z713,(R Z4378 u90 90),Z713,Z713⟩,⟨(R (R Z1654 u88 88) u95 95),(R Z5259 u102 102),(R (R Z1654 u88 88) u95 95),(R (R Z1654 u88 88) u95 95)⟩,⟨(R u113 Z2573 113),Z7020,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3672,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1025,(R Z4768 u72 72),Z1025,Z1025⟩,⟨Z1977,(R Z5429 u90 90),Z1977,Z1977⟩,⟨(R u63 Z2815 63),(R (R Z7249 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3875,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1292,(R Z4892 u72 72),Z1292,Z1292⟩,⟨(R u44 Z2147 44),Z5605,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z3015 u90 90),(R (R Z7515 u24 24) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4191,(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1465,(R Z5162 u102 102),Z1465,Z1465⟩,⟨Z2353,(R (R Z6906 u18 18) u82 82),Z2353,Z2353⟩,⟨(R u126 Z3223 126),Z7691,(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z4448,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1737,Z5295,Z1737,Z1737⟩,⟨(R u113 Z2636 113),(R (R Z7085 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3725,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1072,(R Z4791 u72 72),Z1072,Z1072⟩,⟨(R Z2024 u111 111),(R Z5475 u102 102),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z2883 u24 24),(R (R Z7275 u18 18) u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u4 Z360 4),(R Z4000 u72 72),(R u4 Z360 4),(R u4 Z360 4)⟩,⟨Z1356,Z5075,Z1356,Z1356⟩,⟨Z2179,(R Z5678 u102 102),Z2179,Z2179⟩,⟨Z3071,(R (R Z7538 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z648 79),(R Z4258 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1500,Z5201,Z1500,Z1500⟩,⟨(R u49 Z2514 49),(R (R Z6950 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3253 127),Z7750,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4519 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1847 100),(R Z5329 u90 90),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2684,(R (R Z7175 u18 18) u82 82),Z2684,Z2684⟩,Z3521⟩⟩,⟨⟨⟨(R (R (R u4 Z163 4) u12 12) u36 36),Z3764,(R (R (R u4 Z163 4) u12 12) u36 36),(R (R (R u4 Z163 4) u12 12) u36 36)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z4818 u72 72) u90 90),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R Z2053 u36 36),(R Z5519 u90 90),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2912,(R (R Z7313 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z452 65),(R Z4040 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1389 u95 95),Z5096,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2231,Z5740,Z2231,Z2231⟩,⟨(R Z3121 u108 108),(R (R Z7564 u24 24) u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z693,Z4328,Z693,Z693⟩,⟨(R u126 Z1535 126),(R (R Z5226 u90 90) u102 102),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u113 Z2536 113),Z6986,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3299 127),Z7828,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z937,(R Z4592 u102 102),Z937,Z937⟩,⟨Z1897,Z5358,Z1897,Z1897⟩,⟨(R u49 Z2717 49),(R (R (R (R Z7206 u18 18) u24 24) u82 82) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3644,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z979,Z4698,Z979,Z979⟩,⟨Z1937,Z5400,Z1937,Z1937⟩,⟨(R u126 Z2781 126),(R (R Z7231 u18 18) u82 82),(R u126 Z2781 126),(R u126 Z2781 126)⟩⟩,⟨⟨Z249,Z3831,Z249,Z249⟩,⟨Z1254,(R (R Z4869 u72 72) u102 102),Z1254,Z1254⟩,⟨Z2134,(R Z5563 u90 90),Z2134,Z2134⟩,⟨Z2981,(R (R Z7502 u24 24) u88 88),Z2981,Z2981⟩⟩,⟨⟨(R u15 Z531 15),Z4158,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1429,Z5136,Z1429,Z1429⟩,⟨Z2328,Z5826,Z2328,Z2328⟩,⟨(R u126 Z3211 126),Z7644,(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨Z717,(R Z4395 u90 90),Z717,Z717⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5263,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2597 49),Z7036,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3682,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1048,(R Z4773 u72 72),Z1048,Z1048⟩,⟨(R Z1999 u47 47),(R Z5445 u102 102),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u127 Z2840 127),(R (R Z7254 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z300,Z3885,Z300,Z300⟩,⟨Z1300,(R Z5059 u90 90),Z1300,Z1300⟩,⟨(R u44 Z2151 44),Z5633,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3031 63),(R (R Z7520 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z4210,(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1478,Z5172,Z1478,Z1478⟩,⟨(R u48 Z2363 48),(R (R Z6910 u18 18) u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u126 Z3227 126),Z7706,(R u126 Z3227 126),(R u126 Z3227 126)⟩⟩,⟨⟨(R u79 Z747 79),Z4470,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1765,Z5301,Z1765,Z1765⟩,⟨Z2660,(R (R Z7089 u24 24) u88 88),Z2660,Z2660⟩,Z3462⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3738,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1084,(R Z4797 u72 72),Z1084,Z1084⟩,⟨(R Z2029 u111 111),Z5481,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2888,(R (R Z7280 u18 18) u82 82),Z2888,Z2888⟩⟩,⟨⟨(R u1 Z408 1),(R Z4008 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1366 u31 31),Z5080,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2183 u108 108),(R Z5718 u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u44 Z3091 44),(R (R Z7544 u24 24) u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z659 79),Z4270,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1505,Z5206,Z1505,Z1505⟩,⟨(R u49 Z2524 49),(R (R Z6955 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3264,Z7757,Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4525,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u100 (R Z1866 u68 68) 100) u108 108),(R Z5334 u90 90),(R (R u100 (R Z1866 u68 68) 100) u108 108),(R (R u100 (R Z1866 u68 68) 100) u108 108)⟩,⟨Z2688,(R (R Z7187 u18 18) u82 82),Z2688,Z2688⟩,Z3531⟩⟩,⟨⟨⟨Z194,Z3774,Z194,Z194⟩,⟨Z1129,(R (R Z4823 u72 72) u90 90),Z1129,Z1129⟩,⟨Z2084,(R Z5526 u90 90),Z2084,Z2084⟩,⟨(R u49 Z2927 49),(R (R Z7407 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z466,Z4124,Z466,Z466⟩,⟨Z1394,(R Z5103 u90 90),Z1394,Z1394⟩,⟨(R (R Z2238 u108 108) u111 111),Z5750,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u63 Z3136 63),Z7601,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z697,Z4342,Z697,Z697⟩,⟨(R u126 Z1542 126),(R Z5230 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u113 Z2540 113),Z6995,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3320⟩,⟨⟨Z949,(R Z4596 u102 102),Z949,Z949⟩,⟨(R Z1918 u102 102),Z5366,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2732 113),(R (R (R (R Z7211 u18 18) u24 24) u82 82) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,(R Z4753 u72 72),Z1005,Z1005⟩,⟨Z1941,Z5409,Z1941,Z1941⟩,⟨Z2792,(R (R Z7237 u18 18) u82 82),Z2792,Z2792⟩⟩,⟨⟨Z263,Z3848,Z263,Z263⟩,⟨Z1274,(R (R Z4874 u72 72) u102 102),Z1274,Z1274⟩,⟨(R u44 Z2138 44),(R Z5569 u90 90),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z2991 u62 62),(R (R Z7506 u24 24) u88 88),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4164,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1439 76),Z5142,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2343 u111 111),Z5855,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u126 Z3215 126),Z7656,(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨Z721,(R Z4414 u90 90),Z721,Z721⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5278 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2621 113),(R (R Z7043 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3696,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1057,(R Z4778 u72 72),Z1057,Z1057⟩,⟨Z2006,Z5452,Z2006,Z2006⟩,⟨(R u127 Z2849 127),(R (R Z7261 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3980 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1309 u18 18),Z5065,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2155,(R Z5654 u102 102),Z2155,Z2155⟩,⟨(R u127 Z3050 127),(R (R Z7524 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4219 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1482,Z5185,Z1482,Z1482⟩,⟨(R u126 Z2384 126),(R (R Z6915 u18 18) u82 82),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u63 Z3234 63),Z7731,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z758,Z4486,Z758,Z758⟩,⟨(R Z1789 u36 36),(R Z5313 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2672 u36 36),(R (R Z7094 u24 24) u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3746,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1099 u18 18) u24 24),(R (R Z4804 u72 72) u102 102),(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨Z2034,Z5492,Z2034,Z2034⟩,⟨Z2899,(R (R Z7289 u18 18) u82 82),Z2899,Z2899⟩⟩,⟨⟨(R u65 Z434 65),(R Z4020 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,Z5085,Z1371,Z1371⟩,⟨(R Z2188 u108 108),(R Z5723 u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3106,(R (R Z7550 u24 24) u88 88),Z3106,Z3106⟩⟩,⟨⟨Z678,Z4282,Z678,Z678⟩,⟨Z1512,Z5214,Z1512,Z1512⟩,⟨(R u113 Z2528 113),Z6964,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7768,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4534,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u100 (R Z1870 u68 68) 100) u108 108),Z5341,(R (R u100 (R Z1870 u68 68) 100) u108 108),(R (R u100 (R Z1870 u68 68) 100) u108 108)⟩,⟨(R u100 Z2692 100),(R (R Z7194 u18 18) u82 82),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3797,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1167,(R Z4831 u72 72),Z1167,Z1167⟩,⟨Z2107,(R Z5534 u90 90),Z2107,Z2107⟩,⟨(R u113 Z2943 113),Z7470,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4132,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1399,(R Z5108 u90 90),Z1399,Z1399⟩,⟨(R u48 (R u44 Z2248 44) 48),(R Z5794 u102 102),(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,⟨(R u127 (R u126 Z3151 126) 127),Z7611,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z705,Z4347,Z705,Z705⟩,⟨(R (R Z1627 u24 24) u31 31),(R Z5238 u102 102),(R (R Z1627 u24 24) u31 31),(R (R Z1627 u24 24) u31 31)⟩,⟨(R u49 Z2544 49),Z7001,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3327⟩,⟨⟨Z953,(R Z4616 u102 102),Z953,Z953⟩,⟨Z1925,(R Z5382 u102 102),Z1925,Z1925⟩,⟨(R u113 Z2743 113),(R (R Z7215 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1020 u68 68) u82 82),(R (R Z4759 u72 72) u102 102),(R (R Z1020 u68 68) u82 82),(R (R Z1020 u68 68) u82 82)⟩,⟨Z1946,(R (R Z5422 u90 90) u102 102),Z1946,Z1946⟩,⟨Z2806,(R (R Z7244 u18 18) u82 82),Z2806,Z2806⟩⟩,⟨⟨Z281,Z3864,Z281,Z281⟩,⟨(R Z1285 u90 90),(R Z4883 u72 72),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2142,(R Z5579 u90 90),Z2142,Z2142⟩,⟨(R u126 Z3002 126),(R (R Z7511 u24 24) u88 88),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u79 Z556 79),Z4180,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1452,(R Z5157 u102 102),Z1452,Z1452⟩,⟨Z2348,(R (R Z6901 u18 18) u82 82),Z2348,Z2348⟩,⟨(R u126 Z3219 126),Z7682,(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4434 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1733 u36 36),(R Z5283 u102 102),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2632 113),(R (R Z7050 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3703,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1064,(R Z4784 u72 72),Z1064,Z1064⟩,⟨Z2013,Z5461,Z2013,Z2013⟩,⟨Z2859,(R (R Z7266 u18 18) u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z343 79),(R Z3990 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1343,Z5070,Z1343,Z1343⟩,⟨Z2169,Z5661,Z2169,Z2169⟩,⟨(R u127 Z3061 127),(R (R Z7529 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4242,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1495 u95 95),Z5196,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u48 (R u44 Z2466 44) 48),(R (R Z6946 u24 24) u88 88),(R u48 (R u44 Z2466 44) 48),(R u48 (R u44 Z2466 44) 48)⟩,⟨(R u63 (R (R Z3247 u31 31) u47 47) 63),Z7742,(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4502,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1799 100),Z5320,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2680,Z7127,Z2680,Z2680⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1112,(R (R Z4813 u72 72) u90 90),Z1112,Z1112⟩,⟨(R u48 Z2044 48),(R Z5509 u90 90),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2908 u88 88),(R (R Z7307 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4028 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1381,Z5091,Z1381,Z1381⟩,⟨(R u44 Z2197 44),Z5732,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3115,(R (R Z7556 u24 24) u88 88),Z3115,Z3115⟩⟩,⟨⟨Z689,(R Z4314 u90 90),Z689,Z689⟩,⟨Z1528,Z5220,Z1528,Z1528⟩,⟨(R u113 Z2532 113),Z6978,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7806,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z925,Z4545,Z925,Z925⟩,⟨Z1886,Z5350,Z1886,Z1886⟩,⟨(R u49 Z2701 49),(R (R (R (R Z7202 u18 18) u24 24) u82 82) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3813,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z4842 u72 72),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2113,(R Z5540 u90 90),Z2113,Z2113⟩,⟨(R u113 Z2953 113),(R (R Z7491 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z492,Z4142,Z492,Z492⟩,⟨Z1407,(R Z5113 u90 90),Z1407,Z1407⟩,⟨Z2300,(R Z5800 u102 102),Z2300,Z2300⟩,⟨(R u127 Z3162 127),Z7616,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z709,Z4363,Z709,Z709⟩,⟨(R (R Z1631 u24 24) u31 31),Z5245,(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,⟨(R u113 Z2568 113),Z7012,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3351⟩,⟨⟨Z963,Z4640,Z963,Z963⟩,⟨Z1929,(R Z5387 u102 102),Z1929,Z1929⟩,⟨Z2753,(R (R Z7219 u18 18) u82 82),Z2753,Z2753⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z969,Z4676,Z969,Z969⟩,⟨Z1934,Z5395,Z1934,Z1934⟩,⟨(R Z2777 u62 62),(R (R Z7226 u18 18) u82 82),(R Z2777 u62 62),(R Z2777 u62 62)⟩⟩,⟨⟨(R u65 Z239 65),Z3828,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1235,(R Z4856 u72 72),Z1235,Z1235⟩,⟨Z2130,(R (R Z5556 u90 90) u102 102),Z2130,Z2130⟩,⟨Z2965,(R (R Z7498 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R Z510 u90 90),(R Z4154 u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u76 Z1426 76),(R Z5129 u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2318 u47 47),Z5817,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u126 Z3208 126),Z7636,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z714,(R (R Z4386 u90 90) u102 102),Z714,Z714⟩,⟨(R (R Z1656 u88 88) u95 95),Z5260,(R (R Z1656 u88 88) u95 95),(R (R Z1656 u88 88) u95 95)⟩,⟨(R u113 Z2575 113),Z7025,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3675,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1037,(R Z4769 u72 72),Z1037,Z1037⟩,⟨Z1978,Z5432,Z1978,Z1978⟩,⟨(R u63 Z2826 63),(R (R Z7250 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3880,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1294,(R Z4901 u72 72),Z1294,Z1294⟩,⟨(R u44 Z2148 44),Z5606,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3018,(R (R Z7516 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),Z4202,(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨(R Z1468 u31 31),(R Z5163 u102 102),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2355,(R (R Z6907 u18 18) u82 82),Z2355,Z2355⟩,⟨(R u126 Z3224 126),Z7693,(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨(R u79 Z742 79),Z4458,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1752 100),Z5296,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2645,(R (R Z7086 u24 24) u88 88),Z2645,Z2645⟩,Z3456⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3726,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1074,(R Z4792 u72 72),Z1074,Z1074⟩,⟨(R Z2025 u111 111),(R Z5476 u102 102),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z2884 u24 24),(R (R Z7276 u18 18) u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u4 Z364 4),(R Z4002 u72 72),(R u4 Z364 4),(R u4 Z364 4)⟩,⟨Z1361,Z5076,Z1361,Z1361⟩,⟨Z2180,Z5688,Z2180,Z2180⟩,⟨Z3080,(R (R Z7539 u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z656 79),(R Z4259 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1501,Z5202,Z1501,Z1501⟩,⟨(R u49 Z2515 49),(R (R Z6951 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3254 127),Z7752,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4520 u102 102),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u100 Z1850 100),(R (R Z5331 u90 90) u102 102),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u100 Z2685 100),(R (R Z7176 u18 18) u82 82),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3522⟩⟩,⟨⟨⟨(R (R (R u4 Z165 4) u12 12) u36 36),Z3765,(R (R (R u4 Z165 4) u12 12) u36 36),(R (R (R u4 Z165 4) u12 12) u36 36)⟩,⟨(R Z1126 u88 88),(R (R Z4819 u72 72) u90 90),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u100 Z2062 100),(R Z5521 u90 90),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u49 Z2917 49),(R (R Z7399 u24 24) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z455,(R Z4042 u72 72),Z455,Z455⟩,⟨(R Z1390 u95 95),Z5099,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2235,Z5741,Z2235,Z2235⟩,⟨(R Z3122 u108 108),(R (R Z7565 u24 24) u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z694,(R Z4334 u102 102),Z694,Z694⟩,⟨(R u126 Z1536 126),(R Z5227 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u113 Z2537 113),Z6992,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3317,Z7839,Z3317,Z3317⟩⟩,⟨⟨Z940,(R Z4593 u102 102),Z940,Z940⟩,⟨Z1911,Z5360,Z1911,Z1911⟩,⟨(R u49 Z2719 49),(R (R (R (R Z7207 u18 18) u24 24) u82 82) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3645,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z980 4),Z4704,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1938,Z5401,Z1938,Z1938⟩,⟨Z2783,(R (R Z7232 u18 18) u82 82),Z2783,Z2783⟩⟩,⟨⟨Z258,Z3832,Z258,Z258⟩,⟨Z1259,(R (R Z4870 u72 72) u102 102),Z1259,Z1259⟩,⟨Z2135,(R Z5564 u90 90),Z2135,Z2135⟩,⟨(R Z2986 u62 62),(R (R Z7503 u24 24) u88 88),(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4160,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1430 76),(R Z5139 u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2330,Z5840,Z2330,Z2330⟩,⟨(R u126 Z3212 126),Z7645,(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨Z718,(R Z4396 u90 90),Z718,Z718⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5265,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2598 49),(R (R (R (R Z7039 u18 18) u24 24) u82 82) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1051,(R (R Z4775 u72 72) u102 102),Z1051,Z1051⟩,⟨(R Z2001 u47 47),Z5447,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u127 Z2841 127),(R (R Z7255 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3886,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1301,Z5061,Z1301,Z1301⟩,⟨(R u44 Z2152 44),Z5635,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u63 Z3037 63),(R (R Z7521 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),Z4211,(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1479,Z5173,Z1479,Z1479⟩,⟨(R Z2373 u62 62),(R (R Z6911 u18 18) u82 82),(R Z2373 u62 62),(R Z2373 u62 62)⟩,⟨(R u126 Z3228 126),Z7714,(R u126 Z3228 126),(R u126 Z3228 126)⟩⟩,⟨⟨(R u79 Z748 79),Z4472,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1786 u36 36),Z5304,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2665,(R (R Z7091 u24 24) u88 88),Z2665,Z2665⟩,Z3464⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3739,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1085,(R (R Z4799 u72 72) u90 90),Z1085,Z1085⟩,⟨Z2030,Z5488,Z2030,Z2030⟩,⟨Z2891,(R (R Z7282 u18 18) u82 82),Z2891,Z2891⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4014 u72 72) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1367 u31 31),Z5081,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R Z2184 u108 108),(R Z5719 u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3093,(R (R Z7545 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z660 79),Z4272,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1506,(R Z5208 u90 90),Z1506,Z1506⟩,⟨(R u113 Z2525 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),Z7758,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4527,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 (R Z1867 u68 68) 100),(R Z5335 u90 90),(R u100 (R Z1867 u68 68) 100),(R u100 (R Z1867 u68 68) 100)⟩,⟨(R u100 Z2689 100),(R (R (R (R Z7188 u18 18) u24 24) u82 82) u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3793,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1142,(R (R Z4824 u72 72) u90 90),Z1142,Z1142⟩,⟨Z2099,(R Z5529 u90 90),Z2099,Z2099⟩,⟨(R u49 Z2930 49),(R (R Z7408 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z476,Z4126,Z476,Z476⟩,⟨Z1395,(R Z5104 u90 90),Z1395,Z1395⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z5789 u102 102),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u63 Z3137 63),Z7605,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z702,Z4343,Z702,Z702⟩,⟨(R u126 Z1546 126),(R Z5232 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2541,Z6997,Z2541,Z2541⟩,Z3324⟩,⟨⟨Z950,(R Z4600 u102 102),Z950,Z950⟩,⟨(R Z1919 u102 102),Z5368,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2733 113),(R (R (R (R Z7212 u18 18) u24 24) u82 82) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R Z4754 u72 72) u90 90),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z1942,Z5410,Z1942,Z1942⟩,⟨(R u126 Z2794 126),(R (R Z7238 u18 18) u82 82),(R u126 Z2794 126),(R u126 Z2794 126)⟩⟩,⟨⟨Z267,Z3854,Z267,Z267⟩,⟨Z1280,(R Z4876 u72 72),Z1280,Z1280⟩,⟨(R u44 Z2139 44),(R Z5570 u90 90),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u126 Z2992 126),(R (R Z7508 u24 24) u88 88),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u79 Z550 79),Z4168,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u76 Z1440 76),Z5143,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R Z2344 u111 111),Z5860,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u126 Z3216 126),Z7665,(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨Z722,(R Z4416 u90 90),Z722,Z722⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5279 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2622 113),(R (R Z7044 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3697,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1058,(R Z4779 u72 72),Z1058,Z1058⟩,⟨Z2007,(R Z5455 u102 102),Z2007,Z2007⟩,⟨(R u127 Z2850 127),(R (R Z7262 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z3982 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1311,Z5066,Z1311,Z1311⟩,⟨Z2156,Z5656,Z2156,Z2156⟩,⟨(R u127 Z3051 127),(R (R Z7525 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4226,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1490,Z5193,Z1490,Z1490⟩,⟨(R u126 Z2393 126),(R (R Z6916 u18 18) u82 82),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u63 Z3237 63),Z7733,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4488,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1796 100),Z5315,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2673 u36 36),Z7100,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z4806 u72 72),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u48 Z2038 48),Z5496,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2902,(R (R Z7290 u18 18) u82 82),Z2902,Z2902⟩⟩,⟨⟨(R u65 Z437 65),(R Z4022 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1375,Z5086,Z1375,Z1375⟩,⟨Z2189,Z5725,Z2189,Z2189⟩,⟨Z3108,(R (R Z7551 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨Z680,Z4292,Z680,Z680⟩,⟨Z1514,Z5215,Z1514,Z1514⟩,⟨(R u113 Z2529 113),Z6972,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3273 63),Z7774,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z917,Z4536,Z917,Z917⟩,⟨Z1871,(R Z5343 u102 102),Z1871,Z1871⟩,⟨(R u100 Z2693 100),(R (R Z7195 u18 18) u82 82),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3799,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1168,(R Z4836 u72 72),Z1168,Z1168⟩,⟨Z2108,(R Z5535 u90 90),Z2108,Z2108⟩,⟨(R u113 Z2946 113),Z7478,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z484,(R Z4134 u90 90),Z484,Z484⟩,⟨Z1401,(R Z5109 u90 90),Z1401,Z1401⟩,⟨(R u48 (R u44 Z2254 44) 48),(R Z5796 u102 102),(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,⟨(R u127 (R u126 Z3152 126) 127),Z7612,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨Z706,Z4350,Z706,Z706⟩,⟨(R (R Z1628 u24 24) u31 31),Z5240,(R (R Z1628 u24 24) u31 31),(R (R Z1628 u24 24) u31 31)⟩,⟨(R u49 Z2546 49),Z7007,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3328⟩,⟨⟨Z960,Z4624,Z960,Z960⟩,⟨Z1926,(R Z5383 u102 102),Z1926,Z1926⟩,⟨(R u113 Z2744 113),(R (R Z7216 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3668,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z4761 u72 72),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z1947,(R Z5424 u90 90),Z1947,Z1947⟩,⟨(R u63 Z2808 63),(R (R Z7245 u18 18) u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z290,Z3866,Z290,Z290⟩,⟨(R Z1286 u90 90),(R Z4884 u72 72),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2143,(R Z5584 u90 90),Z2143,Z2143⟩,⟨(R u126 Z3003 126),(R (R Z7512 u24 24) u88 88),(R u126 Z3003 126),(R u126 Z3003 126)⟩⟩,⟨⟨(R u79 Z557 79),Z4184,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1455,(R Z5158 u102 102),Z1455,Z1455⟩,⟨(R u48 Z2349 48),(R (R (R (R Z6903 u18 18) u24 24) u82 82) u88 88),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u126 Z3220 126),Z7683,(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨(R u15 Z731 15),Z4442,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1734 u36 36),Z5289,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2633 113),(R (R Z7052 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3704,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1069,(R (R Z4785 u72 72) u90 90),Z1069,Z1069⟩,⟨Z2015,Z5462,Z2015,Z2015⟩,⟨Z2871,(R (R Z7268 u18 18) u82 82),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z3994 u72 72) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1349,Z5071,Z1349,Z1349⟩,⟨Z2170,(R Z5672 u102 102),Z2170,Z2170⟩,⟨(R u127 Z3062 127),(R (R Z7530 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4246,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1496 u95 95),Z5197,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u48 (R Z2478 u47 47) 48),(R (R Z6947 u24 24) u88 88),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨(R u127 Z3248 127),Z7744,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4506,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u100 Z1800 100),Z5322,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2681 100),Z7131,(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3514⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3761,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1122,(R (R Z4814 u72 72) u90 90),Z1122,Z1122⟩,⟨(R u48 Z2045 48),(R Z5510 u90 90),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2909 u88 88),(R (R Z7308 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4030 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1382,(R Z5093 u102 102),Z1382,Z1382⟩,⟨(R u44 Z2198 44),Z5733,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z3118 u108 108),(R (R Z7561 u24 24) u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z690,Z4318,Z690,Z690⟩,⟨Z1529,(R Z5222 u90 90),Z1529,Z1529⟩,⟨(R u113 Z2533 113),Z6980,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7813,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z926,Z4547,Z926,Z926⟩,⟨Z1892,Z5352,Z1892,Z1892⟩,⟨(R u49 Z2705 49),(R (R (R (R Z7203 u18 18) u24 24) u82 82) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3816,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z4850 u72 72) u102 102),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2115,(R (R Z5551 u90 90) u102 102),Z2115,Z2115⟩,⟨(R u113 Z2955 113),(R (R Z7492 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z496 76),Z4144,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1409,Z5116,Z1409,Z1409⟩,⟨Z2303,(R Z5804 u102 102),Z2303,Z2303⟩,⟨(R u127 Z3163 127),Z7617,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z710,Z4364,Z710,Z710⟩,⟨Z1644,Z5247,Z1644,Z1644⟩,⟨(R u113 Z2569 113),Z7014,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3352⟩,⟨⟨Z964,Z4652,Z964,Z964⟩,⟨Z1930,(R Z5388 u102 102),Z1930,Z1930⟩,⟨Z2769,(R (R Z7220 u18 18) u82 82),Z2769,Z2769⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3641,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z970,Z4684,Z970,Z970⟩,⟨Z1935,Z5397,Z1935,Z1935⟩,⟨(R Z2778 u62 62),(R (R Z7227 u18 18) u82 82),(R Z2778 u62 62),(R Z2778 u62 62)⟩⟩,⟨⟨Z244,Z3829,Z244,Z244⟩,⟨Z1236,(R Z4857 u72 72),Z1236,Z1236⟩,⟨Z2131,(R (R Z5557 u90 90) u102 102),Z2131,Z2131⟩,⟨Z2969,(R (R Z7499 u24 24) u88 88),Z2969,Z2969⟩⟩,⟨⟨Z512,(R Z4155 u102 102),Z512,Z512⟩,⟨Z1427,Z5131,Z1427,Z1427⟩,⟨(R Z2319 u47 47),Z5820,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u126 Z3209 126),Z7640,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z715,(R (R Z4388 u90 90) u102 102),Z715,Z715⟩,⟨(R (R Z1657 u88 88) u95 95),Z5261,(R (R Z1657 u88 88) u95 95),(R (R Z1657 u88 88) u95 95)⟩,⟨(R Z2593 u82 82),Z7026,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3677,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1045,(R (R Z4770 u72 72) u90 90),Z1045,Z1045⟩,⟨Z1989,Z5436,Z1989,Z1989⟩,⟨(R u127 Z2834 127),(R (R Z7251 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z298 u102 102),Z3881,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1295,Z5057,Z1295,Z1295⟩,⟨(R u44 Z2149 44),(R Z5618 u102 102),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3024 63),(R (R Z7518 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4206,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R Z1470 u31 31),Z5165,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u48 Z2359 48),(R (R Z6908 u18 18) u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u126 Z3225 126),Z7696,(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩,⟨⟨(R u79 Z743 79),Z4462,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1753 100),Z5298,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2647,(R (R Z7087 u24 24) u88 88),Z2647,Z2647⟩,Z3458⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨Z1075,(R Z4794 u72 72),Z1075,Z1075⟩,⟨(R Z2027 u111 111),(R Z5478 u102 102),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z2885 u24 24),(R (R Z7277 u18 18) u82 82),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u4 Z366 4),(R Z4004 u72 72),(R u4 Z366 4),(R u4 Z366 4)⟩,⟨(R Z1363 u31 31),Z5077,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2181,Z5690,Z2181,Z2181⟩,⟨(R u44 Z3085 44),(R (R Z7542 u24 24) u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z657 79),Z4262,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1502,Z5203,Z1502,Z1502⟩,⟨(R u49 Z2518 49),(R (R Z6952 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3257 127),Z7753,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z811,Z4522,Z811,Z811⟩,⟨(R u100 Z1856 100),(R Z5332 u90 90),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2686,(R (R Z7177 u18 18) u82 82),Z2686,Z2686⟩,Z3524⟩⟩,⟨⟨⟨(R (R (R u4 Z166 4) u12 12) u36 36),Z3769,(R (R (R u4 Z166 4) u12 12) u36 36),(R (R (R u4 Z166 4) u12 12) u36 36)⟩,⟨(R Z1127 u82 82),(R (R Z4820 u72 72) u90 90),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R Z5523 u90 90) u102 102),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨(R u49 Z2920 49),(R (R Z7403 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z459,(R Z4044 u72 72),Z459,Z459⟩,⟨(R Z1392 u95 95),Z5100,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R Z2236 u108 108) u111 111),Z5744,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R Z3123 u108 108),Z7567,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z695,(R Z4336 u102 102),Z695,Z695⟩,⟨Z1540,(R Z5228 u90 90),Z1540,Z1540⟩,⟨(R u113 Z2538 113),Z6993,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3318,Z7842,Z3318,Z3318⟩⟩,⟨⟨Z941,(R Z4594 u102 102),Z941,Z941⟩,⟨Z1912,Z5361,Z1912,Z1912⟩,⟨(R u113 Z2727 113),(R (R (R (R Z7208 u18 18) u24 24) u82 82) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z990 4),(R Z4751 u72 72),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1939,Z5405,Z1939,Z1939⟩,⟨(R u126 Z2788 126),(R (R Z7235 u18 18) u82 82),(R u126 Z2788 126),(R u126 Z2788 126)⟩⟩,⟨⟨Z261,Z3842,Z261,Z261⟩,⟨Z1260,(R (R Z4871 u72 72) u102 102),Z1260,Z1260⟩,⟨Z2136,(R Z5566 u90 90),Z2136,Z2136⟩,⟨Z2989,(R (R Z7504 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4161,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1437 76),Z5140,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2339,Z5844,Z2339,Z2339⟩,⟨(R u126 Z3213 126),Z7648,(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨Z719,(R Z4400 u90 90),Z719,Z719⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5266,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2609 49),(R (R Z7040 u18 18) u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3686,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1052,(R Z4776 u72 72),Z1052,Z1052⟩,⟨(R Z2002 u47 47),Z5449,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u127 Z2846 127),(R (R Z7256 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z3895 u72 72),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1304,Z5062,Z1304,Z1304⟩,⟨Z2153,Z5636,Z2153,Z2153⟩,⟨(R u127 Z3045 127),(R (R Z7522 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z618,(R Z4217 u102 102),Z618,Z618⟩,⟨Z1480,Z5175,Z1480,Z1480⟩,⟨(R u126 Z2380 126),(R (R Z6913 u18 18) u82 82),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 Z3229 126),Z7719,(R u126 Z3229 126),(R u126 Z3229 126)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4478 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1787 u36 36),Z5305,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2670 u36 36),(R (R Z7092 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3465⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3741,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1086,(R Z4801 u72 72),Z1086,Z1086⟩,⟨(R u48 Z2032 48),Z5489,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2896,(R (R Z7287 u18 18) u82 82),Z2896,Z2896⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4016 u72 72) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,Z5082,Z1369,Z1369⟩,⟨(R Z2185 u108 108),(R Z5720 u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3099,(R (R Z7546 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨Z669,(R Z4278 u102 102),Z669,Z669⟩,⟨Z1508,Z5211,Z1508,Z1508⟩,⟨(R u113 Z2526 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7764,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4528,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u108 108),(R Z5337 u90 90),(R (R u100 (R Z1868 u68 68) 100) u108 108),(R (R u100 (R Z1868 u68 68) 100) u108 108)⟩,⟨(R u100 Z2690 100),(R (R Z7191 u18 18) u82 82),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3794,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z4827 u72 72),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2104,(R Z5530 u90 90),Z2104,Z2104⟩,⟨(R u49 Z2932 49),(R (R Z7409 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z478,Z4128,Z478,Z478⟩,⟨Z1396,(R (R Z5106 u90 90) u102 102),Z1396,Z1396⟩,⟨(R Z2241 u111 111),(R Z5790 u102 102),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3140 63),Z7606,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z703,Z4344,Z703,Z703⟩,⟨(R Z1547 u90 90),(R Z5233 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2542 49),Z6999,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3325⟩,⟨⟨Z951,(R Z4610 u102 102),Z951,Z951⟩,⟨(R Z1920 u102 102),Z5370,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2738 113),(R (R (R (R Z7213 u18 18) u24 24) u82 82) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4756 u72 72),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1943,Z5415,Z1943,Z1943⟩,⟨(R u126 Z2797 126),(R (R Z7240 u18 18) u82 82),(R u126 Z2797 126),(R u126 Z2797 126)⟩⟩,⟨⟨Z270,Z3860,Z270,Z270⟩,⟨(R Z1282 u90 90),(R Z4880 u72 72),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2140 44),(R Z5574 u90 90),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2994,(R (R Z7509 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z551 79),Z4172,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1442 u90 90),Z5145,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R Z2345 u111 111),(R (R Z6884 u18 18) u82 82),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u126 Z3217 126),Z7671,(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨Z723,Z4422,Z723,Z723⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5280 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2623 113),(R (R Z7046 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3699,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1059,(R Z4781 u72 72),Z1059,Z1059⟩,⟨Z2009,Z5457,Z2009,Z2009⟩,⟨(R u127 Z2852 127),(R (R Z7263 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z3986 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1314 u18 18),Z5067,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2167,Z5658,Z2167,Z2167⟩,⟨(R u127 Z3056 127),(R (R Z7527 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4230,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1492,(R Z5194 u90 90),Z1492,Z1492⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z6918 u24 24) u88 88),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3238 63),Z7739,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4492,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1797 100),Z5316,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2678,Z7118,Z2678,Z2678⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1110,(R Z4810 u72 72),Z1110,Z1110⟩,⟨(R u48 Z2039 48),Z5500,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2906,(R (R Z7291 u18 18) u82 82),Z2906,Z2906⟩⟩,⟨⟨(R u65 Z440 65),(R Z4024 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1376,(R Z5088 u90 90),Z1376,Z1376⟩,⟨(R u44 Z2191 44),Z5729,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3110,(R (R Z7553 u24 24) u88 88),Z3110,Z3110⟩⟩,⟨⟨Z684,Z4294,Z684,Z684⟩,⟨Z1517,Z5217,Z1517,Z1517⟩,⟨(R u113 Z2530 113),Z6974,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7799,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z922,Z4542,Z922,Z922⟩,⟨Z1873,Z5345,Z1873,Z1873⟩,⟨Z2695,(R (R Z7198 u18 18) u82 82),Z2695,Z2695⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3810,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1171,(R Z4838 u72 72),Z1171,Z1171⟩,⟨Z2110,(R Z5536 u90 90),Z2110,Z2110⟩,⟨(R u113 Z2947 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4136 u90 90),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1403,(R Z5110 u90 90),Z1403,Z1403⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),(R Z5797 u102 102),(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,⟨(R u127 (R u126 Z3153 126) 127),Z7614,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨Z707,Z4358,Z707,Z707⟩,⟨(R Z1629 u31 31),Z5241,(R Z1629 u31 31),(R Z1629 u31 31)⟩,⟨(R u49 Z2547 49),Z7009,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3335⟩,⟨⟨Z961,Z4628,Z961,Z961⟩,⟨Z1927,(R Z5384 u102 102),Z1927,Z1927⟩,⟨(R u113 Z2745 113),(R (R Z7217 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),(R Z4765 u72 72),(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨Z1948,(R Z5425 u90 90),Z1948,Z1948⟩,⟨(R u63 Z2811 63),(R (R Z7246 u18 18) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z294 u72 72),Z3868,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1287,(R Z4886 u72 72),Z1287,Z1287⟩,⟨Z2145,(R Z5599 u102 102),Z2145,Z2145⟩,⟨Z3005,(R (R Z7513 u24 24) u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u76 Z594 76),Z4189,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1456,(R Z5159 u102 102),Z1456,Z1456⟩,⟨(R u48 Z2350 48),(R (R Z6904 u18 18) u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u126 Z3221 126),Z7688,(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨(R u15 Z732 15),Z4444,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1735 u36 36),Z5290,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2634 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3706,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1070,(R Z4788 u72 72),Z1070,Z1070⟩,⟨Z2016,(R Z5473 u102 102),Z2016,Z2016⟩,⟨(R Z2881 u24 24),(R (R Z7270 u18 18) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z3996 u72 72) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1350,Z5073,Z1350,Z1350⟩,⟨Z2171,(R Z5673 u102 102),Z2171,Z2171⟩,⟨(R u127 Z3063 127),(R (R Z7532 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4248,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1497 u95 95),(R Z5199 u102 102),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2509 49),(R (R Z6948 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3249 127),Z7746,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4517 u102 102),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1817,(R Z5327 u90 90),Z1817,Z1817⟩,⟨Z2682,Z7159,Z2682,Z2682⟩,Z3517⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3762,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z4815 u72 72) u90 90),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2046,(R Z5514 u90 90),Z2046,Z2046⟩,⟨(R Z2910 u88 88),(R (R Z7309 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4032 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1387,Z5094,Z1387,Z1387⟩,⟨(R Z2215 u47 47),Z5735,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3119,(R (R Z7562 u24 24) u88 88),Z3119,Z3119⟩⟩,⟨⟨Z691,Z4322,Z691,Z691⟩,⟨(R u126 Z1530 126),(R Z5223 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u113 Z2534 113),Z6983,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3295 127),Z7817,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z934,Z4548,Z934,Z934⟩,⟨Z1894,(R Z5354 u102 102),Z1894,Z1894⟩,⟨(R u49 Z2706 49),(R (R (R (R Z7204 u18 18) u24 24) u82 82) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3817,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z4851 u72 72),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2116,(R (R Z5552 u90 90) u102 102),Z2116,Z2116⟩,⟨(R u113 Z2956 113),(R (R Z7493 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z498 76),Z4146,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1412,(R Z5118 u102 102),Z1412,Z1412⟩,⟨Z2304,(R Z5805 u102 102),Z2304,Z2304⟩,⟨(R u127 Z3164 127),Z7619,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z711,(R Z4370 u90 90),Z711,Z711⟩,⟨Z1645,Z5255,Z1645,Z1645⟩,⟨(R u113 Z2570 113),Z7015,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3353⟩,⟨⟨Z965,Z4656,Z965,Z965⟩,⟨Z1931,Z5390,Z1931,Z1931⟩,⟨(R Z2774 u62 62),(R (R Z7221 u18 18) u82 82),(R Z2774 u62 62),(R Z2774 u62 62)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3642,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z978 4),Z4688,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1936,Z5398,Z1936,Z1936⟩,⟨(R Z2779 u62 62),(R (R Z7229 u18 18) u82 82),(R Z2779 u62 62),(R Z2779 u62 62)⟩⟩,⟨⟨Z247,Z3830,Z247,Z247⟩,⟨Z1238,(R (R Z4868 u72 72) u102 102),Z1238,Z1238⟩,⟨Z2133,(R Z5559 u90 90),Z2133,Z2133⟩,⟨Z2980,(R (R Z7501 u24 24) u88 88),Z2980,Z2980⟩⟩,⟨⟨(R u15 Z524 15),(R Z4156 u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u76 Z1428 76),Z5135,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2326,Z5821,Z2326,Z2326⟩,⟨(R u126 Z3210 126),Z7642,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z716,(R Z4393 u90 90),Z716,Z716⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5262,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2594,Z7032,Z2594,Z2594⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3680,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1046,(R Z4772 u72 72),Z1046,Z1046⟩,⟨(R Z1998 u47 47),Z5443,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u127 Z2837 127),(R (R Z7253 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3882,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1298,Z5058,Z1298,Z1298⟩,⟨(R u44 Z2150 44),(R Z5623 u102 102),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3025 63),(R (R Z7519 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z4209,(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨(R Z1471 u31 31),Z5169,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u48 Z2361 48),(R (R Z6909 u18 18) u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u126 Z3226 126),Z7697,(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨(R u79 Z744 79),Z4464,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1763 u102 102),Z5300,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2654,(R (R Z7088 u24 24) u88 88),Z2654,Z2654⟩,Z3460⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3735,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1076,(R Z4796 u72 72),Z1076,Z1076⟩,⟨(R Z2028 u111 111),(R Z5479 u102 102),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2886,(R (R Z7279 u18 18) u82 82),Z2886,Z2886⟩⟩,⟨⟨(R Z377 u24 24),(R Z4006 u72 72),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1364 u31 31),(R Z5079 u102 102),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2182,(R Z5717 u102 102),Z2182,Z2182⟩,⟨(R u44 Z3087 44),(R (R Z7543 u24 24) u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z658 79),Z4266,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1503,Z5205,Z1503,Z1503⟩,⟨(R u49 Z2522 49),(R (R Z6953 u24 24) u88 88),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 (R (R Z3263 u95 95) u111 111) 127),Z7755,(R u127 (R (R Z3263 u95 95) u111 111) 127),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4524,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u100 Z1865 100) u108 108),(R Z5333 u90 90),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R u100 Z2687 100),(R (R Z7185 u18 18) u82 82),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3528⟩⟩,⟨⟨⟨(R (R (R u4 Z167 4) u12 12) u36 36),Z3773,(R (R (R u4 Z167 4) u12 12) u36 36),(R (R (R u4 Z167 4) u12 12) u36 36)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R Z4821 u72 72) u90 90),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2083,(R Z5525 u90 90),Z2083,Z2083⟩,⟨(R u49 Z2921 49),(R (R Z7404 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z465,Z4122,Z465,Z465⟩,⟨(R Z1393 u95 95),(R Z5102 u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2237 u108 108) u111 111),Z5745,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3124,Z7574,Z3124,Z3124⟩⟩,⟨⟨Z696,Z4341,Z696,Z696⟩,⟨(R u126 Z1541 126),(R Z5229 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u113 Z2539 113),Z6994,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3319⟩,⟨⟨Z948,(R Z4595 u102 102),Z948,Z948⟩,⟨Z1913,(R Z5364 u102 102),Z1913,Z1913⟩,⟨(R u113 Z2731 113),(R (R (R (R Z7209 u18 18) u24 24) u82 82) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z4752 u72 72),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z1940,Z5406,Z1940,Z1940⟩,⟨(R u126 Z2790 126),(R (R Z7236 u18 18) u82 82),(R u126 Z2790 126),(R u126 Z2790 126)⟩⟩,⟨⟨Z262,Z3847,Z262,Z262⟩,⟨Z1273,(R (R Z4873 u72 72) u102 102),Z1273,Z1273⟩,⟨(R u44 Z2137 44),(R Z5567 u90 90),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z2990 u62 62),(R (R Z7505 u24 24) u88 88),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4163,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1438,Z5141,Z1438,Z1438⟩,⟨(R Z2342 u111 111),Z5850,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u126 Z3214 126),Z7650,(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨Z720,(R Z4410 u90 90),Z720,Z720⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5277 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),(R (R Z7042 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3397⟩⟩,⟨⟨⟨Z35,Z3688,Z35,Z35⟩,⟨Z1053,(R Z4777 u72 72),Z1053,Z1053⟩,⟨Z2004,Z5451,Z2004,Z2004⟩,⟨(R u127 Z2847 127),(R (R Z7257 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3978 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1307,(R Z5064 u102 102),Z1307,Z1307⟩,⟨Z2154,Z5650,Z2154,Z2154⟩,⟨(R u127 Z3049 127),(R (R Z7523 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4218 u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1481,Z5176,Z1481,Z1481⟩,⟨Z2381,(R (R Z6914 u18 18) u82 82),Z2381,Z2381⟩,⟨(R u63 Z3232 63),Z7728,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4482,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R Z1788 u36 36),Z5310,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2671 u36 36),(R (R Z7093 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3742,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1096,(R Z4802 u72 72),Z1096,Z1096⟩,⟨Z2033,Z5491,Z2033,Z2033⟩,⟨Z2897,(R (R Z7288 u18 18) u82 82),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z426 1),(R Z4018 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1370,Z5083,Z1370,Z1370⟩,⟨(R Z2186 u108 108),(R Z5722 u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3101,(R (R Z7548 u24 24) u88 88),Z3101,Z3101⟩⟩,⟨⟨Z671,(R Z4280 u102 102),Z671,Z671⟩,⟨Z1511,(R Z5213 u102 102),Z1511,Z1511⟩,⟨(R u113 Z2527 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3271 63),Z7765,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4532,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u100 (R Z1869 u68 68) 100) u108 108),(R Z5338 u90 90),(R (R u100 (R Z1869 u68 68) 100) u108 108),(R (R u100 (R Z1869 u68 68) 100) u108 108)⟩,⟨Z2691,(R (R Z7193 u18 18) u82 82),Z2691,Z2691⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3795,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R Z4829 u72 72) u102 102),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2105,(R (R Z5533 u90 90) u102 102),Z2105,Z2105⟩,⟨(R u113 Z2940 113),(R (R Z7410 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z481 u12 12),Z4130,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1398,(R Z5107 u90 90),Z1398,Z1398⟩,⟨(R u48 (R u44 Z2243 44) 48),(R Z5793 u102 102),(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨(R Z3149 u62 62),Z7608,(R Z3149 u62 62),(R Z3149 u62 62)⟩⟩,⟨⟨Z704,Z4345,Z704,Z704⟩,⟨Z1606,Z5236,Z1606,Z1606⟩,⟨(R u49 Z2543 49),Z7000,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3326⟩,⟨⟨Z952,(R Z4612 u102 102),Z952,Z952⟩,⟨(R Z1922 u102 102),Z5371,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2739 113),(R (R (R (R Z7214 u18 18) u24 24) u82 82) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z4757 u72 72),(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z1944,(R Z5420 u90 90),Z1944,Z1944⟩,⟨(R Z2802 u102 102),(R (R Z7241 u18 18) u82 82),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z272,Z3861,Z272,Z272⟩,⟨(R Z1283 u90 90),(R Z4881 u72 72),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2141,(R Z5575 u90 90),Z2141,Z2141⟩,⟨(R u126 Z2997 126),(R (R Z7510 u24 24) u88 88),(R u126 Z2997 126),(R u126 Z2997 126)⟩⟩,⟨⟨(R u79 Z555 79),Z4178,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1447,Z5146,Z1447,Z1447⟩,⟨(R Z2347 u111 111),(R (R Z6887 u24 24) u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u126 Z3218 126),Z7674,(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨(R u15 Z726 15),Z4426,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1712,(R Z5282 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2624 113),(R (R Z7047 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3701,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1063,(R Z4782 u72 72),Z1063,Z1063⟩,⟨Z2010,Z5458,Z2010,Z2010⟩,⟨Z2855,(R (R Z7264 u18 18) u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z341 79),(R Z3988 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1341,Z5068,Z1341,Z1341⟩,⟨Z2168,Z5660,Z2168,Z2168⟩,⟨(R u127 Z3057 127),(R (R Z7528 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4232,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1493,Z5195,Z1493,Z1493⟩,⟨(R u48 (R u44 Z2465 44) 48),(R (R Z6932 u24 24) u88 88),(R u48 (R u44 Z2465 44) 48),(R u48 (R u44 Z2465 44) 48)⟩,⟨(R u63 Z3241 63),Z7741,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4494,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u100 Z1798 100),(R Z5318 u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2679 100),Z7124,(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1111,(R Z4811 u72 72),Z1111,Z1111⟩,⟨Z2040,Z5506,Z2040,Z2040⟩,⟨(R Z2907 u88 88),(R (R Z7292 u18 18) u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4026 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1377,Z5090,Z1377,Z1377⟩,⟨(R u44 Z2193 44),Z5730,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3112,(R (R Z7554 u24 24) u88 88),Z3112,Z3112⟩⟩,⟨⟨Z688,Z4302,Z688,Z688⟩,⟨(R Z1525 u62 62),Z5219,(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨(R u113 Z2531 113),Z6975,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7801,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z924,Z4544,Z924,Z924⟩,⟨Z1885,Z5349,Z1885,Z1885⟩,⟨Z2700,(R (R Z7201 u18 18) u82 82),Z2700,Z2700⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3811,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1174,(R (R Z4840 u72 72) u102 102),Z1174,Z1174⟩,⟨Z2112,(R Z5539 u90 90),Z2112,Z2112⟩,⟨(R u113 Z2952 113),(R (R Z7490 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z489 76),Z4140,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1405,(R Z5112 u90 90),Z1405,Z1405⟩,⟨Z2295,(R Z5799 u102 102),Z2295,Z2295⟩,⟨(R u127 (R u126 Z3154 126) 127),Z7615,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨Z708,Z4361,Z708,Z708⟩,⟨(R (R Z1630 u24 24) u31 31),Z5244,(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨(R u49 Z2549 49),Z7010,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3341⟩,⟨⟨Z962,Z4638,Z962,Z962⟩,⟨Z1928,(R Z5385 u102 102),Z1928,Z1928⟩,⟨Z2750,(R (R Z7218 u18 18) u82 82),Z2750,Z2750⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3671,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R Z4766 u72 72),Z1023,Z1023⟩,⟨Z1950,(R Z5428 u90 90),Z1950,Z1950⟩,⟨(R u63 Z2814 63),(R (R Z7247 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3871,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1289,(R Z4887 u72 72),Z1289,Z1289⟩,⟨Z2146,Z5601,Z2146,Z2146⟩,⟨(R u126 Z3008 126),(R (R Z7514 u24 24) u88 88),(R u126 Z3008 126),(R u126 Z3008 126)⟩⟩,⟨⟨(R u76 Z603 76),Z4190,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1464,(R Z5160 u102 102),Z1464,Z1464⟩,⟨(R u48 Z2352 48),(R (R Z6905 u18 18) u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u126 Z3222 126),Z7689,(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨(R u15 Z735 15),Z4446,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1736 u36 36),Z5292,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2635 113),(R (R Z7084 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1071,(R (R Z4790 u72 72) u102 102),Z1071,Z1071⟩,⟨Z2022,(R Z5474 u102 102),Z2022,Z2022⟩,⟨(R Z2882 u24 24),(R (R Z7274 u18 18) u82 82),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z349 u72 72),(R Z3998 u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1351,(R Z5074 u90 90),Z1351,Z1351⟩,⟨Z2172,(R Z5674 u102 102),Z2172,Z2172⟩,⟨Z3068,(R (R Z7536 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z647 79),(R Z4257 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1499 u95 95),Z5200,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2510 49),(R (R Z6949 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3250 127),Z7747,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4518 u102 102),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u100 Z1845 100),(R Z5328 u90 90),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u100 Z2683 100),(R (R (R (R Z7174 u18 18) u24 24) u82 82) u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3519⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3763,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R (R Z4817 u72 72) u90 90) u102 102),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u48 Z2050 48),(R Z5518 u90 90),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2911 u88 88),(R (R Z7311 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4038 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1388 u95 95),Z5095,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2229,Z5736,Z2229,Z2229⟩,⟨(R Z3120 u108 108),(R (R Z7563 u24 24) u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z692,Z4326,Z692,Z692⟩,⟨Z1534,(R Z5224 u90 90),Z1534,Z1534⟩,⟨(R u113 Z2535 113),Z6984,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3297 127),Z7819,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z935,(R Z4590 u102 102),Z935,Z935⟩,⟨Z1896,Z5356,Z1896,Z1896⟩,⟨(R u49 Z2707 49),(R (R (R (R Z7205 u18 18) u24 24) u82 82) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3823,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z4852 u72 72),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2121,(R (R Z5553 u90 90) u102 102),Z2121,Z2121⟩,⟨(R u113 Z2958 113),(R (R Z7494 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z500 76),Z4148,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1418 u12 12),Z5120,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R Z2316 u47 47),(R Z5809 u102 102),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3165 127),Z7627,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z712,(R Z4374 u90 90),Z712,Z712⟩,⟨(R (R Z1653 u88 88) u95 95),Z5256,(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨(R u113 Z2572 113),Z7018,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3357⟩,⟨⟨Z966,Z4664,Z966,Z966⟩,⟨Z1932,Z5391,Z1932,Z1932⟩,⟨(R Z2775 u62 62),(R (R Z7223 u18 18) u82 82),(R Z2775 u62 62),(R Z2775 u62 62)⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38692 ok38692)
