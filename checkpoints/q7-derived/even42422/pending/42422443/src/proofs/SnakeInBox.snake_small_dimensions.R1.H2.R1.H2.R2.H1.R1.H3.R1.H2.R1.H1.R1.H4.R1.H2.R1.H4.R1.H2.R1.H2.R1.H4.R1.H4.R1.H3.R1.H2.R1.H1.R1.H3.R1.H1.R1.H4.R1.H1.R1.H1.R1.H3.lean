import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s15331 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135026961187029044) (lf 57349) (lf 57349)) (node (lf 11142112669538808283150) (lf 97866467393556) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 1810525) (lf 94561490010128)) (node (node (lf 1155085) (lf 1135043453861691468) (lf 1155085) (lf 1155085)) (node (lf 66524816023593) (lf 97867943788586) (lf 66524816023593) (lf 66524816023593)) (lf 16040714415) (lf 85768349843484)) (node (node (lf 1319049) (lf 105014769909802) (lf 1319049) (lf 1319049)) (node (lf 614467) (lf 101162854940728) (lf 614467) (lf 614467)) (lf 8658034785) (lf 92365419708456)) (node (node (lf 1319069) (lf 765686708007419912) (lf 1319069) (lf 1319069)) (lf 62127843434573) (lf 3391821) (lf 9298140892434703007788))) (node (node (node (lf 2483101701) (lf 1135009369000771642) (lf 2483101701) (lf 2483101701)) (node (lf 102266796662930) (lf 945837291111743508) (lf 102266796662930) (lf 102266796662930)) (lf 68725718556749) (lf 136347495333904)) (node (node (lf 11745222795) (lf 105012488208392) (lf 11745222795) (lf 11745222795)) (node (lf 138001260109995) (lf 11946328114) (lf 138001260109995) (lf 138001260109995)) (lf 13724918087124272185396) (lf 963856087936237596)) (node (node (lf 14698111115) (lf 1564788) (lf 14698111115) (lf 14698111115)) (node (lf 57729259987013) (lf 945870276460675140) (lf 57729259987013) (lf 57729259987013)) (lf 3211529) (lf 9150512894450206359592)) (node (node (lf 819750800968704134) (lf 7674692286165279014920) (lf 819750800968704134) (lf 819750800968704134)) (lf 62127843385361) (lf 3440993) (lf 981880382318805038))) (node (node (node (lf 4764852231) (lf 136347495596096) (lf 4764852231) (lf 4764852231)) (node (lf 64325524332597) (lf 557092) (lf 64325524332597) (lf 64325524332597)) (lf 1827031) (lf 6443139088)) (node (node (lf 14161191059) (lf 122605479165972) (lf 14161191059) (lf 14161191059)) (node (lf 68723570860077) (lf 12617416764) (lf 68723570860077) (lf 68723570860077)) (lf 8255332411) (lf 774711499716657192)) (node (node (lf 121506572181645) (lf 12818645060) (lf 121506572181645) (lf 121506572181645)) (lf 119860593516682) (lf 3195173) (lf 927836086473228332)) (node (node (lf 101716168335497) (lf 93467883945996) (lf 101716168335497) (lf 101716168335497)) (lf 119861130453138) (lf 3539313) (lf 4832362548))) (node (node (node (lf 9740205152082650513412) (lf 1135043453861691464) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 135802102669479) (lf 936852081955274788) (lf 135802102669479) (lf 135802102669479)) (lf 66528037642281) (lf 774704902915325980)) (node (node (lf 85771907383428) (lf 122608834625572) (lf 85771907383428) (lf 85771907383428)) (node (lf 138551150198956) (lf 13959594064) (lf 138551150198956) (lf 138551150198956)) (lf 2105591) (lf 92364614303784)) (node (node (lf 1826977) (lf 6789032397843495747592) (lf 1826977) (lf 1826977)) (lf 44535523139655) (lf 3440955) (lf 94563637657644)) (node (node (lf 837765199746654346) (lf 7674692288364302270476) (lf 837765199746654346) (lf 837765199746654346)) (lf 14430134471) (lf 85765396856848) (lf 5637767220)))) (node (node (node (node (lf 155655) (lf 1117024657037197364) (lf 155655) (lf 155655)) (node (lf 131403384971407) (lf 108861583835156) (lf 131403384971407) (lf 131403384971407)) (lf 53332555816989) (lf 94563100622864)) (node (node (lf 42334217805837) (lf 14965792804) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622839) (lf 108863060230186) (lf 16711622839) (lf 16711622839)) (lf 13577380161132323209296) (lf 837755296893321244)) (node (node (lf 3959660571) (lf 12819333180) (lf 3959660571) (lf 3959660571)) (node (lf 11953832472922519257092) (lf 101162855235640) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 8657838145) (lf 927833887450136616)) (node (node (lf 10773096719422698307588) (lf 9127362568) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 44535523123217) (lf 3457359) (lf 95661807009838))) (node (node (node (lf 4630618117) (lf 5100863552) (lf 4630618117) (lf 4630618117)) (node (lf 102266796662930) (lf 8117513229723985657876) (lf 102266796662930) (lf 102266796662930)) (lf 139103053766813) (lf 131948912050192)) (node (node (lf 13892968591) (lf 14966423564) (lf 13892968591) (lf 13892968591)) (node (lf 9224227824150620029082) (lf 111063023042616) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 8121147479) (lf 1116978477548535836)) (node (node (lf 85837127663781805736280076) (lf 105015306780722) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259986953) (lf 990907372917112900) (lf 57729259986953) (lf 57729259986953)) (lf 3457297) (lf 9150566937645734903848)) (node (node (lf 100067236438150) (lf 936823494653018120) (lf 100067236438150) (lf 100067236438150)) (lf 1712334) (lf 3539297) (lf 1116988373153251374))) (node (node (node (lf 11208302727) (lf 5637767240) (lf 11208302727) (lf 11208302727)) (node (lf 33538661720085) (lf 14093533220) (lf 33538661720085) (lf 33538661720085)) (lf 12987084341976450695200) (lf 756690503600504860)) (node (node (lf 14161240211) (lf 1004418175557320724) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311925) (lf 14093533252) (lf 68723839311925) (lf 68723839311925)) (lf 16846119099) (lf 9150359772062875484200)) (node (node (lf 8117288054694580748428) (lf 1004418178912763974) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 51132727140427) (lf 3162407) (lf 94564442865708)) (node (node (lf 101166412513416) (lf 103363488743436) (lf 101166412513416) (lf 101166412513416)) (lf 64327135158341) (lf 3342709) (lf 131948912050228))) (node (node (node (lf 92368171745412) (lf 119852807913548) (lf 92368171745412) (lf 92368171745412)) (node (lf 9076653869361651925142) (lf 114356994572324) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 13282196222757367775272) (lf 8043555121041219354652)) (node (node (lf 1499287) (lf 12818645028) (lf 1499287) (lf 1499287)) (node (lf 516155) (lf 14764900444) (lf 516155) (lf 516155)) (lf 2056439) (lf 1080956277062271016)) (node (node (lf 1826971) (lf 81372987424776) (lf 1826971) (lf 1826971)) (lf 114912858300559) (lf 3473729) (lf 94563637723180)) (node (node (lf 102266259726474) (lf 990868890815528972) (lf 102266259726474) (lf 102266259726474)) (lf 2040023) (lf 85767544340496) (lf 136347495530548)))) (node (node (node (node (lf 1204357) (lf 100061195796534) (lf 1204357) (lf 1204357)) (node (lf 1071961176664260750) (lf 120956211920916) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 51133398229021) (lf 95663149137936)) (node (node (lf 94567463469188) (lf 1004393985495842824) (lf 94567463469188) (lf 94567463469188)) (node (lf 33539064487979) (lf 11409457194) (lf 33539064487979) (lf 33539064487979)) (lf 140753663541456) (lf 85768349941788)) (node (node (lf 6107389979) (lf 13557555274) (lf 6107389979) (lf 6107389979)) (node (lf 47834058006599) (lf 891816087292264508) (lf 47834058006599) (lf 47834058006599)) (lf 3162371) (lf 1116985074618269736)) (node (node (lf 30239724216359) (lf 9127657480) (lf 30239724216359) (lf 30239724216359)) (lf 53331750395977) (lf 3424597) (lf 1116988373152989230))) (node (node (node (lf 9463472261) (lf 131948912115776) (lf 9463472261) (lf 9463472261)) (node (lf 33538661834789) (lf 828753594659684388) (lf 33538661834789) (lf 33538661834789)) (lf 138553297944732) (lf 5637734416)) (node (node (lf 10035389081661512728584) (lf 105013292859412) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 35738222026805) (lf 12348883000) (lf 35738222026805) (lf 35738222026805)) (lf 16577650871) (lf 1134992876326518812)) (node (node (lf 103914386186381) (lf 891817741928415288) (lf 103914386186381) (lf 103914386186381)) (node (lf 57729796874249) (lf 936857581124190278) (lf 57729796874249) (lf 57729796874249)) (lf 3277077) (lf 9150666016837537234984)) (node (node (lf 57727112241189) (lf 936823496263729160) (lf 57727112241189) (lf 57727112241189)) (lf 50033618231379) (lf 3260777) (lf 100061195714612))) (node (node (node (lf 11208417415) (lf 113255335444552) (lf 11208417415) (lf 11208417415)) (node (lf 1499191) (lf 828760191729549348) (lf 1499191) (lf 1499191)) (lf 13060808272824844697634) (lf 9150341751067296202780)) (node (node (lf 10182836931262867980292) (lf 1564708) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 33538661785629) (lf 114362497499206) (lf 33538661785629) (lf 33538661785629)) (lf 16980598973) (lf 783718699776720936)) (node (node (lf 8117414157133615890572) (lf 122608835002438) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 51132458688525) (lf 3408175) (lf 819749694476828716)) (node (node (lf 32438747504683) (lf 114358605185036) (lf 32438747504683) (lf 32438747504683)) (lf 51132995510293) (lf 3219847) (lf 113254932742196))) (node (node (node (lf 10403029131) (lf 138546787287116) (lf 10403029131) (lf 10403029131)) (node (lf 31339772813353) (lf 114360350015526) (lf 31339772813353) (lf 31339772813353)) (lf 2072749) (lf 9297933718055750565916)) (node (node (lf 1237141) (lf 1004400584578973734) (lf 1237141) (lf 1237141)) (node (lf 1564855) (lf 828760195756130354) (lf 1564855) (lf 1564855)) (lf 2023647) (lf 819747495990444072)) (node (node (lf 1826959) (lf 846751500763168776) (lf 1826959) (lf 1826959)) (lf 8781650092566125297862) (lf 3178821) (lf 94563637755948)) (node (node (lf 33538124898317) (lf 846758097832935444) (lf 33538124898317) (lf 33538124898317)) (lf 104576584825608357357961242) (lf 92363272028176) (lf 1117005965339246644)))) (node (node (node (node (lf 80273610948740) (lf 100062001201206) (lf 80273610948740) (lf 80273610948740)) (node (lf 63225878437907) (lf 801722105317441556) (lf 63225878437907) (lf 63225878437907)) (lf 53332555767837) (lf 113254932578320)) (node (node (lf 1171471) (lf 105012487815176) (lf 1171471) (lf 1171471)) (node (lf 103916399648923) (lf 11945934898) (lf 103916399648923) (lf 103916399648923)) (lf 68727597867061) (lf 85768350007324)) (node (node (lf 14698127515) (lf 14765514844) (lf 14698127515) (lf 14698127515)) (node (lf 13826056326) (lf 990895279899902012) (lf 13826056326) (lf 13826056326)) (lf 3285391) (lf 1116985074618302504)) (node (node (lf 88859811120682653817520134) (lf 7674674271766769500168) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 53331750395921) (lf 3391835) (lf 95663149285422))) (node (node (node (lf 1006706695) (lf 119852807848000) (lf 1006706695) (lf 1006706695)) (node (lf 64324987412517) (lf 936842186350477348) (lf 64324987412517) (lf 64324987412517)) (lf 778331) (lf 5637767184)) (node (node (lf 5570207763) (lf 14966489108) (lf 5570207763) (lf 5570207763)) (node (lf 33539064504365) (lf 114361826410556) (lf 33539064504365) (lf 33539064504365)) (lf 13872528070710259417144) (lf 774711498374479912)) (node (node (lf 121506840682645) (lf 108864469516356) (lf 121506840682645) (lf 121506840682645)) (lf 50033081294923) (lf 3490077) (lf 837764092583641132)) (node (node (lf 31338833158153) (lf 936825693676011532) (lf 31338833158153) (lf 31338833158153)) (lf 14631485651) (lf 3441009) (lf 102259682132020))) (node (node (node (lf 40133315338247) (lf 138546787287112) (lf 40133315338247) (lf 40133315338247)) (node (lf 93696104730988573316399126) (lf 846777889042399268) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 66527500755017) (lf 6715389547731715719196)) (node (node (lf 83418980840616371454885892) (lf 105015708942372) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103916399599773) (lf 120959835799626) (lf 103916399599773) (lf 103916399599773)) (lf 1056879) (lf 92363272126504)) (node (node (lf 1319067) (lf 122609640308818) (lf 1319067) (lf 1319067)) (lf 51132458639373) (lf 3277113) (lf 837764094328520748)) (node (node (lf 102816082665643) (lf 828739301813977100) (lf 102816082665643) (lf 102816082665643)) (lf 12544308438262509764628) (lf 92362466721827) (lf 131948912115764))) (node (node (node (lf 13624270987) (lf 1135026961187029068) (lf 13624270987) (lf 13624270987)) (node (lf 66524279136297) (lf 828753598686363686) (lf 66524279136297) (lf 66524279136297)) (lf 7584210991) (lf 837755296490618908)) (node (node (lf 1319061) (lf 1004418176765280294) (lf 1319061) (lf 1319061)) (node (lf 11806492703664705601568) (lf 846777891995222072) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 9445859000902036996286) (lf 9150422822457658785832)) (node (node (lf 6509830173) (lf 6789149491433807593480) (lf 6509830173) (lf 6509830173)) (lf 8781650092016033906830) (lf 3342661) (lf 981879282807242796)) (node (node (lf 12684992683) (lf 747678906567671828) (lf 12684992683) (lf 12684992683)) (lf 121510733373595) (lf 92364614205456) (lf 136347495596084))))) (node (node (node (node (node (lf 155653) (lf 131948912312372) (lf 155653) (lf 155653)) (node (lf 11142328850567594852366) (lf 101165002326036) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 53332555817045) (lf 837764092583575568)) (node (node (lf 24740957921293) (lf 119853210615892) (lf 24740957921293) (lf 24740957921293)) (node (lf 11511308765289750364200) (lf 101166478721066) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 1974385) (lf 1116978477548339228)) (node (node (lf 1515681) (lf 12819251250) (lf 1515681) (lf 1515681)) (node (lf 680003) (lf 936849884542795832) (lf 680003) (lf 680003)) (lf 8658034753) (lf 1116985074618204200)) (node (node (lf 303139) (lf 97865662087176) (lf 303139) (lf 303139)) (lf 44535523155985) (lf 3359055) (lf 1135001672419639340))) (node (node (node (lf 4630585349) (lf 1135009369000837178) (lf 4630585349) (lf 4630585349)) (node (lf 12483739827) (lf 990873288056537108) (lf 12483739827) (lf 12483739827)) (lf 51132995575837) (lf 138546787024912)) (node (node (lf 13892706443) (lf 860268902083624972) (lf 13892706443) (lf 13892706443)) (node (lf 138001260109979) (lf 103366441533496) (lf 138001260109979) (lf 138001260109979)) (lf 13724936101522781667380) (lf 981870486714155036)) (node (node (lf 14698373275) (lf 1826932) (lf 14698373275) (lf 14698373275)) (node (lf 40136939708425) (lf 990906273405468740) (lf 40136939708425) (lf 40136939708425)) (lf 3293449) (lf 92365419872296)) (node (node (lf 100067236446375) (lf 8117414143935113560072) (lf 100067236446375) (lf 100067236446375)) (lf 62128917192721) (lf 3473761) (lf 95663954690094))) (node (node (node (lf 4764917767) (lf 131948912312384) (lf 4764917767) (lf 4764917767)) (node (lf 31339638464533) (lf 13288128548) (lf 31339638464533) (lf 31339638464533)) (lf 1827023) (lf 131948912312336)) (node (node (lf 12013723795) (lf 891817739512496148) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860061) (lf 13288128580) (lf 68723570860061) (lf 68723570860061)) (lf 8255135803) (lf 774711499985092648)) (node (node (lf 121508719730837) (lf 12818743364) (lf 121508719730837) (lf 121508719730837)) (lf 13826089098) (lf 3260709) (lf 94563637559340)) (node (node (lf 101166412513416) (lf 7674611223571009454092) (lf 101166412513416) (lf 101166412513416)) (lf 51132995625029) (lf 3178869) (lf 5100798004))) (node (node (node (lf 9740205152083120300036) (lf 113255335444556) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 135801968418983) (lf 990895278289027108) (lf 135801968418983) (lf 135801968418983)) (lf 62129453998121) (lf 7600833263271384809500)) (node (node (lf 5838921751) (lf 122609103093796) (lf 5838921751) (lf 5838921751)) (node (lf 1135011022429847708) (lf 120960372670546) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 2105583) (lf 963862685005807656)) (node (node (lf 1269911) (lf 8117197971152999383048) (lf 1269911) (lf 1269911)) (lf 100949364644900102929465358) (lf 3350935) (lf 1116987273641459756)) (node (node (lf 102266259734699) (lf 909804095509397516) (lf 102266259734699) (lf 102266259734699)) (lf 16577650887) (lf 85766202163216) (lf 119852807847988)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135043453861691444) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403384938639) (lf 111060607123476) (lf 131403384938639) (lf 131403384938639)) (lf 51133398294605) (lf 94563637493776)) (node (node (lf 95118293049483) (lf 122606687084582) (lf 95118293049483) (lf 95118293049483)) (node (lf 16711622825) (lf 114360618450986) (lf 16711622825) (lf 16711622825)) (lf 1657395039200673872) (lf 9297996768450533867548)) (node (node (lf 6107144219) (lf 1564740) (lf 6107144219) (lf 6107144219)) (node (lf 11953868501719538221060) (lf 891816085010546748) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 17249050873) (lf 92364614467624)) (node (node (lf 10773132748219717271556) (lf 108860778528776) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 62128917192783) (lf 3211601) (lf 95662612316206))) (node (node (node (lf 2483200005) (lf 5637734464) (lf 2483200005) (lf 2483200005)) (node (lf 33538930286643) (lf 945837293393559572) (lf 33538930286643) (lf 33538930286643)) (lf 16913244378) (lf 138546787123216)) (node (node (lf 927837190347636870) (lf 860285394758287372) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 9224227824150619963546) (lf 114361557975096) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 8121147447) (lf 1134992876326453276)) (node (node (lf 86322065875085) (lf 122607492825138) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729796874309) (lf 115456506216516) (lf 57729796874309) (lf 57729796874309)) (lf 3490065) (lf 1080956277062631464)) (node (node (lf 1384489) (lf 74773770567688) (lf 1384489) (lf 1384489)) (lf 16107839694) (lf 3162467) (lf 837769590141796404))) (node (node (node (lf 13355786375) (lf 6443073608) (lf 13355786375) (lf 13355786375)) (node (lf 64325524299813) (lf 14764703780) (lf 64325524299813) (lf 64325524299813)) (lf 106390194929471084095471648) (lf 756690504137375772)) (node (node (lf 14161436819) (lf 105013293514772) (lf 14161436819) (lf 14161436819)) (node (lf 35738221912093) (lf 14764703812) (lf 35738221912093) (lf 35738221912093)) (lf 138555311210682) (lf 9297933724652820332584)) (node (node (lf 8117414157133615939732) (lf 1004423676470984774) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 44535388921869) (lf 3211559) (lf 1080958476085526572)) (node (node (lf 101166412513416) (lf 9395798028) (lf 101166412513416) (lf 101166412513416)) (lf 46734814781461) (lf 3424633) (lf 136347495432244))) (node (node (node (lf 1138699) (lf 6443139148) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651826838) (lf 93469628776486) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 2072817) (lf 774704904257503260)) (node (node (lf 1761431) (lf 12818743332) (lf 1761431) (lf 1761431)) (node (lf 516151) (lf 950376) (lf 516151) (lf 516151)) (lf 2056431) (lf 1116985074618105896)) (node (node (lf 1237135) (lf 747672307484622856) (lf 1237135) (lf 1237135)) (lf 114912858267791) (lf 3506497) (lf 94564443029548)) (node (node (lf 1417261) (lf 990868891620835340) (lf 1417261) (lf 1417261)) (lf 2031830) (lf 1134992876326060048) (lf 138546787221556)))) (node (node (node (node (lf 1138823) (lf 1116992771199598646) (lf 1138823) (lf 1138823)) (node (lf 1071961176664227982) (lf 9932963860) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 68725718605853) (lf 4295393296)) (node (node (lf 94568470126730) (lf 12818907144) (lf 94568470126730) (lf 94568470126730)) (node (lf 94905178124558541550665754) (lf 7674692304856976687146) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7852679251) (lf 1134992876326354972)) (node (node (lf 10537361555) (lf 14966931530) (lf 10537361555) (lf 10537361555)) (node (lf 98531217785703672605851654) (lf 936852083566051388) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3187075) (lf 1134999473396187176)) (node (node (lf 30239321546759) (lf 9127755784) (lf 30239321546759) (lf 30239321546759)) (lf 62127843418185) (lf 3424599) (lf 819750795330633774))) (node (node (node (lf 10000343173) (lf 136347495497792) (lf 10000343173) (lf 10000343173)) (node (lf 33538661834773) (lf 936839987327189028) (lf 33538661834773) (lf 33538661834773)) (lf 16913244316) (lf 6443040784)) (node (node (lf 10035389081661512712200) (lf 122605478903828) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 35738222026797) (lf 12348981304) (lf 35738222026797) (lf 35738222026797)) (lf 2039929) (lf 981870487116922908)) (node (node (lf 121506572230797) (lf 1004411580903374904) (lf 121506572230797) (lf 121506572230797)) (node (lf 12101532530700077023300) (lf 990907374527807570) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 3293461) (lf 9298275998224501112872)) (node (node (lf 31338833174537) (lf 666609713080860684) (lf 31338833174537) (lf 31338833174537)) (lf 63228026200147) (lf 3309929) (lf 1116992771199516724))) (node (node (node (lf 13355901063) (lf 113256140750920) (lf 13355901063) (lf 13355901063)) (node (lf 31339772796967) (lf 846774590507466788) (lf 31339772796967) (lf 31339772796967)) (lf 7986815079) (lf 9297915703657241051164)) (node (node (lf 10182981046450943836164) (lf 1826852) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 68723570810925) (lf 13288407110) (lf 68723570810925) (lf 68723570810925)) (lf 17249050813) (lf 9150368779262130241576)) (node (node (lf 221199) (lf 1004417079669555274) (lf 221199) (lf 221199)) (lf 51132727140421) (lf 3162419) (lf 819749695819005996)) (node (node (lf 32438613270539) (lf 120955675049996) (lf 32438613270539) (lf 32438613270539)) (lf 64327672045589) (lf 3416479) (lf 5637734452))) (node (node (node (lf 11476770955) (lf 117654187327564) (lf 11476770955) (lf 11476770955)) (node (lf 66524279136309) (lf 11140923430) (lf 66524279136309) (lf 66524279136309)) (lf 16913399980) (lf 783712102170083356)) (node (node (lf 1237129) (lf 1004403883113906214) (lf 1237129) (lf 1237129)) (node (lf 1564847) (lf 7674692309255023198258) (lf 1564847) (lf 1564847)) (lf 2023615) (lf 819747496795750440)) (node (node (lf 8191210140627507527822) (lf 936823494652755976) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 8191291231262545068174) (lf 3195205) (lf 981879282807177260)) (node (node (lf 33538124849165) (lf 936830091722522644) (lf 33538124849165) (lf 33538124849165)) (lf 104576584825608357357895706) (lf 92363808899088) (lf 119852807913524)))) (node (node (node (node (lf 1089541) (lf 1116992771199762486) (lf 1089541) (lf 1089541)) (node (lf 92487031301390908245950482) (lf 7674692292762348781588) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 68725987057741) (lf 5637570576)) (node (node (lf 3154255887) (lf 891817738707189768) (lf 3154255887) (lf 3154255887)) (node (lf 138001394393267) (lf 114361155321906) (lf 138001394393267) (lf 138001394393267)) (lf 66528305913909) (lf 1134992876326420508)) (node (node (lf 12550627475) (lf 14967079004) (lf 12550627475) (lf 12550627475)) (node (lf 14362927238) (lf 936857579513495620) (lf 14362927238) (lf 14362927238)) (lf 3293443) (lf 1134999473396219944)) (node (node (lf 100617059377319) (lf 828737105206640648) (lf 100617059377319) (lf 100617059377319)) (lf 62127843418129) (lf 3318163) (lf 95663149350958))) (node (node (node (lf 1543577607) (lf 6443073600) (lf 1543577607) (lf 1543577607)) (node (lf 64324987412501) (lf 11945787428) (lf 64324987412501) (lf 64324987412501)) (lf 778327) (lf 6443073552)) (node (node (lf 10134659219) (lf 860285395295158292) (lf 10134659219) (lf 10134659219)) (node (lf 33539064504349) (lf 115461338054716) (lf 33539064504349) (lf 33539064504349)) (lf 16712130745) (lf 6715389554328785485864)) (node (node (lf 103914654638221) (lf 122608834625604) (lf 103914654638221) (lf 103914654638221)) (lf 58829979623499) (lf 3359007) (lf 94562295382060)) (node (node (lf 57728185999397) (lf 990868890009763852) (lf 57728185999397) (lf 57728185999397)) (lf 119861130453138) (lf 3457393) (lf 102260219002932))) (node (node (node (lf 40133315338245) (lf 117654187327560) (lf 40133315338245) (lf 40133315338245)) (node (lf 101717107957927) (lf 936849882931986468) (lf 101717107957927) (lf 101717107957927)) (lf 66527500754985) (lf 6862963500321660567580)) (node (node (lf 10182981059645553156100) (lf 122608163455012) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 139100906021037) (lf 115462680232016) (lf 139100906021037) (lf 139100906021037)) (lf 1007735) (lf 92363808997416)) (node (node (lf 1319063) (lf 5460866824533992112136) (lf 1319063) (lf 1319063)) (lf 12249052440094493458500) (lf 3326265) (lf 9297996777246626889772)) (node (node (lf 96218878664843) (lf 7674674273965792755724) (lf 96218878664843) (lf 96218878664843)) (lf 1761367) (lf 92363473453096) (lf 136347495497780))) (node (node (node (lf 11476885643) (lf 131948912312396) (lf 11476885643) (lf 11476885643)) (node (lf 35737953542185) (lf 945847186716393510) (lf 35737953542185) (lf 35737953542185)) (lf 7449731119) (lf 85766202359836)) (node (node (lf 12416360585) (lf 1004423674323501094) (lf 12416360585) (lf 12416360585)) (node (lf 11806492703664705568800) (lf 846777892800528440) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 8658067553) (lf 92363809095720)) (node (node (lf 4362346513) (lf 7674593206973476683784) (lf 4362346513) (lf 4362346513)) (lf 1712209) (lf 3162439) (lf 94564443127852)) (node (node (lf 11611234445) (lf 7748380189865518874644) (lf 11611234445) (lf 11611234445)) (lf 9224371956933029675162) (lf 92365419511824) (lf 138546787287092))))) (node (node (node (node (node (lf 286725) (lf 136347495694388) (lf 286725) (lf 286725)) (node (lf 11142328850567594819598) (lf 103364025614356) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 53332555817037) (lf 94562295316496)) (node (node (lf 42333143965709) (lf 138546787385428) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639145) (lf 103365502009386) (lf 12416639145) (lf 12416639145)) (lf 1657386792662138960) (lf 1134992876326256668)) (node (node (lf 1515657) (lf 12819300408) (lf 1515657) (lf 1515657)) (node (lf 46734412161093) (lf 936849885348102200) (lf 46734412161093) (lf 46734412161093)) (lf 8657969249) (lf 1134999473396121640)) (node (node (lf 319523) (lf 101164197019656) (lf 319523) (lf 319523)) (lf 53331750412361) (lf 3408207) (lf 9298276000423524368428))) (node (node (node (lf 1409392645) (lf 102260219150394) (lf 1409392645) (lf 1409392645)) (node (lf 12215279762) (lf 81371645640724) (lf 12215279762) (lf 12215279762)) (lf 68725718556701) (lf 4832362512)) (node (node (lf 11745222791) (lf 860280996711710732) (lf 11745222791) (lf 11745222791)) (node (lf 7010609527555859234970) (lf 12348588088) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 13724936103172250435636) (lf 85768350040092)) (node (node (lf 1286173) (lf 891817741525762098) (lf 1286173) (lf 1286173)) (node (lf 57729796874311) (lf 114356189265988) (lf 57729796874311) (lf 57729796874311)) (lf 3326217) (lf 1116985074618368040)) (node (node (lf 95668787273862) (lf 846751503716155400) (lf 95668787273862) (lf 95668787273862)) (lf 101553901350691461298487368) (lf 3490145) (lf 95663954755630))) (node (node (node (lf 9597689991) (lf 138546787385408) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864357) (lf 13556596772) (lf 64325255864357) (lf 64325255864357)) (lf 12987084341976450695248) (lf 6346436651858344083484)) (node (node (lf 14161207443) (lf 1004413777510744084) (lf 14161207443) (lf 14161207443)) (node (lf 35738221977645) (lf 13556596804) (lf 35738221977645) (lf 35738221977645)) (lf 16980599003) (lf 774711500521963560)) (node (node (lf 121508719730829) (lf 14966227012) (lf 121508719730829) (lf 121508719730829)) (lf 14631395466) (lf 3309861) (lf 963864884029063212)) (node (node (lf 12349415590) (lf 97865930522636) (lf 12349415590) (lf 12349415590)) (lf 64327672045651) (lf 3277173) (lf 5637668916))) (node (node (node (lf 11342520455) (lf 981897974504865868) (lf 11342520455) (lf 11342520455)) (node (lf 135801968320663) (lf 103361072824356) (lf 135801968320663) (lf 135801968320663)) (lf 66527500509225) (lf 774704903452196892)) (node (node (lf 1237139) (lf 122609505796132) (lf 1237139) (lf 1237139)) (node (lf 138551150084252) (lf 14093811794) (lf 138551150084252) (lf 138551150084252)) (lf 2105567) (lf 981877083783725096)) (node (node (lf 1269903) (lf 630578721601978376) (lf 1269903) (lf 1269903)) (lf 100949364644900102929432590) (lf 3375425) (lf 1135001672419377196)) (node (node (lf 95669055742090) (lf 990868890010025996) (lf 95669055742090) (lf 95669055742090)) (lf 14430036119) (lf 85766739034128) (lf 6443073588)))) (node (node (node (node (lf 1106053) (lf 837769591886659638) (lf 1106053) (lf 1106053)) (node (lf 855780147877691534) (lf 114359142055956) (lf 855780147877691534) (lf 855780147877691534)) (lf 68725718605909) (lf 981879282806915088)) (node (node (lf 95118293049477) (lf 122608834625599) (lf 95118293049477) (lf 95118293049477)) (node (lf 136351858475176) (lf 120957688315946) (lf 136351858475176) (lf 136351858475176)) (lf 16175194321) (lf 85766739329052)) (node (node (lf 3959644179) (lf 1826884) (lf 3959644179) (lf 3959644179)) (node (lf 11953868503918561476612) (lf 936852081955340348) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 17249050865) (lf 92365419773992)) (node (node (lf 10773132750418740527108) (lf 114358336749576) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 53331750412305) (lf 3162451) (lf 95663149187118))) (node (node (node (lf 4630683653) (lf 117653516124224) (lf 4630683653) (lf 4630683653)) (node (lf 31339638579237) (lf 990873289667346452) (lf 31339638579237) (lf 31339638579237)) (lf 138553297944732) (lf 5100863504)) (node (node (lf 44531361882121) (lf 105012756250636) (lf 44531361882121) (lf 44531361882121)) (node (lf 9224227823600260169882) (lf 115461069619256) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7986667575) (lf 981870486714220572)) (node (node (lf 103914386186389) (lf 105015709040696) (lf 103914386186389) (lf 103914386186389)) (node (lf 44535120437257) (lf 120953259130948) (lf 44535120437257) (lf 44535120437257)) (lf 3522833) (lf 1116985074618466344)) (node (node (lf 31338833174565) (lf 7674737322161552801800) (lf 31338833174565) (lf 31338833174565)) (lf 1966289) (lf 3309923) (lf 100059853537332))) (node (node (node (lf 11208351879) (lf 131948912148552) (lf 11208351879) (lf 11208351879)) (node (lf 64325524299797) (lf 852004) (lf 64325524299797) (lf 64325524299797)) (lf 12987084341976450596896) (lf 756690504405811228)) (node (node (lf 1220629) (lf 122605479559188) (lf 1220629) (lf 1220629)) (node (lf 68723839311917) (lf 852036) (lf 68723839311917) (lf 68723839311917)) (lf 2072701) (lf 783718697629237288)) (node (node (lf 8117414157133615939724) (lf 108864469794886) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 51132458688581) (lf 3457325) (lf 1116987273641361452)) (node (node (lf 12349415560) (lf 108861046964236) (lf 12349415560) (lf 12349415560)) (lf 64327135158293) (lf 3449251) (lf 138546787123252))) (node (node (node (lf 2885787659) (lf 131948912214092) (lf 2885787659) (lf 2885787659)) (node (lf 1515577) (lf 101166210285606) (lf 1515577) (lf 1515577)) (lf 1974445) (lf 8855211860285916020764)) (node (node (lf 14429905047) (lf 14966226980) (lf 14429905047) (lf 14429905047)) (node (lf 516143) (lf 6936804531906789441586) (lf 516143) (lf 516143)) (lf 2056415) (lf 1134999473396023336)) (node (node (lf 1826967) (lf 9127100424) (lf 1826967) (lf 1826967)) (lf 113813078204559) (lf 3522881) (lf 1135001672419442732)) (node (node (lf 33538124898341) (lf 9932406804) (lf 33538124898341) (lf 33538124898341)) (lf 1794139) (lf 774711497837576208) (lf 113255335444532)))) (node (node (node (node (lf 1204359) (lf 100062001168438) (lf 1204359) (lf 1204359)) (node (lf 1466419) (lf 9933062164) (lf 1466419) (lf 1466419)) (lf 53332555767885) (lf 4832264208)) (node (node (lf 774704907278172292) (lf 14966390792) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 94905178124558541550600218) (lf 101167015591986) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7852679219) (lf 85767007830044)) (node (node (lf 10537361547) (lf 14094426194) (lf 10537361547) (lf 10537361547)) (node (lf 14362984647) (lf 936852084371357756) (lf 14362984647) (lf 14362984647)) (lf 3195139) (lf 927833887450169384)) (node (node (lf 56628540153895) (lf 6936804508817045258248) (lf 56628540153895) (lf 56628540153895)) (lf 44535388905489) (lf 3490135) (lf 837765193840148526))) (node (node (node (lf 10000375941) (lf 138546787188800) (lf 10000375941) (lf 10000375941)) (node (lf 64325524299827) (lf 91266444738596) (lf 64325524299827) (lf 64325524299827)) (lf 1826911) (lf 131948912115728)) (node (node (lf 1204243) (lf 860280997248581652) (lf 1204243) (lf 1204243)) (node (lf 35738222026781) (lf 12617023548) (lf 35738222026781) (lf 35738222026781)) (lf 66528306077753) (lf 9298140883638609985564)) (node (node (lf 88521223348365) (lf 105015709433912) (lf 88521223348365) (lf 88521223348365)) (lf 12101424440460528091144) (lf 3326229) (lf 783720896652492844)) (node (node (lf 57728185999399) (lf 81373255860236) (lf 57728185999399) (lf 57728185999399)) (lf 102158438002440724053245970) (lf 3285391) (lf 102258876825652))) (node (node (node (lf 13356032135) (lf 6443139144) (lf 13356032135) (lf 13356032135)) (node (lf 93696104730989123407855638) (lf 936846584397053988) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7047274567) (lf 6420241642551826022428)) (node (node (lf 10182981059645553156114) (lf 105015306240036) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 68723570810909) (lf 13288505414) (lf 68723570810909) (lf 68723570810909)) (lf 16980353213) (lf 819747494782468136)) (node (node (lf 188431) (lf 122609103437898) (lf 188431) (lf 188431)) (lf 44535388872717) (lf 3424567) (lf 837764092986343468)) (node (node (lf 58827831877675) (lf 9396092940) (lf 58827831877675) (lf 58827831877675)) (lf 64327135043605) (lf 3359103) (lf 117653516124212))) (node (node (node (lf 13624254603) (lf 119853210615884) (lf 13624254603) (lf 13624254603)) (node (lf 35737953558569) (lf 7674674288259443916838) (lf 35737953558569) (lf 35737953558569)) (lf 1957999) (lf 783712102706954268)) (node (node (lf 1515671) (lf 122606687125542) (lf 1515671) (lf 1515671)) (node (lf 11806208975238779568160) (lf 846774594265645106) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 1958111) (lf 9150404808059149271080)) (node (node (lf 2214830097) (lf 74773770305544) (lf 2214830097) (lf 2214830097)) (lf 8781650092566125297806) (lf 3260741) (lf 94564443062316)) (node (node (lf 1351112876580175884) (lf 81371645378580) (lf 1351112876580175884) (lf 1351112876580175884)) (lf 121510733439179) (lf 92364077334544) (lf 6443139124)))) (node (node (node (node (lf 872488965) (lf 102259413745722) (lf 872488965) (lf 872488965)) (node (lf 92487031319405306755432466) (lf 8117414150532183326740) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 53332555702301) (lf 6442876944)) (node (node (lf 5301739535) (lf 1004411577682149384) (lf 5301739535) (lf 5301739535)) (node (lf 103916399583387) (lf 120958225186866) (lf 103916399583387) (lf 103916399583387)) (lf 68727329169461) (lf 927827290380402716)) (node (node (lf 14698111123) (lf 1564776) (lf 14698111123) (lf 14698111123)) (node (lf 117661570228358) (lf 108858631045188) (lf 117661570228358) (lf 117661570228358)) (lf 3350935) (lf 927833887852838952)) (node (node (lf 96218610196615) (lf 846751501300236296) (lf 96218610196615) (lf 96218610196615)) (lf 62128917192777) (lf 3375457) (lf 95663954657326))) (node (node (node (lf 2617319431) (lf 131948912148544) (lf 2617319431) (lf 2617319431)) (node (lf 33538930286629) (lf 12348489764) (lf 33538930286629) (lf 33538930286629)) (lf 778319) (lf 131948912148496)) (node (node (lf 10403094675) (lf 1004400583371014164) (lf 10403094675) (lf 10403094675)) (node (lf 68723570860085) (lf 120958896275516) (lf 68723570860085) (lf 68723570860085)) (lf 17249018041) (lf 6862963506918730334248)) (node (node (lf 121506840682637) (lf 122609103093828) (lf 121506840682637) (lf 121506840682637)) (lf 99739700883462732043010058) (lf 3440927) (lf 94562832252972)) (node (node (lf 57727112224777) (lf 6789149493632830849036) (lf 57727112224777) (lf 57727112224777)) (lf 14363025554) (lf 3482023) (lf 1116994970222805044))) (node (node (node (lf 40134926016521) (lf 131948912312392) (lf 40134926016521) (lf 40134926016521)) (node (lf 101717107957911) (lf 101162049536036) (lf 101717107957911) (lf 101717107957911)) (lf 57731273269289) (lf 774704902110019612)) (node (node (lf 10537312403) (lf 12818350116) (lf 10537312403) (lf 10537312403)) (node (lf 139100906021021) (lf 120960238452816) (lf 139100906021021) (lf 139100906021021)) (lf 115457138689183988937637950) (lf 92364077432872)) (node (node (lf 1319055) (lf 630578717038575624) (lf 1319055) (lf 1319055)) (lf 12249052440094493458444) (lf 3359035) (lf 94562832351276)) (node (node (lf 102815948431499) (lf 8117396131735627300876) (lf 102815948431499) (lf 102815948431499)) (lf 12618104422856248672278) (lf 756690501989793808) (lf 138546787188788))) (node (node (node (lf 13624369291) (lf 136347495694412) (lf 13624369291) (lf 13624369291)) (node (lf 66524816023605) (lf 91267250290726) (lf 66524816023605) (lf 66524816023605)) (lf 16175194319) (lf 85766739230748)) (node (node (lf 1220745) (lf 122606687518758) (lf 1220745) (lf 1220745)) (node (lf 565315) (lf 936849882932084792) (lf 565315) (lf 565315)) (lf 8658067521) (lf 92364077531176)) (node (node (lf 6509830161) (lf 747672311913824264) (lf 6509830161) (lf 6509830161)) (lf 44535523156041) (lf 3424585) (lf 1116987273641623596)) (node (node (lf 12684992653) (lf 747678909788897300) (lf 12684992653) (lf 12684992653)) (lf 9224371956933029609626) (lf 1116985074618007568) (lf 119853210615860))))) (node (node (node (node (node (lf 90119) (lf 138546787385396) (lf 90119) (lf 90119)) (node (lf 131403384971431) (lf 9932668948) (lf 131403384971431) (lf 131403384971431)) (lf 68725987057755) (lf 94562832187408)) (node (node (lf 42334217707533) (lf 1135026961187078234) (lf 42334217707533) (lf 42334217707533)) (node (lf 136901614297257) (lf 11409063978) (lf 136901614297257) (lf 136901614297257)) (lf 1657395039200723024) (lf 819740899189112860)) (node (node (lf 828750302433935496) (lf 14966784056) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 97926090784102505085681668) (lf 990893080876646456) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 8657969217) (lf 92364077596712)) (node (node (lf 417827) (lf 103363220307976) (lf 417827) (lf 417827)) (lf 62127843434569) (lf 3440975) (lf 837765192095268910))) (node (node (node (lf 2483134469) (lf 102261024456762) (lf 2483134469) (lf 2483134469)) (node (lf 12483715218) (lf 936830094138802196) (lf 12483715218) (lf 12483715218)) (lf 68725718491165) (lf 6442975248)) (node (node (lf 13892706439) (lf 12818939916) (lf 13892706439) (lf 13892706439)) (node (lf 9224227824150620029098) (lf 108863999754296) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 2023543) (lf 1080949679992700956)) (node (node (lf 51129237020685) (lf 1004411580500721714) (lf 51129237020685) (lf 51129237020685)) (node (lf 44535120453641) (lf 114356994572356) (lf 44535120453641) (lf 44535120453641)) (lf 3375377) (lf 1134999473396285480)) (node (node (lf 100066833784966) (lf 891787497708224520) (lf 100066833784966) (lf 100066833784966)) (lf 16107839694) (lf 3514795) (lf 1080959575597416494))) (node (node (node (lf 10134560903) (lf 113254932774984) (lf 10134560903) (lf 10134560903)) (node (lf 64325255864341) (lf 13959299108) (lf 64325255864341) (lf 64325255864341)) (lf 12986944728738600452128) (lf 756690502795198492)) (node (node (lf 12013756563) (lf 1004417076045676564) (lf 12013756563) (lf 12013756563)) (node (lf 35738221977629) (lf 13959299140) (lf 35738221977629) (lf 35738221977629)) (lf 16980598971) (lf 774711501327269928)) (node (node (lf 6936696433977169445004) (lf 1004417079401119814) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 44535388921925) (lf 3326245) (lf 981879282806980652)) (node (node (lf 11342758024) (lf 101164465455116) (lf 11342758024) (lf 11342758024)) (lf 51132995624981) (lf 3309941) (lf 6442975284))) (node (node (node (lf 11342520453) (lf 113256140750924) (lf 11342520453) (lf 11342520453)) (node (lf 7010591510958326464662) (lf 103361878130724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 13282160193960348811304) (lf 7895981168451274506268)) (node (node (lf 1237127) (lf 122609640030244) (lf 1237127) (lf 1237127)) (node (lf 532543) (lf 14764802140) (lf 532543) (lf 532543)) (lf 2105535) (lf 92365419610152)) (node (node (lf 1564827) (lf 666607514057605128) (lf 1564827) (lf 1564827)) (lf 114912858300615) (lf 3408193) (lf 94563100852268)) (node (node (lf 102266125508746) (lf 8117477196528920117260) (lf 102266125508746) (lf 102266125508746)) (lf 9076798001593970114710) (lf 85767007469584) (lf 131948912148532)))) (node (node (node (node (lf 1138821) (lf 100060390490166) (lf 1138821) (lf 1138821)) (node (lf 1071961176664260774) (lf 115458653700116) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 51133398294557) (lf 94564442800144)) (node (node (lf 85771370446980) (lf 860268901815189512) (lf 85771370446980) (lf 85771370446980)) (node (lf 1531963) (lf 11409358890) (lf 1531963) (lf 1531963)) (lf 17248952529) (lf 85767007764508)) (node (node (lf 6107127819) (lf 14966898758) (lf 6107127819) (lf 6107127819)) (node (lf 1630279) (lf 103361072889916) (lf 1630279) (lf 1630279)) (lf 17249018097) (lf 1080956277062434856)) (node (node (lf 1368103) (lf 120955406614536) (lf 1368103) (lf 1368103)) (lf 62127843434513) (lf 3391829) (lf 95663954493486))) (node (node (node (lf 4630814725) (lf 6443040832) (lf 4630814725) (lf 4630814725)) (node (lf 64325255864371) (lf 11140382756) (lf 64325255864371) (lf 64325255864371)) (lf 138553297944732) (lf 113254932742160)) (node (node (lf 10035389081661512728588) (lf 105012756643852) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1548349) (lf 120958627840056) (lf 1548349) (lf 1548349)) (lf 16712130743) (lf 85768350105628)) (node (node (lf 121506572230805) (lf 122607895085112) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729259970569) (lf 120954064437316) (lf 57729259970569) (lf 57729259970569)) (lf 3178773) (lf 1134999473396383784)) (node (node (lf 22542605918217) (lf 891787499989942280) (lf 22542605918217) (lf 22542605918217)) (lf 1728595) (lf 3211625) (lf 100060390408244))) (node (node (node (lf 13355835527) (lf 138546787221576) (lf 13355835527) (lf 13355835527)) (node (lf 64324987297813) (lf 950308) (lf 64324987297813) (lf 64324987297813)) (lf 942183) (lf 756690504942682140)) (node (node (lf 46732801187861) (lf 122606686879780) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723839311901) (lf 950340) (lf 68723839311901) (lf 68723839311901)) (lf 68727329235005) (lf 783718698971414568)) (node (node (lf 8117414155484147122316) (lf 108864469893190) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 42336231399437) (lf 3359023) (lf 1135001672419278892)) (node (node (lf 1400875) (lf 111060070252556) (lf 1400875) (lf 1400875)) (lf 64327672045637) (lf 3187075) (lf 5100863540))) (node (node (node (lf 9597722763) (lf 136347495596108) (lf 9597722763) (lf 9597722763)) (node (lf 35737953558581) (lf 103365233573926) (lf 35737953558581) (lf 35737953558581)) (lf 16980517037) (lf 9150359765465805717532)) (node (node (lf 10134659209) (lf 12819152934) (lf 10134659209) (lf 10134659209)) (node (lf 1564859) (lf 7674674294856513683506) (lf 1564859) (lf 1564859)) (lf 2023663) (lf 819747495453573160)) (node (node (lf 1564815) (lf 828737101985251336) (lf 1564815) (lf 1564815)) (lf 131405532717199) (lf 3547567) (lf 927836086473424940)) (node (node (lf 24741897609229) (lf 801722100888141844) (lf 24741897609229) (lf 24741897609229)) (lf 51133398278219) (lf 92362466721808) (lf 113256140750900)))) (node (node (node (node (lf 1204363) (lf 1116992771199664182) (lf 1204363) (lf 1204363)) (node (lf 32439284441139) (lf 6936777493816350752788) (lf 32439284441139) (lf 32439284441139)) (lf 68725987057749) (lf 5100699664)) (node (node (lf 94568470126724) (lf 860288693024784392) (lf 94568470126724) (lf 94568470126724)) (node (lf 103916399648939) (lf 103366038880306) (lf 103916399648939) (lf 103916399648939)) (lf 68727597867093) (lf 85767544700956)) (node (node (lf 12550643867) (lf 14966997074) (lf 12550643867) (lf 12550643867)) (node (lf 117661570228358) (lf 990895279094595644) (lf 117661570228358) (lf 117661570228358)) (lf 3219847) (lf 92365419806760)) (node (node (lf 30239724199943) (lf 828737102790721544) (lf 30239724199943) (lf 30239724199943)) (lf 62128917192781) (lf 3359067) (lf 95662343979054))) (node (node (node (lf 81373256810629) (lf 5637767232) (lf 81373256810629) (lf 81373256810629)) (node (lf 29140480991253) (lf 11408850980) (lf 29140480991253) (lf 29140480991253)) (lf 794719) (lf 113254932774928)) (node (node (lf 3422724115) (lf 12819005460) (lf 3422724115) (lf 3422724115)) (node (lf 68723839311931) (lf 108864268189756) (lf 68723839311931) (lf 68723839311931)) (lf 13872528070710259515448) (lf 1134992876326617116)) (node (node (lf 103914654638229) (lf 122608163913788) (lf 103914654638229) (lf 103914654638229)) (lf 1663051) (lf 3391773) (lf 819749693805723692)) (node (node (lf 57727112241161) (lf 9395535884) (lf 57727112241161) (lf 57727112241161)) (lf 102158438020455122562727954) (lf 3375473) (lf 102259413696564))) (node (node (node (lf 1122313) (lf 136347495596104) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407757334) (lf 97864319909924) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7047274535) (lf 774704901304713244)) (node (node (lf 10182981059645083369476) (lf 122607492284452) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 68723570745373) (lf 114362765934666) (lf 68723570745373) (lf 68723570745373)) (lf 1153060609606779068) (lf 837761893560385576)) (node (node (lf 86441664369572614215221262) (lf 1004418179583852624) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 51132727140365) (lf 3506487) (lf 837764093791649836)) (node (node (lf 32438747488267) (lf 9396191244) (lf 32438747488267) (lf 32438747488267)) (lf 12544308438262509879364) (lf 3383707) (lf 6443040820))) (node (node (node (lf 11476787339) (lf 1080983764853276748) (lf 11476787339) (lf 11476787339)) (node (lf 66524816023607) (lf 828753597881057318) (lf 66524816023607) (lf 66524816023607)) (lf 7584211023) (lf 819740897712701468)) (node (node (lf 10805747849) (lf 1004411579695415334) (lf 10805747849) (lf 10805747849)) (node (lf 96718788228421268288241696) (lf 7674692312553558081592) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1958079) (lf 837761894499958824)) (node (node (lf 4362346525) (lf 91268592222216) (lf 4362346525) (lf 4362346525)) (lf 8781650092566125265038) (lf 3293509) (lf 1135001672419475500)) (node (node (lf 103915460059277) (lf 91269397528596) (lf 103915460059277) (lf 103915460059277)) (lf 138003542139091) (lf 927833887449874448) (lf 131948912214068)))) (node (node (node (node (lf 1409359877) (lf 102260219052090) (lf 1409359877) (lf 1409359877)) (node (lf 102816619585683) (lf 846758101591228436) (lf 102816619585683) (lf 102816619585683)) (lf 68725987057693) (lf 131948911951888)) (node (node (lf 5301985295) (lf 1004417075240370184) (lf 5301985295) (lf 5301985295)) (node (lf 102816351084699) (lf 11946229810) (lf 102816351084699) (lf 102816351084699)) (lf 13724936103172250681428) (lf 85767544733724)) (node (node (lf 12550627467) (lf 1826920) (lf 12550627467) (lf 12550627467)) (node (lf 44535120453701) (lf 990902974870536260) (lf 44535120453701) (lf 44535120453701)) (lf 3482023) (lf 927833888658145320)) (node (node (lf 100617059360903) (lf 7305757404690416893960) (lf 100617059360903) (lf 100617059360903)) (lf 53331750363153) (lf 3408225) (lf 95663149383726))) (node (node (node (lf 4764803079) (lf 138546787221568) (lf 4764803079) (lf 4764803079)) (node (lf 33538930286613) (lf 12616957988) (lf 33538930286613) (lf 33538930286613)) (lf 1827035) (lf 113256140750864)) (node (node (lf 12013707411) (lf 860288693830090772) (lf 12013707411) (lf 12013707411)) (node (lf 33539064438813) (lf 12617318460) (lf 33539064438813) (lf 33539064438813)) (lf 140754200477880) (lf 774711499179786280)) (node (node (lf 103914386137229) (lf 122609505796164) (lf 103914386137229) (lf 103914386137229)) (lf 14631420107) (lf 3178789) (lf 94563100688428)) (node (node (lf 57728185999369) (lf 747674510937079820) (lf 57728185999369) (lf 57728185999369)) (lf 14631461010) (lf 3506545) (lf 1135009369000722484))) (node (node (node (lf 79791760605864921497911300) (lf 138546787385416) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 135802102669491) (lf 101162854842404) (lf 135802102669491) (lf 135802102669491)) (lf 66528037642313) (lf 774704902646890524)) (node (node (lf 10537312389) (lf 108864469516324) (lf 10537312389) (lf 10537312389)) (node (lf 139100905906333) (lf 13959495760) (lf 139100905906333) (lf 139100905906333)) (lf 2105595) (lf 927833887449972776)) (node (node (lf 1564833) (lf 6124949611188743929864) (lf 1564833) (lf 1564833)) (lf 12249052440094493409292) (lf 3391803) (lf 94563100786732)) (node (node (lf 102816082649227) (lf 828739304229896204) (lf 102816082649227) (lf 102816082649227)) (lf 12618104422856248573974) (lf 774704900767711248) (lf 113254932774964))) (node (node (node (lf 13624500363) (lf 138546787385420) (lf 13624500363) (lf 13624500363)) (node (lf 66524279119913) (lf 945847188998209574) (lf 66524279119913) (lf 66524279119913)) (lf 16175194287) (lf 85767007666204)) (node (node (lf 1515669) (lf 12819185706) (lf 1515669) (lf 1515669)) (node (lf 581699) (lf 101162049634360) (lf 581699) (lf 581699)) (lf 8658034801) (lf 92364614402088)) (node (node (lf 6510092321) (lf 93467615510536) (lf 6510092321) (lf 6510092321)) (lf 53331750412365) (lf 3162443) (lf 1135001672419541036)) (node (node (lf 103365704237196) (lf 93468420816916) (lf 103365704237196) (lf 103365704237196)) (lf 9224371956382669815962) (lf 1134999473395925008) (lf 1117012562409111604))))))
set_option maxRecDepth 524288 in
private def p15331 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x158c2e045bb808a01a22dac47f042116b624082108b5716842c783dc8b4f2bec058443b836e2932023c56b0b4a29ea022c045008e05ca005c00b087514b605784870a5a17022cdc0870fd116661e48a068b2f032c113457f801a0054070453b806a2dd221bc4370a7515be178857e8adb0b9c5b1443988722e82176c02316fd0816176820488970bf45b74127805a049a21ec02b16810bee0168b5885d70b9c17d425982f6295212bc437089508761758256833306140cc420185da08020c5c2eb04b1060e0c1818a831b060c0c64187830e08721dac2e716690bde17382f685eb0b9c17a430985fa0c22186c2fd06190c4e18183b485ff0bfc18943f388720fca1b1c43d06c5158e2b7856c8a5b15bc29645398b4e14e2295c5a70a55151e2b185468a4b158c292400b8b36002a2c9c5bd0b7516262de85888a9b16f42a645918b9a16422c7c5cd0b2515f62e6857c8b1b174c2cc458b8ba6163a2c0c5d30b01157e2e9855e89bb175c26e45838bae165a2aec5d70b0515662eb855c8a7b16d42e2451b8b6a156228ac5d10b1511462e7845085d3173c17445118b9e163226ec5d509b911462d58450887716b422841578a7a055a005c51b00150fc628a800a85d31444005429385d20a4a14ac2e905290f7e21c83f087bb10ec1ee436588760f7a19ec43d06c90c06180833c876f0c0c1db4449886e1122222c4370889111e21b844694f705fc53d4b9f85de2e7a5c3c2ef170d2dde0be8b7696bf14245af4b5d85d22d7259cc2f316712bc62148af0841f0bcc107437988860de21b9c44306e50dc6221837086ef110c1bb426b85e209aa156c2ef05590a9e17782a6854b0bbc15243e788820f9a134c2f104d10ffe21f83fe87f710fc1fd43fd887e0ff25d2c28917492d2e1788b4a977302143f44bb7816e086c5b980d8976b04b40b94bb396fa0c2a5d8c0b914fd16562d385948aab17342aa4baf822e051a5d6c4a10b8f0c2c2bb85c693fb02dc53f49f993f227f25d5c5330b8d2ea60268ba703490c7602a831c974f0294050801886170bf41854ba585e212bc074826894f710dc284844893f7131421484d693f327e44fd83d514f527e61e683c913f12e8e165841917252ca61e68b28972705fc5c94ba18222130c1d883f0973f131c153444d886e11325cec44107d5099e17880e904cd2e6e2d085cb8b9a172a599ca2d165e0f2c5994a7f85fa00b406b8b7d061529f608a808b028d27f64fe8a7f079629f25ccc8cd12b20f2c4a24b97959e28541e58ae4972b032c1de4b93886e14242248b610de90aa617782a882b305640b1810697232e245c7c18102c6052a5c6c049034d2e2e21f84410771086e0c3821a971306040834b87898e0aa22d9c5b30a47166c291457f81d209aa2a7c57f0a9d081604d820485570bbc1554b8585de131c1554b83822e05325c0c07f03cd084e1798212860f0bf418347678c5a1a54041876696ff0cbc1854b1f86ae0d541a58b1e968f261405689c68aef166c2bb4b3d967a035a299c59b0a65049e17e8359024e2d1c5ac8b7d8af214d62b1853496f70e8c2828b7988f2147a101c47905da026c10142f989f60b9c0bf82cd05f12dde21b85050746112a5bac08b004e013400c4b738a5e154e2e7855296e3032c1e0425585d609525afc2e716bd2dbe0118308868301d41a04b6d8bae153a5b5c59f0a6f174c29b4097948e29c40d7898c8127024c007809696d301d41a14b6782a602ba1bac44301520dd25b2c07506892d8e21b817f16be112c5b0c56b0b4b169c2d24b5f82fe0bea5aec4c302220a4a5adc43f05de132427c4151819608920a7c14f02b205425acc23b07aa02dc06c4b578312017c290c5410ba214825aac03f00c12d4e26384f896a306f40c44b4f828610c25a6c29d02e5146628c85c509452d2e25880ed04d12d2607b80ef02e52d1e01683d506192d16264822696870f3405c80d89683093c0c6453b82f2055c224853b0bae167259fc0d9167b150c298c5b50a612ce623f8212817b01fc1a14005800a000c59c40bb817a02ec0b9437589020dd2108c2f304212cee221848106f1009e0958135011605cc05d808f003204ac09a80269673125410d45b788860dd22d7caf302e515fe2eb85b68af7173c2bf45138a2615ea2adc0eb02e5147628e855a8a2f145c2d7454b8ba2152a106c2f3041915262e78548966f03040704afb8b4614a62de852895e7039c072801895e3131408c83fa94ab026c058481380aa069a37ac2e705f1147e2d1851f0b76121a377c0bf044909ce139827d04de09ec37a427384e6204c138870284e709cc13f86ee903f0ae440f4a51822a04641a2496782ba05940a641898306062231fca5115e218fa115c96715e608ac11e8a5495e72bcc1168a6095e32bc4533822d15e929465288241045608f452b49b39366090411e8a4e95e308bc1228a528c7f18fc528caf1046a092c5284af194be08c457849b3947a092c559463f94b22bb411c8afa870318fc1c089b315df212c1d1862c93670e741c388668c7f18fc43d863d073e213231fc37d0c6b21741cc863486fb0e441ca837d0c7d0e061c983970702214a4b3caef14b608c457b495d89ce13944adc04d004f01440b94025806a038200ec025004e007401089b2804f00944b3802712b5009600f80250056257259ac17f05ed) (q (ReplayFast.packedGroup 6 0x88a5f9c07303d12fc618485790a4a01820c4c52103112fbe174853f0305214e11c81828a431484030462f8c5e0df442983830c652fb617882f317d701540d44be9899a10ca5f3c3e100960c6a114c2ef05e2032c1144be185de0bcc5f04be585de0bcc0f14be381ae2eac2504bd197a2060a012c141004919e633d8679056e1a125f0c07303c12f7605c8bd497b30c8422a846897ab00ac5e9cb3d03052f46250853d0a852f2637082750f8916ae1e883cb0b5629ea5e2cafb0ac12eee27384f301fe12fa5dcc2f105e601240d0481d903a1f0415b87b6903b0af4164881c9723141c2a6c17b0a990a4e00c8ba705252e16030852103052e0609184c907f52dae284856092bb138c4ae8212816705f41c680b28ac305f41cf844c843b12b4071821c8aab15542b04b3995a60c8c5664abd83722932542c985156206f451e40c981da0f9a062c0c9018a05ca4e4c14d170604540f3480b8836107420a86b090130bbc08b8172900b045c15547ff890202a41bb47f983de23422ebca3f139207bc542425581c609522b3c1d10566130c08885d7052a157e2af856685f30b7417c47f182fe175a317c37f07320e443174551822e2e1a29cc4c30aa113660ba852b0a7213623f4c08502ea0e643edcbcd0f972bec05747b3822e1eca3dec0a5033e084a058c17d177602c23c8c03d0331175624085d48b1316242d1474d842e2d72341c0bf044118865d382128bab02a4109455183a2080c2a8829484ab12b412a45d386ea2e042d640cf893a033c5164587978a161a2a8c55f0aa10a4e0ed8210821b043414945ad815216b229bc5170ae5009e31087db004d04a629b81288b5f05fc2ea459b8b1e16822c6c58d0b3d122e37a81290a7215aa059c09d015d022e23f850d0921009e013808b0e9a1f2c310848b15720b2c34182b30f7a045c166880b170a02cc0398091003600c401a8a47131a2b1c5068adf15c20cbc0de818307aa14b65de830a8167009c3a6859b13a1022e310852d100a02cc3f4808b011a02045ee80270b5e1fe456e40b3900a009c2458ab90f96174c3c880b30f7a0adc405846f10121fa43fc802715ba2ddc214859d0ffe160c261811116fe0fcc3f8833706e9174e5ee8b7908da2022296c6830f9618845ee802709162ae416782b510161ef455e80810ba61e440ec8b8502ca084423a847f090220243f88507013a14b22e9c6210d061f2c245802715720b3c4058abd01022f642e94abd804e1a0c5dc89d0915303ac1f347b383b22e12375c113022a006228fc5050a3e095a2c2c58d0b090be608b8b8484c703740a5420189fa0b345e4415593a6272c1a689ce816707640ff402797a6122c40283ad0f961bac013874d0fd202cc0aa880b0ff2143424587cb157a0acc3de84c709ad062e03981e482ab106c1668abc816718843a680b309161f2c2848bdd080204cc12b85d50b460acc16685290f7a202c0578bd105de131c5c3850d170a026404e879100e62ce43f8847f0122110c27c801104c60892059c48b0f9614245ee88a9114e272417c82b310161ef42868117098e2e1c10a87e917c6100412b85a10b46155429480af17a202640aa8791167211fc0c784f9094e098c0c587b2804f1bac402848b17a60eb43e585090c422f74100808d01161fa42d78b6b1232246c12b856d0b4609b429480af01662f4404c80570f222ce40138b9096d7106c5ea45af8f9614242008133027a095c2d18529015e2f4404c809d0f221fc417984430b5d0806375880509162f4c1d689c90fd22f8c1008be50f211bae31086eb17c10be628482f88dd702042458bd3075a1f2c402862117ba1fa4375879108fe2f9c4b38b6b0f7a2f5420d82b715792f9e40287cb080217545f2cbd509161f2c26682b70f7a045c0ec82ab099210aa375c3ad17aa122c0408bd304021fa440287cb08362af415b87bd03022e0a100c3ad17aa18845ee809b100a122c5e987cb0a12100412b85a30a5202c402b859d16da15b413685d5099a0adc3de81170856132415581cf040207340d986ea86c70ce423d836297c71fe44e94be18b361d3217ccb3505f11fe620a87f897bf29441bc4bdd82f61f2a5edcbdb06b20d445624bdb95960d3c56c4b798a0a2de42264bd98f96141c0ba809b08f214b25ebc5290b46111a5e9c7e90d06201420e8621010a05d41d687cb0a12095c2d1852917a21e4423f8bd297ab11bc4054bd382ea142412b85a30a522f443c885d5015e0b2c15a80990e9a2dac3de4bd1813602ba5e7c5570b4a111a5e6c41f09f6095a5e5c17f0a1211322adc4410ab52f260bd80870a992f1e06f80dd00312f162c783649787079c10647db8fb61fa25e0c1290a6e167c2234bbf83062ef62a3857897772bec226452781360744057820316da149a5d0c16b020d2dfe261833907e52dd604f833c96df13241ff454d8dea15340574b6788f22d9a5b5c1d904212d9e5ac85bd090d1f6e1ca87da8917122c40282af0f962d06284817f16812d8e02481a489b32d9c094448b8fd21f6c1ca862087fb04641fe4485891613642424b5982ee29525a0c5d7166b15ac2d2844c94ab141c37a454d8a5615aa0fac6f503ea15342b445d78a121bd22eac5090dea2d8412b45d388de20222e8c5930911173e565835513a5173603a80948b8b04a45b582568b8311dc188833c8b7b) (ReplayFast.packedGroup 6 0xe741c8863c8943128432183930c7512861d0839510f5127e0df8abc864f15b424f84a106520c9a24fc56d093e26a419289aa8adb1634250856d064d163624f89a68adb12841988b1a864f0c9c59244a1865a1282292c0b703a91286197832316610c9e19883271639127e24f89b1064226b224fc32b063e26ba22ec2ed035e224a22dc07f08520d1222ac09b07461f2c5bb44538a1215b2227c07d07f20d12217c07303cd0f0621c858d088d0c76015824f11590c4e127823b11ad0c2e0fd809083ab00ac59f818283831ab4357415797921ec205ac90d019a0f545c58b9880c7018c22084431185018e45d8b8b11de02d44488021037a228445c8063049e0f345e940d385ba135a05ac6b1121d018e220843f016a02e41e088ee80c3091c601403b879a128201cc45708aa00e444886b111b2115c22a80391122075447b88cb046e090c01d81c111d100e622e88df08aa115c45d88bf065e008c0ea831d08a6113c21a843f07aa08ec18585710af215d428885350a4a14f401d889711de02e418980d3076e0494085803908b6127c2668413085e22d201dc441088623c201cc06300c205d401d803902ae0d9222ec45508ae23a445d81d5048a232a0eac8bf08aa115c22e81d507aa22ea0eac45508ae22ec22e802d03aa232a18ec4410886223418e888a83ab113c0ea445d91be23aa0eac1d5175a0c2c22d8bbe83ab113c22c845d17a107060e0804903a923c6493831d11e123be220844311f20c744a448eb88ae115447484e509e2301445d489d839a069a448c4410886227418e889091d311042218933063a23ca290c0210a4123860178bf691bf03fc45c48cb8882110c46543f187860d341f848dd807a2e1229bc53708d1236645088b8874f0e9c49f48d5874e254a225c32f0895233e184889f865e0c8419589470d62227a465c45708aa230e467831d11c1011e0bf8509008e0baa058c38d013a02c245fc4410886115c22a88f5063a24ea45dc441088623f418e89509143139427888a0916b1104221845708aa23ec18e894a916310fc207841910e902fe05f8226915b124c4068b42914b110c1d448a3973612e20abc58f02ad228607f84bf17391ac622084430d61225e220843f16e120365d584a28ba30bac2e885688183110421f80c107751ee626a8b4e8f6f093c0c14787887e110c19f4753887e135421546b180960c5a356c6b1080e1ab233bc4c902460aaa0aacbdb02a915de4da8a0b069e281a2a5c0550635122e2868b5288cf0a141354187816e125411d80d716e6061a21ec53708cd0fc61f7886881eb040c07a817285fb10ac08c8432843710ac219811907fd07de004806083af0b7411341d584b6069a0e9c455065211a20cbc54b07e1065612d8224819312c4064418d805e063204ac03501c2005c04a400b8016242a0c9c017012101ae24a81830436154c29f400b80d623445fa800b1146064c5fa88ab032a229405b8237005e0bf417682f105e61ec43c68191030615dc29f4195816e08dc0c982ed05de0bc417987b10f76065c3c6419387aa22ba005c00b116e0f54490415f82ee122a005c00b11fe07dc5f0400b920622dc33b8921016e00bc17e82ed030a0bbc179849503ae10f40c181eb02be064c0ca81910f2a074c0ea800a83af02dc59e419783ae065a33bc239046e232a0cbc02f05fa06140c8819717dd057e17782f105e620343c981d10ea501ae48488d117ea057c0b387b7115a22ac4518147005e08c43dc818d0a7e1514299806a8aef0bb40c282ef05e622c2035c0b705fa19dc44b88a100d60a4445a88a480d70bf4176818505de0bcc3c3819705d201ac2bb48b585da061417782f3056a1e24458c19705d201ac0f448a1816e034244bc2ef0e721cec15a86568f7307ac0f68be511491ede4688bf512160bbc3db8897117608c43dd82910f71225e01782ef04921eec3e282b3056a06342a2853301b51ede3db88bb07aa24a23dbc7b70f720f5444b481b856e1cea3dcc81b11691ede118829105de1ee418287b68f570b3c3ad467785de0bc43d587ad056a19da44dc367075122660098090912f206c480488f8022005c047481b85de0bcc5f947d588aa119a2bbc2ef05e615da2d5c183177a0c222bbc1e903fd0bb617688ee89cf09d440d42ed97f20bb446e8bed11be23a41908bf511aa23ac2bb8027096a236407f84e68aef2fd446a88eb17da237c47483211776139e3ea88b085db2fe45f684e709e616ac4a68939129e0bf4017888f097e2ffc44d81bd030615142bb82ed07aa03fc461488f97da2fd44928027096a24c45ff80ff1136230c19787d48b5722642d5891c8fab0f544fe45ab8642225c5ff88a109661ebc0de85aa8f5f00bc5ec81828b570bc41f480ff0f821ebc3eb87d50fa6223c25680e30b552286190802f05e20a340d581830a8a148c2bb830b16aa22841ea8bfc912f0c8401784e709e612fc01388bf112e00fc6004897914212d444b48bf805e2ee40d581830a8a15dc185892d126a0f5407e88be925b009c25a89209133139c279894112862fec44c8bff125a301625f8c03896a009a600c1bd17092ff607f888e97f706f40108329007e2e125fcc8d117f22fec11b822d17f92ffe0e08bb897fb232c07f893497f72fd44944bf997ea08e44814bd98a82145c5ec4bf78a5a060a5fac2ef05e2))) (q (q (ReplayFast.packedGroup 6 0xffa320c12316dd16162c2892d1101161624b85848b6f11f42db459b83fa166a311c07d068917361ca864086fb0df4311459b806a166a03ac06f00ea16da2cdc13f0b990d9647e859b06c9188e311862f10960e34423495b85e212bc27c490f80fe0d1218cc0550631064e008819290af256c0d445c1810e243a24cc5c1125a1f4c24c8856925b125c4964a7790e21f8424c886e91d307f44744a7382f60b3437a4a6d851215ba0cdc4af03351136282817d07461132507c2fb092a20324c8ca0f132206ec0da8a2e893b126c24e4823903a208a240c54b0426120418a4a5d81be03741798ba702e604545e34a5580322e9c0248212893b009c392849d0e6528d622f86e8946705ec4214a3182f61bd2411c8350562208a244c4ff0911041e0748106903f207c518874305621d62518c2c505661eea40fc761103e1f12508ca110e7a1d74164876c942328443e082cd0fb9284616282d3106927f64fe8acb15d20f54508438f871e2e42507cab1141e28f2514c503107b05fc41e40db8a1e124206ac3cb17b9000e06d800301a906361ea818c93ab27540f78a8e8acf05fc2b348f988f62dd2258c4b111f1154616e8550944f2ac45528321154d288e2b78816932329cc0d68a4c902f264440b82790502203a40bc81704ea20ca507c1b114d9282e1a9834915891c3e387870d072e1c1a4d6c04b0631220e208841d1105171e0f78a928b5700bc2d544a5805a0f542e384a48b3326b42cc8b9686b30d5c1ac8ac693fb27f450a83cf140d27f61e983d1159d26c613b86f293231bec38882770de114b629682ea930b26c44c2497d8eba114c3b549658df6114c386495f92ca06d44af49758df61b04165864a908714b452a45bd95622a9419789848a5b16f4421418d831a00bc296496f81720f2c53f496b93fa25f44ba896b036a25ba4bec991037606b44be49919322266a4fec9b1037e06cc0dc8a34936326c451881b714b926c60de81af14ed26460d8897892ef1254251443b887626444bb896c887726c421d8a2e936306f40d78a72935f26440dd896c935b2e5c1e683d5159125de0de81b112ed26ae24984a286ff1c241bf870c935305e45e0498b9316263456f832f158d262e4c5832b066226224c5c991065a2b324bdc97b1322262c190898892f72ce4194832f158522a645483ea92e726644d4897b12e526a60d981b9146526665818a75036e26624bdc1ad12f5269e57e8999065e2c0a4d0c9a7134a267419589a0934f269c198832f1619269e587832d1625065e05c8196930300b41ea8bac864b0f345ee431f93020c94566831f15a526065638ad106422b7a418c831130220ec1ce882893030e5c1c9882e92bb102443449339266041a244c45f0911254e51483c914450bae28382ea92a3275425a89d69087141c24345998b32283a192c32506562b0a41ecb3516bd20c641e88310722210a49acb9f126a2e1a1aec35d129f16042cf494d80ce0732315c41b04ad0cf60be80850679184e31582d50c250aee15d82bd0d25252e018808e92930924513492582fa2492316c1cd038a01940d440cb81960efa311c62f06fa18b22f5c5eb05920b3c2f045eb8bd60b1c311494780f607a24a1c50305ed2506204883891f700845ab468b85620b1c164868a8e2b109c20988748bef01c403781728b8b1c542e285f689ef13dc27a8207041223ea49dc4f709ea078c4308b4c8b8b0dfc2fa4299818e0a64110443780f605ca085c409021610da19ec41d0b8908760c8821c86230e14188844d0b122dd204fc09f070a0cf249cc17d071a113219cc74106721d1a49ac11f03c924ce07583ea92630b5432e43df898604441ef40ab815605ca24dc49b09321c9a3bbc415082e1dda430c07703c91706430885909361f722c2c49b0fd50d8e2e0858506c50cf6071833c925b127401349298932125c370433d862212b419e435f860a0d7a30cc6170c320dfc30e492788fa0ea2492c5010899243e042865e8e2b0e6438a490d81c60f722c3c5010e610cf62c3833c876b107c16783b49203041425f48df84ee237a47ec505089923ee14e8172861b00bc186477f8efe106c3b848f981da09aa47bc02f030523d6010802f13011b0e04286c2841b0c64052820c91e7048c15648f180aa069214ec165053a0832477c05307ca0c6a14ec29d00f62f0a475c29d03cd228e28088a28b6705fc2d943b594f62d841da45b38a122cd41da405f8b66017a3bec7430efe12643be48e9828a024a451c8a30899066e0cd846691bf12ac25c45b98b9616e240dc81b0eb7237c16482b10eb5237e3aa82bd0ec902560a080948f0b127424d87849197030c112481b8e9e206c39c46cb8062024221ec6cb0d720b2435f4309887a0c22461c70505ae192245fc6cb0c8a0b3c35f48bb8026079245ac20703c50f0620183c080d708e403548b18a0e2d9a067c425019d11560be845489170bbc24548ad814a25721b1c09f06c517060888b7e870f0e1c2e048a185962d62448c02116a1223621188b088cf03a423347b385b61eca445c17917990ed628483b48f9707ec0c547b1887e2bc218ec3cd06391c5638a838d0e2d1ac61fa83448d5b02ec070463d83b219da31bc07300de08422c6c11907f515b60b1815b0291013e027817286fb0df42b6863b0712219a2b6c39f070a18da250c4a1073e) (ReplayFast.packedGroup 6 0xaa615488ed048e22ca154c243048a233214ac02d01b22df4183423b847225da10bc493092a239c44b88d6839f08ec50741718362234a0b6c8f7177a0c320b4c28109cd058620b84030f0104462d1852914f5030620080c109da139426b8160818303040b482af022203041d384f502e210fc46a8341071605fc23781f9127a08440b684090d4e11dc421416d90ee1a8c45887a082d30b7c0b04111874e044421f887508860cfc1f7891682230e9c41d83a7112e05a441387e5088221cc173816d0562085c43e84a90a0604442b283f105ed044621f88750222130c221886702e210d42ac84dd052a11dc23d81cf10f616d43d14217912e05b41d38169104e1f9420084ed09ca085c43f84d7074e03043f2889702d2209c0b6821710fe0b7c2054217887e21d42208873042e2e9440c4169818213b40b482a905b60b641a0416d874e05b4278826d04d2206413787e487df0fbc48943f182f618ea1c5c9410d1d030644c80c084b3110c1be83a911c908de009806882c30e9c21f823710ea21fc206886a818305841d3844301820e2c201877110da218c3f08259106e11dc162859487170e9c21f877310d21f8c41c82c5074e10fc221840310ee219441c838b1681030621f8875088221cc0608a9310d508de11b8417080621e211bc871080e21a20b0c40102c205a411b814908150d061d3843f068221fc43a84130d490d0618986ab080e1a8a189c409083e21e211bc43f08860d041d3840109da1394220847309ae0abc189823716e20fc445e87df12aa093c47148bd92b2093c47347df87de0f1c43443f1887e231446483f1118108de11b88cd116608e445e431388861f9c3f287df12ba1f0c23b8594846f0c4c495823711d925763f3838b0fbd24f61c586a7081221da205c3a7087e102c49e841912b924f635184030d3d23561d3843f0886219443384090d390e9e3c38899088623541a4834d074d235644c8443127a0d4c46a489989ea13944528490911b00f401f80628f3b003444c440b887e1e7435786a508161aca3cec43f111a1e74435490d895a24324fcc1510c811f6e04187da93c30e6420d85ae8a431484448452d95362b8411c8a4688f311e429649c1956628f411c8a94933b107452b4053942a280411c89ec809f014c02744d9810a13622a6c0830a9924ee375814880ff01fc0f248df85662d02441ca670476294a42dc0a7003120b616585ae861723c41ba831880e701cc18540018002002406b43b781720eda40ac4ef09c612fa21bc4371475203e08289908d1313ac248416782ce1a22119c2af046504860bf812089ef13dc49d445d88ba23423cec42311051e5e28188de8a73044429c454f938207b44db420388f21414101854f090d193e158826f14ed0a4654d82911515141e23185068b8f0e7c514459582fe210a2abc5c713c10f761cb841d0b5d0966431838b10d9087612c8b6a83230f842a540cf819e02a405380a307d217441bd836b0c4e0a2414581a1178e0a2c144826d0322193c3e0882b10521bec312882d0f2e203c20a817d179e08720c8c7d710aa1c3440a885b0f3a038c0c884ad043a27e42ab83af0b2a0f72327c15d02ca16cc22982af0802052a313c10512f5132e2658a0b15b20d1c56544cb95ae2b741a68ac6876b0b2435540cf88fa143c0b784430c9e0ed426380ce876b11f4287816f0886193c23583b50995103e20784250832221a1dac99d019f11f428780a90512029c14581a104da12441b5810501fe10ec4bd84330c960ed438980cf0db505d60bc817702ea189a4cec47d0a1e05bc22184c50c9f12ec27c45d188fa036a1dac7230c9e1bfc1da87268a0f141c2e84323864626741948b0e86470c8c19089a4813f11ec04f483d8a1220f2549c3b1122d2a0e28784be8f5f291c3d78ac6950313ac26b425995f6096253fc02317e129ee0be80ae895712ac13b84b6890f0e8c2434a738642281a536ca83147a07bc4e3493989f629cc5b08938862311ec188421d84e2087252bc08508a9057e041815e8d1305a427c410b89f6042a1afc08706bd08c63448230943f09840d349c5950227140f78a3a878305f41e04a1988fa0dc250bc0a91675157e2af8b5c8c0f181c38b49f5902617524f7c6bf0d9209f435c47ad830220223a6c4250d491c3e5828a69047a2c5211ac4a10e1d08ce119824b046108ce11989f5046a27ba119c233049a295a38fc1f905c91a2e16c8bae8c0f19341da871a866b0c1419a4589876a1772055c5f701550bce40183990c3d01f617980a100fa05ca1c1c3830e3d00a6014855588ae0c22270c4e109de1242109c1e703c601dc1094387813a0e1c2c4844c8a6f07ec217444b84f21eb2001cbb300050af655082371429095619785370895085e15e82170e9a155412a45c18b82181a344c2390496093c50b4231846208dc1248af48463287c1188a188cf312bc53642bb8cf21a2c15d868894ef085c576458b858e009a070c49301722f8a05dc0bb01c203c45da43d988920f642c5859e871f02741c7433d87320cf221bc23b149d07860f08077086d24a649486ec8b0b161453b426b89de2d8c13543e789d20f9a356c0330d5a04bc5a448818d3e21c420f886a85d723c40548318824311345b082ea823b048408e485d8246132415448478c660e6c42e411d823a00621ffc16506da)) (q (ReplayFast.packedGroup 6 0x14a0c6cac7148e2b840c68a0c8de303140d345178a2e28fa35aca0d049e2b8215ec7e70c2e0e8c3f24053857a014a348c69100fd0d464e88ad706a22b72357c41d0d3517de2fb875c869f26dc520834f14891ab64fa87fe8d231ffc05e44198832105c34d468182ca0842304cab314060f5455245e58f7a0a4a2a6c2fb1475140e55489c7069e2a920adc15b028d0b2e165854c842f060410b434986f60d2227cc4f90bc90bee01682fa8627107418944ab8a0612aa0e7c3d5039d06b60d6890481c30f3407044878a0a121a0afc2cb02bd13964f689ff03de26d2211c5c50e2d0d2e3ba86090ebe1dbc1c6883c868f16d421186ae84f30d1c1a58ad7069e27420b4c169102209e44204237959e29041278a06843b0e7c10e400f801e08da1e8c6ad0d220b24167868086b70d6c4a7825686930d2427243c7878e0f4459546918f8e0b5434846ad8d6e211416388068d57108c35b84210d5d1a8e39289b10dfd1a5e0638006835b0bb40d688d086ab2aac5528355138d108e2118427110911ee599847b16520bda2dac80b0b691a4e33e87c1059e1f722dac881082e106435544e58b6a2c7c27246078e9e181c39d42bd819a0af22f2c5e512621d92344c27f05021d8a342c051034919ee2dd877a85370a6c11343f787ee10aa338c06303cd18ee1618754850309ec14080268c5f0ad43d54607859e195a2fbc76d059e197a2f2c2c9058e19c22ebc5d70bca29940dc89a48bcb06ec0df89708baf2be452c81bd132916ee3bb877e8b6b2c8c58f89e48b47298c4d181bd162d0aae27c867b059a1a1208dc2ab02360894153411d823a188a1abc41f0d2d0d261ab834906a6278a2cac837168221aa001c003150915ee23f8b628af3275c2baca4f03de2a422b9c6070df9049e4e88ac715c2283454d812715b915c60828a6c84e70bbc003404f84e6013a2a7c9cb148207bc543432d88061ad2195c9a706560cc41968afe8657265c195899a836300bc22b81b10611150637d8b410e1914ee37d883d0e1914d636d86fb04de1bc204fc6e30daa1b34373809f0dbd112e00981a0886b1cbc5a08704853f000421a800681db0bc4076829f1695013e02780270502112a15fcabf130e0cbc55a42bb857e0aea16bca3f157e06f44c342bf85960b5c15f88208a53242c449832f1239145e502824f158114565268a43064229021b0c2d706c1144e52381ed151513e616282d105a61a4a27ac5d70a9e07cc0f88a3689db07ac5f284ec89e3284c5398a0889db23fc3fc88a6868f0d2c1aa8347139d139e01689ec80f701ec47544b989fe12e2272c34713cd137e26488f289bb137c34444d780020c6a107c20f042201340d3400d80260032261c50b01890f461e882f688f70bdc1ea8b32801b003423d4045808a0ef2109c213041d12ee03d81e6895313442698038894b12ec25e80388947203406c449f8112021c2f2448b81061a3221fc0f101f2001a191c323087e2c2a23dc01514a911de0b2815d0295110e27484df097d10de22184370d19110e16682cb0d3502d605a8b5b0855110646182cb059a194a21fcb11065e267a124c249162910de16b8834886b0f9418b440b850a2faa1fdc17301210fc608080f3000d0fbe3758006857b0af421b43cb8486091c52743b98486291a1d3c11d07f50e9652389d103e62ae215ec24f05790e1601587b68603290c54481ef139909261278a1a81ef1cf43a483850e8103be124824b1429010e01a80ef01ee05cc180808f0256010a1a5c9cb158e0d2c562438b863e26b44c5436185961f321a0c39f10790c360ae8ba0860f0bc40748006846308c444189f0860305cc01a8bc7011d0146028804d000d0bfe19781bd11c10a7e14f800685f70f545d982fa85ef0bdc17f8a2b079e288217fc3c3078a289217bc95314590a5603d8006831b093c0c64277949e2bac0de8992809f09cc36a802704ee1b62000c001009d01f6000807c81570004055425980021eb205dc001017503d600080f483c300040f0423d80021ab210bc00114b905ce00085f682e3000442b410b800216ea062c00112b503060008b48816b0004245406380022022022c0010189010e00080448083000429d4039800213e2003c00102e5000e24f89ae800323643c389130002247c12c81711112000c1bd830d005a247c17b88cf0ae614542ba853d0ae215ec289803904b2030411e8063016a0d8447682ff042e001c0048043008226042518301052a118408583a48003000c1bd830d005a247c17b88cf0af214d42b8851300720964060823d0362018c05a836100020bfa17bc003088618ba12cc25911a50306060830c84b3000c18682590656247a12cc443087e0cfc11e830d000623842d583d5068e2552001c30d0006030648f88a5113d000e22083eb061a0bdc07e8003075e03041e588a504b1000e17b80fd0966110421f83b90005030645288c680070c3411e80c1123610fc4ac88c9094a00b41ea84cd060e000a186c2f7128a0414497823d09ca13c4602891e860f049421642f7912a0bdc11e891f111a229449f88e5005e0cbc60042f786f613d4272844309220e02173c5410a2e1f52154c021035e237212cc23d118e255c5d8893e847b08f407f82591246093c45c423d920e030448d843f055208f447682410f72236a11ec245047a24dc06087531235) (ReplayFast.packedGroup 6 0xaa43fa42c58e521024396414d8dd6053215cc2c505720b4c41044b98cba19ac33681210bbd0c56042860a83c724d40f141f18a262ae20f6c1f103da155a148c20910c1093631186bd068907ce05f86ef01d209620f6c1f303da270a0f8c9b9147207c4530424b85222ae2020c18f05da010211bc3150f1208dc3e3424184961c3c120824514c1092e387824b14b508fe12684b9142a08fc56044b98482091c502424d95462acc1268a028187030c11044118e2a10420b7c15d02dd12de50e8a63049e2c62250c4d90ad5127604b876e863b0c7456d44859026285c0d143d187a20c22211c37511e2108a240c9f7049e28ba195c4a106550a4e0ce829287430e8430f839f10050e861d0839d0c390636082818c88f32fac106c5ad0419029624080a501520c5a0c6c18d088b0eb44c5420d86320832208c87f0822221a20fc9f904450e6e0de8a46872f1ccc396841f0ca10cae195863507360e5c31941118222111222fc501096d10f638c899d0da50f160a68b83128d0d4e3ee87cf084e19f217dcac9159e0f1456542f38b5a243c50b423796f21f220f5ca41159a06f44c4418d83d609b41d680ff031a0bec19582f306a608da205c40b038d0ac63c682b10f29108e1b980a7034909565638adf131a0954538435986b2173c56e435986b2272c1a989d086cf16cc41541a1831e06841768366880f291c56f81bd13190d9e3bf857e86a3292c57381bd131d0a8e03c834284bb117c24285b90971059e12e825f0546059c00343478146216a195c4a115de2132191c4e315010c5641e880308f21e3a17dc7d90c2a0e6c3e742f38d3620c402388468547001c1518776857b2d142c642a98ff6101c3f942818806105c400427f90e220dc15b882484931adc20686b283970d1c44040c7818e08920e4c1c90579067e0cf824883931cbc179419f86a229a412689f2826b067c09a41b18d1227ba09ac0e9042e2e22099cbc71711046e09a83fa815704f409980aa805311ac236811b05c200a433c81b10236088c0e4896b0c7e072c29a85ef072a1b720e5c96b0c7e193c36b86d911be1b9a08dc46d05de046c23582e50302045c0e581b1005219e44b5853507d209fa08dc46b00520fa40d886790886046c4b581c90a6a108c19189a1062a0dac1404273814a2f1a0d8c1cb03620dec21e41b1865626142f9870d0a760e64383402988da00a2072c49d1252009a014c46b005206040d880e512d607242de8273025a013c17884b104ff135c4bd427388460afa072c0290302041c13980e48363120c154896b03921264389870b04fe2c045848a79160e297c21081b0813b1da441588490c62216404e8850855300a417d814312d60724211898714de1dcc1548a3e85f700a40c0810706ce0396072837b0bd503960148b8901ca06040838125044a0bea0b4c1690d4505be0b2816f09ad00a6235802886cf072c40b42738396013a009c01303cd00a623680291316072c2fd83a912f60d9c4b58273036710cc0aa402980520dec0d981cb0ef506ce2fd849f036500a60e585fb09c2288c01445f58bea02b41cf871684e71bf438b871b0bea19341cf8272891705f43ed4405891616bc20245ff8b6a1d3443f45fb88da024a2fbc6fb0e261c342f986c112721c222f1c077087d17063cb865885f70cac5018aa515660bec54a43d187a20e7c2f1429580ee0a5203fc4df00fe190224fc49f0ecd10de21b85f6893f127c2e045eb839610f64c285ea8847108c21e448b891618922f8c85d08551776363883d0d7d0d562ee864d010617d217fc98d148e2b7c17f8ac6805326140e58355005117ae2de853a8b1317c42fd85890bfd178e2f586130bc50c2634b8692815b0e541c885fa8053120c34f85f50d8a0c240568997005225e2184c96113b2008c18489bc8d8b266c05689de8d7b01e4003430988ae277c18489d88847108c38282c50dd91a7e4cc8b0315fa29d401489da8cef19dc19f45e98d8a1c9c37f87230bf224e438e442385a60b3436c43838706108a047c173011d179623f85e48b8b11fc310427f84fe1bec36d827d0e210e0e2e283830bf5022634f8089010e17a234fc69f010618e204ec09d0401193e35f86bb0d72193c35e46f38de61bfc13786e08ef725d42a042818636120445d427f850220cc13f87c08d130a04344873a8ee726cc3b9877b1581169e04d85a68373291c4c681b91555177604480870bb91e1e38387818be60e6438644058c66020c34c41b3880a257c0df81b3137d10164ef8961036e26f212bc40504ad092e1258af684ab115c12a477f825a0142117c22f14751dee1228a3e8eef030c113477393662a8a397c39b072e1872207c72d074617f2196c40f082e0cb234bc697106a0b54346469b9096011c414469785920b1c34d43b5903a208c3ee435184962522124c24914c10d261a4835084670ed43e1867f059e1faa118c23304610ed61da883f05aa1a3a1dac2c70769056e0b1815a88f71cbc4f640c381861a5a1e3ca05156a2b0417d8a9685ef11ec17b83d3078d1dbe36c883d0dcd1db63eb883d0f8109ce1678b40818f031c061827304451d8e1e58a3d1406093c5594461804e1d7c36d84610fb11d7e2328a348ebb142c25f47558bde1ba41d186e68ea70eec2cc43cb879627b41228a148e5f093452743b987722832392c599172a)))) (q (q (ReplayFast.packedGroup 6 0x66064818100b60114055809d085613243ff80c70cf20a240748107018a006413540c785de03240c0805b008a02ac04e842b09921ffc1f480110c82031c465822506de12945c4862d09f1027608b82dd08520be40a38b65013902ae1f48117030202aa064c18107d2016c0228011022e0bbc0a4814b17020b7426b8b65143211ca055c2ef09ad004608b8b950aa202ac00883bc81572e5417783f708560fd415684d7013b0dc41488372808b016c1f48181013a2e540558045082d02ae5ca8117029200443ce83bb062e132426f869107f9011602d809d008a05ac1f48b950aa20df408b82ef051e060425983f7055a13dc252802c808b0fa41778181008902761be811705de0604259809d01ea0a7c188409d86fa016c1f4811705de06040b580ab05ba03240a4879d07f60c5c018832705ee0272064c05b01560b7421582a30c8102ae0b5811705de06040a58147017a04f40558641006210ac18684c705f20824252405b87d2045c0c082d90d16052c20b8b9500b602f4320842b05f21ecc3e5405b83020b6453e868b011a2bcc12c83e9022e052c20b8b9505de12cc064805b085613241ff84a508da0cac188405b88522d9402d40c989d60dbc238821a805b28345558ae1158e0f54123802d030e038454d8b9515b5016e0b7837080b31b9c3708059004e03241d783e90dc60ec437287b100b5032602c80270dba17bc1ca817d0652111c2d0858f019203441f486e281a30f6c4868b95174a1b52064c6dd0dc20c142f7839502fa0ca422385a100b2009c2c783e90dc6243436a8289095e2c8454183ac80b7016401386dd065217bc36e86e1075e0fa437183b10dca1bb427d8305072a0d6c19b8641056d016619986e10dba17bc1ca817d0652111c2cf85810ebe0164138839508de0d7c35c405989661b7437083050bde0e540be8329088e16842c8818107ae0ebc48580590dca04643d88b27165e0fac1d480eb0ab60da41b583e70435016636e85ef072a05f419484470b421644370830507ae0ebc28083d90172172c2be8181024a176c2ec83b107661b8c02c8335061e032436c84ab0da90166066845909660e540be84470b3a160c2d085cb00ae016402d893301a209b4297845f08a20ba426d833b021e0fca199c4b30dba1b8418285ef072a1b9c0be8329088e16742c185a10b2215f42018333061e0f7c1f588a90192129c02788a287bf1b841d783d704e210a437280cb07be154436b44038dba0ca4370830516590ca620a86e08077124c01d41218242179a173c63110920e6442a40ab8f3a02ac049408f81f203c404741bd837a224419482e6878712bc3ae42d587860b5416786d88787191c164864881df145c077847a82af055c37943938c720e7c43541af807a06bc0c44011802200540c9893a865b27f420643158fee14e43dd42fb85f60f0c196421f81ba0d1a101c3150ee1059e4ee89eb048a26ea08fc1d1040501260b380c68033019c024818f05da087c00c8347023e0fc2188c31315560ee426c40b18cd6161c05882ab093502c6058846b0cd902c6058866f0906197425c827d0cad02c62ef817d11fa16a42b1865d0b3a160c0588659090612e413786568163141405885df0cba0aac51840b18162130c26384c50cca196c334840308721632102c495016e128a058c66b091219b423f865508fa198c2ef8393062219bc32f847509de14042b080b10b42167402e85cb16da1574322820511f2063c194865d08ce1702244c393062219bc32f8475091216fc2d285df089a19aa1c9c3930cbd0c4632f8311072712fc331847d0cda0e4c33044bf8712177a188c66b062212fc336846b0a46199225fc4e309de12fc2ef817d0cbe11d4136828b0cba141c32243118bbe05f423a83110a3e19b2188c3110a121972188c5df08fa198c23f865502fa197c188858d87d2199a2c3c66b0cc20e642ef44ff89fe14142c344ff8e5613fc396425f8072097c1114189804206222abcaf30aad15fe06f80dd00321bac2f1455783ce07945d3825889f3004400a806889772a7c4c181bd1475112e179844b06890c0e0288a1e832f0c0c0cb449b8cd62d0432e446989f2281a1b1c63b0ec9017e02f8468856f0aa415b8362882f15442f84161882e19ec0b08774882f105c33d4497897613d2162c2c50ca109c624d84970dd9055e0ab827b04e220421b3c36710a9153649687850e9d14ee02a80188a6b1b645c986e68a4b19f439e87c10fae2e8c3e945238b6a105c3ba4521896219e41f5451384f609c43a844f994260cbc4b442ab89f20aac303409f813e1b6a1b1c6d90b5e1b9a07bc0f706c5142e100870089c3275452644d995be1ebc568442183c613d209ec093027a0fea206c05308190d863e284530fe90aae1b082aa86c71d0439f87350e8e0d8c39c44178b7610843c1411b812600d408d440d881a2904503852515311036470840d149d0f0e1e783c315c9011e39d80470e9110464f48963037a26ea206c8e10a9a27b2189cadf148e06ec55541c1862607021adc17d06b5102606e8040865b2b8c1e48ae8856f0adc3fa880708421f9215bc2b70fc2105c3f542b7882a106c3fd42a98dae1bb415b86d883ef148c0fb428185520a04403840d0ff90c4e1898410817b02f433b42b985721d6a169c1b70a41092628589008383070419682488553) (q (ReplayFast.packedGroup 6 0x29b427084b50aea2542048c175080a20b441a86251116122c2cf8153025101a6034884a80e3217c3198699105e1dac27e82cb02a6057a037c06910be1a64212885480d310641ab8858803701c4236806900de024401a801b091a1e7406d80b5036e09b4049812503260dec07d816d032a062e02981eb02da09dc25d876d092a25ec234881307aa09445db40fb84da1dbc029829b01dd01c6236806901b612343ce828b016901be034848d08da1e7406d80b500de01c407a40b5888602d206dc2890d9502d628781cd0de200a2034c46d01b6205423f80b5050e03ec03481c681f71e740d440698f3a01a205ac50f08da036c07d847f031620542e88105016a066412d81a283332da40b681ad0332132c1bf88e903e106660b68706816b036c40a81050a1e11b407d847f031613742e88b6909660a3c0b681ad0d9e06640e886f7054e23a42658383016906660b6848315162a3c5438a6b12fe28dc47a837f03310a3e23680db08fe1e740d24271851200c4579894b04e20ea2144c06f00e208b2101c31b06da080a0f9c0df01ba154417c81f300ee155a0b9c0f302e61b2a135c2490691076e5d381db04d50a0e0338065036909c61b5804b036909ae579800683d307a43cc826d0f3618441a087a483d307a43c9879b0c221e643d2834104de1e320f4c7a50f3209ac0f487a684d709ac2578a8283d309ac30882710cea004415881e884e31e3416383dd0f3d09ae3d4879b0f4a18443cc834104fa1e3212fc051034d023e30d87f70f8a0e3c3f640098012023a12ac0090529094e004825e80930024024424d801215fa061c009018504f6004813c84930024126424780121a1211ec009095108e600484d6846b002421f422d80120fc2028c00900a1000600480008177002405d40f5801203d20f0c00903c108a6004823c82e700240b94171801205c2085c0090215080e004855a818300240604039801200e2003c009000d07a61d18b40837f1e3418a861a813f002414a81e880bb03143ae824904da0a2c07f83e900ba027c11a80ef0edd027e07781c90eda0eb456f809f1319017607f82af037e05b402e837b07021ab40d1405d84da01741b387250ed901761018463045201741d6898c845318a45a0864284070eb456f41bf846a0abc2228540818b12bc144875d018906ee33c8203174a0a2412884b307d203f45ca854b047e06ec0df40c5851220541448443018a143c239420385120f0c172801105c102c615d80b0837f2a8c5608abf156e2aec141851b0a3a16c42e481bf0076261c07e8a0483ef0eac18940b1816218bc1b141e5876a0f1a0e9c9650e261c1c20d870c836f002425241b5801206041f7418f852618820c3c307034d05b6407843a81ab00241fd4085810a192a064c00903c9027e198839a811304144c5405f8112080c0584023924e0eb2005c24f03ed0026176891d001624140da80091216020448e82ed001624140da818f05e223440e284ed004603f445b824301aa2454114890304a61b52011c90b123a0bb40b6889280170414176891d0a52224c005803d0046234416984ed010e0322011c893123a0bb40db890b031e0bc401184b3038e0a32005c2ed123a242c2948893007a061a004c00b013e23440048245115d0026176845712162fd4468800b005e060c04f853f115e22ac2a482530011008e01e802308ae0cbc02f41bf896a06fc0e94199865e06dc2aa406b892a2eda004c06b00120662112c423070107de015838517aa07dc2a240cb8852032a10cc4f30605046e04f811a84131f5c3e8838d0c29079614a81e4829b06040a641d786aa02c436185ec83870f8c05241bd85aa1c1437682c70ca506ee5518abf037628fa034c031051601a20d7c39f178a29ea0d6c43b038e1b020c3c1b714fd05be239819303ae024a006c00d00d105b619781ae828f08b4550410f821e109c20d8698821f1abc42f410d8a9e1384190830081f7124423e838a81cf2bac4eb8ad5149e264c2ba81bc81a3093c0b640c9813e002a063c61907120e7c3f740bd82ca05740a440b5812e0952021c09f008502ae0a0888f0049027e055890b013e24841e48915028200d459b409f91a224845fa890301560504485802f013e214c2a1853d17d208ea055cbf51216027c468802f1242240c48c83cf0472214c0b68543069a14f4488823b0b36133c484409f88ba03ec0d6409d81fe00a203fc4c10432043203cc2b900f21f343a782b30f7d01e6266881b05820b343da405b80b21b6a022c84f10520b243e74019822e1bbc1524011822e0bbc1f4801101ba037c21f83470032050c20b80bd172a190421582f90afe013433c82248033004406e811705de10fc06f834706fa0ea45d380ff01e203f41f481810032046c4b382af05ba011433c8ba500a22e545e3807906920bec2ca404588e605c401440198022037408b82ef087e037c1a3837d07522e9c07f80fd07d2060416c8b83008219e416c822512e608ac0e1809e8023045c1778011075a0ea400c80cf01e900660c082ef022e00441d683a90a1e11f400c83f10152028c1b480450d96052405a84af03ca0be4215841f09bd0116008802d88da0eb200cc011075a00a45c480e70302041c44e401187d2060402d80450022032400c8551085601fc05287fe80330fa414784b3003212f4287832b0059) (ReplayFast.packedGroup 6 0x8a40b581e109ea087c07b4047817e1bbc17c80ed096201341264017806210a4200801d002a11ac26a823f0392011c2cc80cb077e15440f1801703260d141d68194808f1fdc0f487e10e86186c3fa808708a900c62358047002a00743b1805d13fa00c42cb87b10e861fcc40f81be8063011c00a8763000a06ac2668125065a0e841d6803080bb0be416e87cb029d011e0028015004703f40e6401d802a00140118047003a018403680dd01be17140ce805d02990186023801d000a11fc00a86370d960732023c1810046005400282df129a0c8c0c7811304c50076023801c80bb04b406e80df174e08d2023c1810046045c17c82dd03be011c0a588ad178d007600e806100460054002832300d604b406e80df174e0172035c023003a16b400a800500d601b60c081490ada0594141815880d70c8c15780810ec627f404740618302008c00a8005042608440ce816502d6028410b81330292019c06a401d8302008c00a80050a6e00744e4807b0292017606081cc808f131c06940238046022c011804706ea11c426a8429002a1334092838104822b5c02e83a5012a064c1df819880bb0ce439f40478852116c2d6833e804711ac1d6401588d6011c16e805d002a03fc26984d10046129c277825300c2014c013806b06f609b43b6825d046e1f240bd861e80d7008c27780ff00ba011c26a856d05be06040a480b30d01018626884d309de094c26a80530392049a011c047047a008c235804700ba08f423a84d5055e05d41ac815e808f017407f814f080209b4235818d075a0cac1d2804680bb11ac07f8005035601ac02e84d301de06040a5811916ca0182035c46b031a03fc26681250852064c1df83ad0656066202ec46b01fe00140d5805d13f62d94077806193fa0eb40e484cb00c10176235818d01fe1334092805c80c32b845068ac701a2291a02ec3ad02de0cac018ca9b15c228340e78ac6802b0a2c002401381be06d2002c471000a00540b5811b08e2001400a8013003600c405180a7178d00c615183a904f20d2a00dc1b1027a031428986bf04de1aea00ac005002a04ac11a4015800a03fc0098471000a005409e818101be02ec3b9401588e2004c002818101be03f405d87730e7618043a48b471079004e0028015025a08d400a82dd000a04fc0098471003a29b406e801a803b01dc0f3401b802a0b7400280bf025a050c09b801301be2e9c123826702ae013c1f483bd05f500562388005003600540b5811b09ea01dc1398860803704ac08b8496802b08d4002401381fe0016002801300620b74238818101d20742002c015000a004c0838031055e11c42bc84e109ca006c0dd80610ae1006e018810709aa13942bc825105ba007402e80530036093c2408597136e28dc4b6818508ae2924036803d032e1e4202ec03105ba0abc26681250db21b9c36b87f10aca156402e807f00d60f4c29a4015800a004c128810700620b741578471024a05b400d8015116a15e427084e509aa02d400e835107a601ac001825b097502d60dd857b08c10056083801302da006c002803108e20054257826104ca009c0c080b501670b740e84015847a00c2002c013020e00c416e8471027605140988015000a01440d2820b060d0016002847100620b74083813b028a0054098853708d608f412382190b5a0e040fb4005820e004c238803105ba051400a801b0102094415784cd024a1b6437386d702fe14243f885650ab2017403f89fd016628544f6823b0b8617242a98547000a060a059c0b70166075452740b380d600ac0fa407f9542280451d8a9d07a60e140ea854300fe146202ec2dd0dae0abc10a859716ba1ec4372401b80a6096c3b1401582da020415780150db21b9c2f786d7016605fc109846b0d9a1d5429386e8802b014c1e5859705ee1c2c2fc872306821bfa009c031055e11c400984ef002a020409d813104be05b40598763051a006c02e40b388ea1b6437385ef0fe215ac2b4852b0b2602cc24386df08fa1ba200ac47100621354009810705ba1334092815b023e2e340d388b5003a00542bc84e504420f4c02982051389047e083803105ba11c40b681810292046414c829d023d056e2b68a4b13a607bc546818109ed004e083803105ba11c42358012823f014c36c86e70dae1b942b386cc8027088c029801302da084c37385ef0dd21b5c08f86cc8027068c0d38013041d041e083805300620b742cb859908e21d842388031055e0b7410a85970f6206b4083817b036e15942ac815a836f0bd43f8827b0d8d06b6302860f0c0618342af87f082b70b743ac82af042a165c5ae87b10ef1041e01882af08e21cec30087490fe215ac2d287490e761cfc1cc8bca806311c401880ef020e04f639d86b9036209d40628736820f00c423880ef0e7618043a4817f0a122d7c2b585a5020e1d2c1d188fc820f1d2428689fb0e7e1d1c1cc8256806306dc13684710302056c0d68193085200c4027815707d21d4a018c10701d200c409e41b788e206040db815b82b613d45d781d184aa079a0dbc47101de064c0d68401085211ac0e48361077e16620d6c0ef08ee2e3c12c853708d607241d681f0808f03bc0234199948e283418e8ae0832b07b413c824b0ead05d616e832b0a5a291c05f86b482bf072430b87e714661f0a094c2e701f70e4c1c885cc816b))) (q (q (ReplayFast.packedGroup 6 0x1264073400b8922002c00c82bf08da0aaa00cc46d05c9002e1458285035603fc1368309003205442cc846d0015006e24c8ac080170b945608987140a002c51f401986120dec02980270f82185433e87cf06a602342508942802f067c24e40158b6a1aac04740138bba1b1c1cf85ec801b018c06140078302037c06e8017002a009407f8019000e004c016802f003607e40ed85e508fe003408c86230d06018401e83a9045606e402d402f800e037c06e8017004a2ea401a402d81ba037c01680df004a004c07f8007002a005c06e8181005e00dc0ed81f9040e0464002800d05e60cfc1d6832b011600fa01bc025000e00d620481ff002e06040968051030d00be00380250812006400b8181003607fc09683070341006e0fc801a804b005c06f8181004a04b4085809d0302037c01280dd005a02ea012c025003f0eb400f4025804a001c0ff80430139009606e80df004a17142ea807c804b001c0fc8019000e060400dc1fb0789006600a800701ba037c0c0812f0032076c078809e8033001c0a180dd004a07fa00ac0ff0022045c003801701be0604002810b0006039400c81dd178e014400a4019800e0b6406e81ff00320104017401595661484027400781fe005401a801701ba037c0788181025a001c5d38247002a00d400b80dd01e2060400282e1002204fc0a18037008e0af402c801b0af209240aa858480b32abc5368160806f137c03982670502013c557401581e2037406f8014806b03fc01a8017003600145518079002200dc559403581e20172017c0dd04ce02042b740138a9603ac06e80df00aa0c641a38012805b0d1c03e401f86560082004c0350011003e00f800f01fa04141f5802d07c200bc0278608805f1d8c0b48a270fa500b600e87630b3205a45018ab3154a2ac4556807f01c211944b7401f801e13e407e8105005a015c1f4801f08d60ef45c68599132217a42ea80a0803f003c27c80fd020a015c03e8b8d00d226442ea85990141003e082802d01fa1d8c00780f30202017c002805902da2d8c05583a9005e007a055c5ad015219c202fc105005a031407e8763004e036c07e81050136075c24f8465159a2bac50983d500bd00b6016846d0155016636c85ef0db6016437686dd02f613f40de8647072a1bd421384a081570cac00f40a18da21bfc39185f9043a1c2a04dc951138d020e3c3807b0be900ee39680830076194404d86f9021202ac39982c309f602842fe409b8e3202b436980ab0e6600ec32885fd01361fa2056c0ab0e6600ec1cb865103b21c0c16785fd0b5a1c841c685ae815700ec32880ab0e6202b405786c905b6103c38180b30c7a0b142c585ae816702ac39885fd007610f432840af80761944057841d0e3102be05584ff0e6200ec3288179015e16a422440af8ac6228438140ad8df21c0c01d865102120ad42fe80ab09fe00ec0508650815711bc04140a1867a1c62041c03b0ca21b2405085fd0e320e64364803b0ca21074041817901562f5c05740ab807619440a989a881430b44013403b8bfa1c0c00287330076278438c403b8e0600ec399409789f618aa04ac11d0459023e2ff81ca811b05dc0bd85e080fb0eac03e408586fa008203ec381004101de1d6802080e7270403b822f149d00fe12082a913421b6a01ec37b065628641be403b8592009a01bc54d0ef9008e0118026804300dc506803b15c22b1c523824f07aa0bfa00fc01f006e283457083d5158d007e00f80371419007e010803b131a007c01e8531148e033435a80d7016e2a6c3708151012e096c0dc403d95c2291c2a1803c80432b6c01d898d15c2124c5238021006e283435a80b9079a00fc29f85450a861444299853d076e03644d583ed024a104c266843115b900fe01b8a0d148e2b8401ec03b080e0e1201bc0ff006d00ee0828037958e00ec07e803b0626291c555898d1316073403e803d006e27441ac803f02860e940c4403f86aa021447d4037862600ec4c581cd006a0024002813f006e2ae201ecaab0626262c03e898d007a00fc538807315a101f652385ab048a2b82039c1cd102623c402a803b00e603e407480ab04f201f42278203068501ce1ac84cb006a2da403985ac80770c4c5558a0d0772291c56388f70a8614f45708adf15562b1c06684b500760f541888adb17ce0bfa045c16d044a101a040c4e9100a089a03fca3d155a0c94559407b815a1e0203bc245028d01b622088be80d7102c0e6406987d20ef2030c44b0909017608d84f4809b013435386a50d52179c02e8061033619cc5bd844c80c31a3c34386a5009a1a9c2f383a302fa1aa41f486a101c612b434a83ad16d60e1c1b2869d061e1ffc5bd867280bb1a3c326805d04f619fa02ec04d0d4e1a94090868e809b1a9434785e70d2a0e7c5a0846b0465011e5ca84b102a100de36d871305921bea019c501035d00c60468036805f031c104402b80d21a6a011c6010e921cd40be85a71249007600e84e714810076017802b140d005e07f8022802b060412a8556800b11c400a80310802007400281e90fc21d0c30d87f50f8a026c04383990a12044200ac031002e050c00a8772800b00c400b8141028610a400e8005006607cc05f40338aa210843a487470c021cfc39c874507320f02002c031002e04e40a081430852100400e8015000a011c2a881cd0066) (ReplayFast.packedGroup 5 0x1c4c383870d010e05f420d835d012d004e39e87dd0c2a08043e0401180020c7a005c3a900410006008846d0026003c00d801d09ba23bc0c8804b01fa11ac06d800b00ce040400083a704d5000617e821b0202000200ec01d0026006c0c880fd00171664005401d802609c41b5889b001e23bc2358155050610ca00dc013001e00140e240138036001400988f10051004e23e846b000a070c10680a50baa0f9440982690026123c01c82a108da10bc54180030076007409a81d6802711f4002846d0922174c14b8013131628442eb8082804f01d4365401d800a026a00dc005039900660038b88802f015c10e401187520212002c005075a00440104013891e0082008c00506550036007897a80172124006886d001621aa006c01108d603ec0064011906e18e4437886b0b8e09f43f0400d90e220dc259859504fe0b3c008804c80170e7403b4005820a11b4235800504da002c1bd800d05ca0aac15f400b80260594002800b0b6e005c00c842c8017004c005800504da006c09183f905c602c44d080930056127c006807b021e104200dc6230025005e00981650b6e005c00cc0130246001405882e3001600644d085f68033001405882e305ad005e07f800b000a0b9415581c1096e168c29a40138016001407f826d020603d40098019018a033c12f82e50752005a009c005001609b408180f501320064006801b0ae601b40eb803b0b12004c21a80330a15006e13680050016040c07a8019001a05b4044824701520ea200cc08300360bac0b6400d886e01bc038897d0122114c3464005801611b40068019000a0604136801b003a123c24683a90c4e28440e982d702da0b8410c824716b60bca00ec00b0302003400c802100370dec041837d0ffe091c0b64019800a03fc08b8113001611b41708079044e08c416b805a801b002c00c800c8003000410140198016060409280ff04da0dec247848d07520dac024805300b600740c5400d83020084041837d02da0c2c02a8a510405002e00c800d0016060414280ff00420df400d823907c200962cc812880371ffc0b881c680330034005818102c6059408c82490b6e0212006c00b0302049414280ff091a0ea400280190036058c0b281150226045c08c8249001a0de40128079057e0792012c1c7006214ea00dc00b07520604142801a8033002c1d48181050a006408b801b838e05c405480f4803300141d4848d03020b840fc85ad038e01ac0b8816517bd002e235828b050a120c005848f00420f44012801b05ca1c7c0fe81c708f20062012c00b091e262a005c00b091a262c005847f0516120c184801b05ca1c7c0fe806b0033)) (q (ReplayFast.packedGroup 3 0x5ac0028019000e009c05e86b100490026001837b08d600440028093093e10cc00a81670a49000e235800f001611f4000800306f205ac002800d00320c3400481b2801b0034007800b000a11f4000800306f2057404c80fd08da05cc00985030aee090c1a7400d88da002c000897b01fa13c402b800d000a289c23e800306f2029c0b5815d142e03240e281730352145408680c50486008a007c00f109620a40228b40801f00040058003142e00140078a2712f603f427882430a29003e3e787c30f16185c3f2801712f5000e005802100060da400281cd129a019404a4003801e0004006846d066e001400186c10be6) (ReplayFast.packedGroup 0 0xf846d00120004001837b06fa00f423e83770146)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15331 : (runProg 6 (evenMask 217) (s15331,get4 s15331 0) p15331).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h24 h72 h76 h88 h90 h96 h100 h102 h106 h108 h112 h114 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u118 (R u114 (R u113 Z2568 113) 114) 118)
  have u122 := (R u118 (R u114 (R u113 Z2572 113) 114) 118)
  have u98 := (R u118 (R u114 (R u113 Z2573 113) 114) 118)
  have u82 := (R u118 (R u114 (R u113 Z2574 113) 114) 118)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s15331 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5580 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1150 u24 24),(R (R Z7082 u24 24) u88 88),(R Z1150 u24 24),(R Z1150 u24 24)⟩,Z2348,(R (R Z4785 u72 72) u90 90)⟩,⟨⟨Z247,(R Z5816 u102 102),Z247,Z247⟩,⟨Z1412,(R (R Z7398 u24 24) u88 88),Z1412,Z1412⟩,(R u127 Z2852 127),(R (R Z5111 u90 90) u112 112)⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z6346 u122 122),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7651 u98 98) u122 122),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u63 Z3270 63),(R (R Z5264 u96 96) u112 112)⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z6783 u98 98),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,Z2033,Z3672,Z5411⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5662 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z7131 u98 98),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,Z2365,(R (R Z4824 u72 72) u90 90)⟩,⟨⟨(R u79 Z340 79),(R Z6026 u122 122),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1491,(R (R (R Z7500 u24 24) u88 88) u122 122),Z1491,Z1491⟩,(R Z2989 u50 50),(R Z5159 u102 102)⟩,⟨⟨(R u79 Z659 79),(R (R (R Z6398 u24 24) u88 88) u122 122),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1821,(R Z7748 u98 98),Z1821,Z1821⟩,Z3352,Z5290⟩,⟨⟨(R Z964 u81 81),Z6832,(R Z964 u81 81),(R Z964 u81 81)⟩,Z2049,Z3760,(R Z5476 u102 102)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5736 u96 96) u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1301,(R (R (R (R Z7205 u24 24) u82 82) u88 88) u98 98),Z1301,Z1301⟩,(R u127 (R u79 Z2446 79) 127),(R (R (R Z4885 u72 72) u106 106) u112 112)⟩,⟨⟨(R u65 Z441 65),(R Z6132 u98 98),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1509,(R (R (R Z7521 u24 24) u88 88) u122 122),Z1509,Z1509⟩,(R u63 Z3137 63),(R Z5198 u100 100)⟩,⟨⟨Z715,(R (R Z6558 u98 98) u116 116),Z715,Z715⟩,(R (R Z1919 u97 97) u102 102),Z3489,(R Z5332 u90 90)⟩,⟨⟨Z1004,(R (R Z6932 u24 24) u88 88),Z1004,Z1004⟩,(R (R Z2135 u97 97) u121 121),Z3832,(R (R (R Z5532 u90 90) u96 96) u100 100)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5788 u100 100),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1376,(R Z7241 u82 82),Z1376,Z1376⟩,Z2665,(R Z5079 u102 102)⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z6200 u82 82),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R (R Z7551 u24 24) u88 88) u122 122),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,(R u127 Z3249 127),(R (R Z5228 u90 90) u106 106)⟩,⟨⟨(R u79 Z746 79),Z6719,(R u79 Z746 79),(R u79 Z746 79)⟩,Z1978,Z3593,(R (R Z5366 u96 96) u106 106)⟩,⟨⟨(R Z1070 u81 81),Z6985,(R Z1070 u81 81),(R Z1070 u81 81)⟩,(R u108 Z2217 108),(R (R Z4754 u72 72) u90 90),(R (R (R Z5552 u90 90) u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5584 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1171,(R (R Z7086 u24 24) u88 88),Z1171,Z1171⟩,Z2352,(R (R Z4790 u72 72) u102 102)⟩,⟨⟨Z267,(R Z5886 u82 82),Z267,Z267⟩,⟨(R u76 Z1430 76),(R (R Z7402 u24 24) u88 88),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R Z2884 u24 24),(R Z5127 u96 96)⟩,⟨⟨(R u15 Z621 15),(R (R Z6358 u24 24) u88 88),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1735 u50 50),(R (R Z7686 u116 116) u122 122),(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R u63 Z3274 63),(R Z5269 u100 100)⟩,⟨⟨(R Z887 u50 50),(R (R (R Z6796 u24 24) u88 88) u98 98),(R Z887 u50 50),(R Z887 u50 50)⟩,Z2037,Z3684,(R (R Z5420 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5708 u96 96) u100 100) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1287 u81 81) u121 121),Z7159,(R (R Z1287 u81 81) u121 121),(R (R Z1287 u81 81) u121 121)⟩,Z2384,(R (R Z4856 u72 72) u96 96)⟩,⟨⟨(R u79 Z346 79),(R (R Z6048 u24 24) u88 88),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1496,(R (R Z7504 u24 24) u88 88),Z1496,Z1496⟩,(R u63 Z3024 63),(R Z5163 u102 102)⟩,⟨⟨Z695,(R Z6446 u122 122),Z695,Z695⟩,⟨Z1828,(R Z7755 u98 98),Z1828,Z1828⟩,Z3395,Z5305⟩,⟨⟨(R (R Z969 u81 81) u115 115),(R Z6841 u98 98),(R (R Z969 u81 81) u115 115),(R (R Z969 u81 81) u115 115)⟩,(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112),Z3764,(R Z5492 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5754 u100 100) u102 102) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1305,(R (R (R Z7209 u24 24) u82 82) u88 88),Z1305,Z1305⟩,(R Z2477 u44 44),(R Z5062 u96 96)⟩,⟨⟨(R u65 Z450 65),Z6148,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1513,(R (R (R Z7525 u24 24) u88 88) u98 98),Z1513,Z1513⟩,(R u127 Z3166 127),Z5206⟩,⟨⟨Z719,Z6580,Z719,Z719⟩,Z1926,Z3498,(R (R Z5336 u90 90) u112 112)⟩,⟨⟨(R (R Z1020 u82 82) u116 116),(R (R Z6948 u24 24) u88 88),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,Z2144,Z3849,(R (R Z5539 u90 90) u96 96)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z5797 u102 102) u106 106),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1390,(R (R Z7277 u82 82) u122 122),Z1390,Z1390⟩,(R Z2671 u50 50),Z5083⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z6222 u82 82) u116 116),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z7563 u24 24) u88 88) u122 122),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z3253 127),(R Z5232 u90 90)⟩,⟨⟨(R u79 Z750 79),(R (R Z6734 u24 24) u88 88),(R u79 Z750 79),(R u79 Z750 79)⟩,Z2007,Z3617,(R (R Z5375 u100 100) u106 106)⟩,⟨⟨(R (R Z1075 u81 81) u117 117),(R Z7031 u116 116),(R (R Z1075 u81 81) u117 117),(R (R Z1075 u81 81) u117 117)⟩,(R u108 (R u76 Z2278 76) 108),(R (R Z4761 u72 72) u106 106),(R (R Z5557 u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5601 u96 96) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1179 u88 88),(R (R Z7091 u24 24) u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,Z2357,(R (R Z4806 u72 72) u106 106)⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z5968,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1452,(R (R (R Z7410 u24 24) u88 88) u122 122),Z1452,Z1452⟩,(R (R Z2910 u88 88) u116 116),(R (R Z5144 u96 96) u112 112)⟩,⟨⟨(R u15 Z634 15),(R (R Z6370 u24 24) u88 88),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1770,(R Z7702 u116 116),Z1770,Z1770⟩,Z3317,(R Z5275 u100 100)⟩,⟨⟨Z922,(R (R (R Z6803 u24 24) u88 88) u116 116),Z922,Z922⟩,Z2041,Z3710,(R Z5429 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5714 u96 96) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1293,(R Z7176 u82 82),Z1293,Z1293⟩,(R (R Z2399 u102 102) u106 106),(R (R (R Z4861 u72 72) u100 100) u106 106)⟩,⟨⟨(R Z378 u24 24),(R Z6102 u82 82),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1501,(R (R (R Z7509 u24 24) u88 88) u116 116),Z1501,Z1501⟩,(R u127 Z3063 127),(R Z5177 u106 106)⟩,⟨⟨Z705,Z6458,Z705,Z705⟩,⟨Z1837,(R Z7779 u116 116),Z1837,Z1837⟩,Z3417,Z5310⟩,⟨⟨Z974,(R Z6866 u116 116),Z974,Z974⟩,Z2084,Z3797,(R (R Z5514 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5761 u100 100) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1341,(R Z7215 u82 82),Z1341,Z1341⟩,(R (R u49 Z2524 49) u50 50),Z5071⟩,⟨⟨(R Z480 u12 12),(R (R (R Z6178 u24 24) u82 82) u88 88),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1517,(R (R Z7532 u24 24) u88 88),Z1517,Z1517⟩,(R u118 Z3212 118),(R Z5215 u106 106)⟩,⟨⟨Z723,(R Z6600 u122 122),Z723,Z723⟩,Z1933,Z3538,(R Z5341 u96 96)⟩,⟨⟨Z1025,(R (R Z6952 u24 24) u88 88),Z1025,Z1025⟩,Z2154,Z3868,(R (R Z5543 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5801 u102 102) u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1396,(R (R Z7313 u24 24) u88 88),Z1396,Z1396⟩,(R u118 (R u114 Z2797 114) 118),Z5087⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z6244,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7577 u122 122),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z3258 127),(R Z5237 u100 100)⟩,⟨⟨(R u79 Z755 79),(R Z6753 u82 82),(R u79 Z755 79),(R u79 Z755 79)⟩,Z2024,Z3632,(R (R Z5383 u102 102) u106 106)⟩,⟨⟨Z1084,(R Z7042 u82 82),Z1084,Z1084⟩,Z2318,(R (R Z4773 u72 72) u96 96),(R Z5564 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5621 u102 102) u112 112),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1254,(R Z7106 u122 122),Z1254,Z1254⟩,Z2361,(R (R Z4818 u72 72) u90 90)⟩,⟨⟨Z300,(R Z5990 u98 98),Z300,Z300⟩,⟨Z1479,(R (R (R Z7491 u24 24) u88 88) u98 98),Z1479,Z1479⟩,Z2978,(R (R Z5153 u100 100) u112 112)⟩,⟨⟨(R u79 Z648 79),(R (R Z6386 u24 24) u88 88),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z1814 u97 97) u100 100) u115 115),(R Z7729 u122 122),(R (R (R Z1814 u97 97) u100 100) u115 115),(R (R (R Z1814 u97 97) u100 100) u115 115)⟩,Z3324,(R Z5283 u102 102)⟩,⟨⟨Z941,Z6822,Z941,Z941⟩,Z2045,Z3735,(R (R Z5457 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5720 u96 96) u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1297,(R Z7195 u82 82),Z1297,Z1297⟩,(R u63 (R u15 Z2417 15) 63),(R (R (R Z4869 u72 72) u102 102) u106 106)⟩,⟨⟨(R u1 Z415 1),(R (R Z6116 u24 24) u88 88),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1505,(R (R Z7515 u24 24) u88 88),Z1505,Z1505⟩,(R Z3096 u44 44),(R Z5194 u90 90)⟩,⟨⟨Z710,(R Z6534 u98 98),Z710,Z710⟩,Z1873,Z3456,(R Z5328 u90 90)⟩,⟨⟨Z984,(R Z6910 u82 82),Z984,Z984⟩,(R (R (R Z2130 u97 97) u106 106) u121 121),Z3828,(R (R Z5523 u90 90) u102 102)⟩⟩,⟨⟨⟨Z148,(R (R Z5773 u100 100) u106 106),Z148,Z148⟩,⟨Z1367,(R Z7227 u82 82),Z1367,Z1367⟩,Z2655,Z5075⟩,⟨⟨Z484,(R Z6186 u82 82),Z484,Z484⟩,⟨Z1534,(R (R Z7542 u24 24) u88 88),Z1534,Z1534⟩,(R u63 Z3234 63),(R (R Z5224 u90 90) u96 96)⟩,⟨⟨(R u79 Z742 79),(R Z6672 u122 122),(R u79 Z742 79),(R u79 Z742 79)⟩,Z1942,Z3585,(R Z5356 u106 106)⟩,⟨⟨Z1051,(R Z6972 u98 98),Z1051,Z1051⟩,(R Z2162 u44 44),(R Z4197 u90 90),(R (R Z5548 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5810 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1403,(R Z7342 u122 122),Z1403,Z1403⟩,(R u63 Z2815 63),(R Z5103 u90 90)⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z6272,(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R Z1630 u24 24),(R Z7640 u116 116),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u127 Z3263 127),Z5256⟩,⟨⟨(R u15 Z762 15),Z6767,(R u15 Z762 15),(R u15 Z762 15)⟩,Z2029,Z3641,(R Z5398 u106 106)⟩,⟨⟨(R u118 Z1111 118),(R Z7058 u98 98),(R u118 Z1111 118),(R u118 Z1111 118)⟩,Z2330,(R (R Z4777 u72 72) u106 106),(R (R Z5570 u90 90) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5581 u90 90) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1153 u24 24),(R (R Z7083 u24 24) u88 88),(R Z1153 u24 24),(R Z1153 u24 24)⟩,Z2349,(R Z4787 u72 72)⟩,⟨⟨Z261,(R (R Z5843 u106 106) u112 112),Z261,Z261⟩,⟨(R Z1418 u12 12),(R (R Z7399 u24 24) u88 88),(R Z1418 u12 12),(R Z1418 u12 12)⟩,Z2859,(R Z5113 u90 90)⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z6350 u24 24) u88 88),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7670 u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u63 Z3271 63),(R Z5266 u96 96)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z6793 u24 24) u88 88),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2034,Z3680,(R Z5414 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5671 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1283 u81 81) u90 90) u121 121),(R Z7133 u98 98),(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R (R Z1283 u81 81) u90 90) u121 121)⟩,Z2366,(R (R Z4825 u72 72) u90 90)⟩,⟨⟨(R u79 Z341 79),Z6030,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1492,(R (R Z7501 u24 24) u88 88),Z1492,Z1492⟩,(R Z2990 u50 50),(R Z5160 u102 102)⟩,⟨⟨(R u79 Z660 79),(R (R (R Z6400 u24 24) u88 88) u122 122),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1822,(R Z7750 u98 98),Z1822,Z1822⟩,Z3357,(R (R Z5294 u106 106) u112 112)⟩,⟨⟨(R (R Z965 u81 81) u115 115),Z6835,(R (R Z965 u81 81) u115 115),(R (R Z965 u81 81) u115 115)⟩,Z2050,Z3761,(R (R Z5477 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5747 u96 96) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1302,(R (R (R Z7206 u24 24) u82 82) u88 88),Z1302,Z1302⟩,(R u127 (R u79 Z2447 79) 127),(R (R Z4898 u72 72) u112 112)⟩,⟨⟨(R u65 Z446 65),Z6134,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1510,(R (R (R Z7522 u24 24) u88 88) u98 98),Z1510,Z1510⟩,(R u63 Z3140 63),(R Z5199 u102 102)⟩,⟨⟨Z716,(R (R Z6566 u98 98) u122 122),Z716,Z716⟩,(R (R (R Z1920 u97 97) u102 102) u117 117),Z3493,(R (R Z5333 u90 90) u106 106)⟩,⟨⟨(R (R Z1017 u82 82) u88 88),Z6939,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,Z2141,Z3842,(R (R (R Z5533 u90 90) u96 96) u102 102)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z5789 u102 102) u106 106),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1382,(R Z7244 u82 82),Z1382,Z1382⟩,Z2666,Z5080⟩,⟨⟨(R u15 Z531 15),(R Z6204 u82 82),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1550 u96 96),(R (R Z7553 u24 24) u88 88),(R Z1550 u96 96),(R Z1550 u96 96)⟩,(R u127 Z3250 127),(R Z5229 u90 90)⟩,⟨⟨(R u79 Z747 79),Z6727,(R u79 Z747 79),(R u79 Z747 79)⟩,Z2001,Z3613,(R Z5371 u96 96)⟩,⟨⟨(R (R Z1071 u81 81) u117 117),(R Z6993 u98 98),(R (R Z1071 u81 81) u117 117),(R (R Z1071 u81 81) u117 117)⟩,(R u108 Z2223 108),(R (R Z4757 u72 72) u96 96),(R (R Z5554 u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5586 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1174,(R (R Z7087 u24 24) u88 88),Z1174,Z1174⟩,Z2353,(R (R Z4792 u72 72) u106 106)⟩,⟨⟨Z281,Z5890,Z281,Z281⟩,⟨(R u76 Z1440 76),(R (R Z7404 u24 24) u88 88),(R u76 Z1440 76),(R u76 Z1440 76)⟩,(R (R Z2885 u24 24) u54 54),Z5137⟩,⟨⟨(R u15 Z622 15),(R (R (R Z6362 u24 24) u88 88) u98 98),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1736 u50 50),(R Z7688 u98 98),(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R u127 Z3291 127),(R (R Z5270 u100 100) u106 106)⟩,⟨⟨(R Z888 u50 50),(R (R Z6797 u24 24) u88 88),(R Z888 u50 50),(R Z888 u50 50)⟩,Z2038,Z3690,(R (R Z5422 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5710 u96 96) u100 100) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1289,(R Z7162 u122 122),Z1289,Z1289⟩,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R Z4858 u72 72) u96 96)⟩,⟨⟨(R Z349 u72 72),Z6050,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1497,(R (R Z7505 u24 24) u88 88),Z1497,Z1497⟩,(R u63 Z3025 63),(R Z5164 u102 102)⟩,⟨⟨Z702,(R Z6448 u122 122),Z702,Z702⟩,⟨Z1830,(R (R Z7758 u98 98) u122 122),Z1830,Z1830⟩,Z3397,(R Z5307 u112 112)⟩,⟨⟨Z970,(R (R Z6845 u98 98) u116 116),Z970,Z970⟩,(R (R (R Z2081 u72 72) u100 100) u112 112),Z3765,(R Z5509 u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5757 u100 100) u102 102) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1306,(R (R (R Z7211 u24 24) u82 82) u88 88),Z1306,Z1306⟩,Z2478,(R Z5063 u100 100)⟩,⟨⟨(R u65 Z452 65),(R Z6166 u122 122),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1514,(R (R (R Z7527 u24 24) u88 88) u98 98),Z1514,Z1514⟩,(R (R Z3175 u117 117) u121 121),Z5207⟩,⟨⟨Z720,Z6588,Z720,Z720⟩,Z1928,Z3500,(R Z5337 u90 90)⟩,⟨⟨(R (R Z1021 u88 88) u116 116),(R (R (R Z6949 u24 24) u88 88) u98 98),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,Z2145,Z3860,(R (R Z5540 u90 90) u96 96)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5798 u102 102) u106 106) u112 112),Z194,Z194⟩,⟨Z1392,(R (R Z7293 u24 24) u88 88),Z1392,Z1392⟩,(R u118 (R u114 Z2790 114) 118),(R Z5084 u112 112)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z6230 u82 82) u122 122),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R (R Z7565 u24 24) u88 88) u116 116) u122 122),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z3254 127),(R Z5233 u90 90)⟩,⟨⟨(R u79 Z751 79),(R Z6748 u82 82),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2010,Z3618,(R (R Z5378 u100 100) u112 112)⟩,⟨⟨Z1076,(R Z7033 u122 122),Z1076,Z1076⟩,(R (R u108 (R (R Z2289 u100 100) u106 106) 108) u112 112),(R Z4767 u72 72),(R (R Z5558 u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5606 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1180 u88 88),(R (R (R Z7092 u24 24) u88 88) u116 116),(R Z1180 u88 88),(R Z1180 u88 88)⟩,Z2358,(R (R (R Z4815 u72 72) u90 90) u96 96)⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z5974 u24 24) u88 88),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1470,Z7437,Z1470,Z1470⟩,(R u49 Z2920 49),(R Z5147 u96 96)⟩,⟨⟨(R u79 Z645 79),(R (R Z6372 u24 24) u88 88),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1788,(R Z7715 u116 116),Z1788,Z1788⟩,Z3318,(R Z5276 u100 100)⟩,⟨⟨Z925,(R (R (R Z6805 u24 24) u88 88) u122 122),Z925,Z925⟩,Z2042,Z3719,(R Z5436 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5715 u96 96) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1294,(R Z7181 u82 82),Z1294,Z1294⟩,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z4864 u72 72) u100 100) u112 112)⟩,⟨⟨(R Z379 u24 24),(R Z6104 u82 82),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1502,(R (R (R Z7511 u24 24) u88 88) u122 122),Z1502,Z1502⟩,Z3071,(R Z5183 u112 112)⟩,⟨⟨Z706,Z6460,Z706,Z706⟩,⟨(R Z1839 u44 44),(R Z7839 u122 122),(R Z1839 u44 44),(R Z1839 u44 44)⟩,Z3418,Z5312⟩,⟨⟨Z978,(R Z6884 u82 82),Z978,Z978⟩,Z2089,Z3799,(R Z5519 u90 90)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5764 u100 100) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1343,(R Z7216 u82 82),Z1343,Z1343⟩,(R u49 Z2596 49),Z5072⟩,⟨⟨(R Z481 u12 12),(R (R (R Z6180 u24 24) u82 82) u88 88),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1518,(R (R (R Z7536 u24 24) u88 88) u116 116),Z1518,Z1518⟩,(R u118 Z3218 118),Z5220⟩,⟨⟨(R u15 Z732 15),Z6604,(R u15 Z732 15),(R u15 Z732 15)⟩,Z1935,Z3553,(R Z5345 u106 106)⟩,⟨⟨Z1031,(R (R Z6955 u24 24) u88 88),Z1031,Z1031⟩,Z2155,Z3875,(R (R (R Z5544 u90 90) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5803 u102 102) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1398,(R (R (R Z7317 u24 24) u88 88) u116 116),Z1398,Z1398⟩,(R u118 (R (R Z2803 u102 102) u117 117) 118),(R Z5093 u102 102)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z6248,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7581,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z3259 127),(R Z5240 u106 106)⟩,⟨⟨(R u79 Z757 79),(R Z6757 u82 82),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2025,Z3633,(R Z5385 u102 102)⟩,⟨⟨Z1093,(R Z7046 u82 82),Z1093,Z1093⟩,Z2319,(R (R Z4774 u72 72) u100 100),(R (R Z5567 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5636 u106 106),Z35,Z35⟩,⟨Z1259,Z7121,Z1259,Z1259⟩,Z2362,(R (R (R Z4819 u72 72) u90 90) u106 106)⟩,⟨⟨(R u15 Z308 15),Z5994,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1480,(R (R Z7494 u24 24) u88 88),Z1480,Z1480⟩,Z2981,(R Z5156 u100 100)⟩,⟨⟨(R u79 Z656 79),(R (R Z6388 u24 24) u88 88),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R Z1815 u97 97) u100 100) u115 115),(R Z7734 u98 98),(R (R (R Z1815 u97 97) u100 100) u115 115),(R (R (R Z1815 u97 97) u100 100) u115 115)⟩,Z3325,(R Z5284 u102 102)⟩,⟨⟨Z948,(R Z6826 u116 116),Z948,Z948⟩,Z2046,Z3756,(R (R Z5466 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5721 u96 96) u102 102) u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1298,(R (R (R Z7202 u24 24) u82 82) u88 88),Z1298,Z1298⟩,(R u63 (R u15 Z2420 15) 63),(R (R (R Z4872 u72 72) u102 102) u112 112)⟩,⟨⟨(R u65 Z434 65),Z6118,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1506,(R (R Z7516 u24 24) u88 88),Z1506,Z1506⟩,(R u108 Z3107 108),Z5195⟩,⟨⟨Z711,(R Z6536 u98 98),Z711,Z711⟩,Z1879,Z3460,(R (R Z5329 u90 90) u96 96)⟩,⟨⟨Z985,(R Z6913 u82 82),Z985,Z985⟩,(R (R Z2131 u97 97) u106 106),Z3829,(R (R Z5525 u90 90) u106 106)⟩⟩,⟨⟨⟨Z154,(R (R Z5775 u100 100) u112 112),Z154,Z154⟩,⟨Z1369,(R Z7231 u82 82),Z1369,Z1369⟩,Z2656,Z5076⟩,⟨⟨(R Z485 u12 12),(R Z6192 u82 82),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1535,(R (R Z7546 u24 24) u88 88),Z1535,Z1535⟩,(R u63 Z3237 63),(R (R Z5225 u90 90) u100 100)⟩,⟨⟨(R u79 Z743 79),Z6713,(R u79 Z743 79),(R u79 Z743 79)⟩,(R Z1945 u54 54),Z3587,Z5362⟩,⟨⟨Z1052,Z6975,Z1052,Z1052⟩,Z2189,(R Z4199 u90 90),(R (R Z5549 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5811 u102 102) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1405,(R Z7356 u98 98),Z1405,Z1405⟩,(R u63 Z2826 63),(R (R Z5104 u90 90) u96 96)⟩,⟨⟨(R u76 Z605 76),Z6280,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1631 u24 24),(R Z7642 u122 122),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u63 Z3267 63),(R (R Z5258 u96 96) u100 100)⟩,⟨⟨(R u15 Z766 15),Z6772,(R u15 Z766 15),(R u15 Z766 15)⟩,Z2030,Z3642,(R (R Z5399 u106 106) u112 112)⟩,⟨⟨(R u118 Z1112 118),Z7062,(R u118 Z1112 118),(R u118 Z1112 118)⟩,Z2344,(R (R Z4780 u72 72) u112 112),(R (R Z5571 u90 90) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5582 u90 90) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1154 u24 24),(R (R Z7084 u24 24) u88 88),(R Z1154 u24 24),(R Z1154 u24 24)⟩,Z2350,(R (R Z4788 u72 72) u96 96)⟩,⟨⟨Z262,(R (R Z5849 u106 106) u112 112),Z262,Z262⟩,⟨(R u76 Z1428 76),(R (R Z7400 u24 24) u88 88),(R u76 Z1428 76),(R u76 Z1428 76)⟩,(R (R Z2882 u24 24) u54 54),(R Z5114 u90 90)⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z6354 u24 24) u88 88),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1723,(R Z7672 u122 122),Z1723,Z1723⟩,(R u63 Z3272 63),(R Z5267 u96 96)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6794 u24 24) u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2035,Z3682,Z5417⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5673 u102 102) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1285 u81 81) u90 90) u121 121),(R (R Z7136 u98 98) u122 122),(R (R (R Z1285 u81 81) u90 90) u121 121),(R (R (R Z1285 u81 81) u90 90) u121 121)⟩,Z2367,(R (R (R Z4849 u72 72) u96 96) u100 100)⟩,⟨⟨(R u79 Z343 79),Z6042,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1494,(R (R (R Z7502 u24 24) u88 88) u98 98),Z1494,Z1494⟩,(R Z2991 u50 50),(R (R Z5161 u102 102) u112 112)⟩,⟨⟨Z671,Z6414,Z671,Z671⟩,⟨Z1824,(R (R Z7751 u98 98) u116 116),Z1824,Z1824⟩,Z3359,(R Z5296 u106 106)⟩,⟨⟨(R (R Z966 u81 81) u115 115),(R Z6836 u116 116),(R (R Z966 u81 81) u115 115),(R (R Z966 u81 81) u115 115)⟩,Z2051,Z3762,(R (R Z5490 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5749 u96 96) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1303,(R (R (R Z7207 u24 24) u82 82) u88 88),Z1303,Z1303⟩,(R Z2475 u44 44),Z5057⟩,⟨⟨(R u65 Z447 65),Z6140,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1511,(R (R (R Z7523 u24 24) u88 88) u98 98),Z1511,Z1511⟩,(R u127 Z3153 127),(R Z5201 u106 106)⟩,⟨⟨Z717,(R (R Z6568 u98 98) u122 122),Z717,Z717⟩,(R (R (R Z1922 u97 97) u102 102) u117 117),Z3495,(R Z5334 u90 90)⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R Z6946 u24 24) u88 88),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,Z2142,Z3847,(R (R (R Z5535 u90 90) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z5791 u102 102),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1387,(R (R Z7245 u82 82) u116 116),Z1387,Z1387⟩,Z2667,(R Z5081 u106 106)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z6208 u82 82),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R (R Z7556 u24 24) u88 88) u122 122),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,(R u127 Z3251 127),(R Z5230 u90 90)⟩,⟨⟨(R u79 Z748 79),(R Z6728 u116 116),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2002,Z3614,(R Z5372 u96 96)⟩,⟨⟨(R (R Z1072 u81 81) u117 117),(R Z6997 u98 98),(R (R Z1072 u81 81) u117 117),(R (R Z1072 u81 81) u117 117)⟩,(R u108 Z2224 108),(R (R Z4758 u72 72) u100 100),(R (R (R Z5555 u90 90) u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5591 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1176 u88 88),(R (R Z7088 u24 24) u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,Z2354,(R Z4794 u72 72)⟩,⟨⟨Z290,Z5918,Z290,Z290⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z7407 u24 24) u88 88),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,(R u118 Z2888 118),(R (R Z5138 u96 96) u100 100)⟩,⟨⟨(R u15 Z630 15),(R (R (R Z6364 u24 24) u88 88) u98 98),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1737 u50 50),(R Z7690 u98 98),(R Z1737 u50 50),(R Z1737 u50 50)⟩,(R u127 Z3292 127),(R (R Z5273 u100 100) u112 112)⟩,⟨⟨(R Z889 u50 50),(R (R Z6799 u24 24) u88 88),(R Z889 u50 50),(R Z889 u50 50)⟩,Z2039,Z3697,(R (R Z5424 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5711 u96 96) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1290,(R Z7169 u122 122),Z1290,Z1290⟩,(R (R Z2397 u106 106) u112 112),(R (R (R Z4859 u72 72) u100 100) u102 102)⟩,⟨⟨Z366,(R Z6062 u98 98),Z366,Z366⟩,⟨Z1499,(R (R Z7506 u24 24) u88 88),Z1499,Z1499⟩,(R u63 Z3037 63),(R Z5173 u106 106)⟩,⟨⟨Z703,(R Z6454 u98 98),Z703,Z703⟩,⟨Z1831,(R (R Z7763 u98 98) u116 116),Z1831,Z1831⟩,Z3399,(R Z5308 u112 112)⟩,⟨⟨Z972,Z6849,Z972,Z972⟩,(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112),Z3773,(R (R Z5510 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5758 u100 100) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1307,(R (R (R (R Z7212 u24 24) u82 82) u88 88) u116 116),Z1307,Z1307⟩,(R Z2479 u44 44),(R Z5064 u102 102)⟩,⟨⟨Z459,(R Z6168 u122 122),Z459,Z459⟩,⟨Z1515,(R (R (R (R Z7528 u24 24) u88 88) u98 98) u116 116),Z1515,Z1515⟩,Z3177,(R Z5208 u90 90)⟩,⟨⟨Z721,(R Z6590 u116 116),Z721,Z721⟩,Z1929,Z3531,(R Z5338 u90 90)⟩,⟨⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R Z6950 u24 24) u88 88),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,Z2146,Z3861,(R (R Z5541 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5799 u102 102) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1394,(R (R Z7308 u24 24) u88 88),Z1394,Z1394⟩,(R u118 (R u114 Z2792 114) 118),Z5085⟩,⟨⟨(R u79 Z557 79),(R (R Z6232 u82 82) u122 122),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7567,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z3255 127),(R Z5234 u90 90)⟩,⟨⟨(R u79 Z753 79),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u79 Z753 79),(R u79 Z753 79)⟩,Z2016,Z3619,(R Z5381 u100 100)⟩,⟨⟨Z1081,(R (R (R Z7039 u24 24) u82 82) u88 88),Z1081,Z1081⟩,Z2295,(R Z4768 u72 72),(R (R Z5559 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5613 u100 100) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1235,(R (R (R Z7094 u24 24) u88 88) u122 122),Z1235,Z1235⟩,Z2359,(R (R (R Z4816 u72 72) u90 90) u100 100)⟩,⟨⟨(R Z298 u102 102),(R (R Z5976 u24 24) u88 88),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1471,(R (R Z7489 u24 24) u88 88),Z1471,Z1471⟩,(R u49 Z2921 49),(R (R Z5148 u100 100) u102 102)⟩,⟨⟨(R u79 Z646 79),(R (R Z6378 u24 24) u88 88),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R Z1812 u97 97) u100 100) u115 115),(R Z7717 u122 122),(R (R (R Z1812 u97 97) u100 100) u115 115),(R (R (R Z1812 u97 97) u100 100) u115 115)⟩,Z3319,(R Z5277 u102 102)⟩,⟨⟨Z926,Z6818,Z926,Z926⟩,Z2043,Z3722,(R Z5447 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5716 u96 96) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1295,(R (R Z7185 u82 82) u116 116),Z1295,Z1295⟩,Z2401,(R (R Z4865 u72 72) u100 100)⟩,⟨⟨Z406,Z6110,Z406,Z406⟩,⟨Z1503,(R (R (R Z7512 u24 24) u88 88) u98 98),Z1503,Z1503⟩,Z3086,Z5186⟩,⟨⟨Z708,(R Z6490 u122 122),Z708,Z708⟩,(R Z1840 u44 44),Z3420,(R Z5313 u90 90)⟩,⟨⟨Z979,(R (R Z6887 u24 24) u88 88),Z979,Z979⟩,Z2107,Z3823,(R (R Z5521 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5770 u100 100) u106 106) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1364,(R Z7220 u82 82),Z1364,Z1364⟩,(R u49 Z2597 49),Z5073⟩,⟨⟨(R Z482 u12 12),(R Z6182 u82 82),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1519,(R (R (R Z7538 u24 24) u88 88) u122 122),Z1519,Z1519⟩,(R u118 Z3223 118),(R Z5222 u90 90)⟩,⟨⟨(R u15 Z735 15),(R Z6628 u122 122),(R u15 Z735 15),(R u15 Z735 15)⟩,Z1937,Z3575,(R Z5352 u96 96)⟩,⟨⟨Z1032,(R (R (R Z6956 u24 24) u88 88) u116 116),Z1032,Z1032⟩,Z2156,Z3880,(R (R Z5545 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5807 u102 102) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1399,Z7336,Z1399,Z1399⟩,Z2806,(R Z5095 u106 106)⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z6256 u98 98),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R Z1627 u24 24),(R Z7587 u122 122),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u127 Z3260 127),Z5245⟩,⟨⟨(R u15 Z760 15),(R (R Z6761 u82 82) u116 116),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2027,Z3637,(R (R Z5386 u102 102) u112 112)⟩,⟨⟨(R (R Z1102 u24 24) u54 54),(R (R Z7052 u82 82) u122 122),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,Z2326,(R (R Z4775 u72 72) u102 102),(R (R (R Z5568 u90 90) u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5653 u96 96) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1260,Z7124,Z1260,Z1260⟩,Z2363,(R (R (R Z4822 u72 72) u90 90) u112 112)⟩,⟨⟨(R u15 Z309 15),Z5996,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1481,(R (R Z7497 u24 24) u88 88),Z1481,Z1481⟩,Z2984,(R Z5157 u102 102)⟩,⟨⟨(R u79 Z657 79),(R (R (R Z6390 u24 24) u88 88) u116 116),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1817 u97 97) u115 115),(R (R Z7738 u98 98) u116 116),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,Z3328,(R Z5285 u106 106)⟩,⟨⟨Z949,(R Z6829 u98 98),Z949,Z949⟩,Z2047,Z3758,(R (R Z5469 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5722 u96 96) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1299,(R (R (R Z7203 u24 24) u82 82) u88 88),Z1299,Z1299⟩,(R u63 (R u15 Z2421 15) 63),(R (R Z4873 u72 72) u102 102)⟩,⟨⟨(R u65 Z437 65),Z6120,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1507,(R (R Z7518 u24 24) u88 88),Z1507,Z1507⟩,(R u108 Z3116 108),Z5196⟩,⟨⟨Z712,(R Z6540 u98 98),Z712,Z712⟩,Z1893,Z3463,(R (R Z5330 u90 90) u100 100)⟩,⟨⟨Z986,Z6920,Z986,Z986⟩,(R (R (R Z2133 u97 97) u106 106) u121 121),Z3830,(R Z5530 u90 90)⟩⟩,⟨⟨⟨Z160,(R (R Z5783 u100 100) u112 112),Z160,Z160⟩,⟨Z1370,(R (R Z7235 u82 82) u116 116),Z1370,Z1370⟩,Z2657,(R Z5077 u96 96)⟩,⟨⟨(R u76 Z486 76),(R (R Z6194 u82 82) u98 98),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1536,(R (R Z7548 u24 24) u88 88),Z1536,Z1536⟩,(R u63 Z3247 63),(R (R Z5226 u90 90) u102 102)⟩,⟨⟨(R u79 Z744 79),(R Z6714 u82 82),(R u79 Z744 79),(R u79 Z744 79)⟩,(R Z1948 u54 54),Z3589,(R (R Z5363 u96 96) u100 100)⟩,⟨⟨Z1057,Z6978,Z1057,Z1057⟩,(R Z2212 u44 44),(R Z4751 u72 72),(R (R Z5550 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5812 u102 102) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1407,(R (R Z7361 u98 98) u122 122),Z1407,Z1407⟩,(R u127 Z2840 127),(R (R Z5105 u90 90) u100 100)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z6292 u122 122),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7645 u98 98),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u63 Z3268 63),(R (R Z5259 u96 96) u102 102)⟩,⟨⟨(R u15 Z767 15),(R Z6776 u116 116),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2031,Z3654,(R Z5401 u106 106)⟩,⟨⟨(R u118 Z1122 118),(R Z7067 u122 122),(R u118 Z1122 118),(R u118 Z1122 118)⟩,Z2345,(R Z4782 u72 72),(R (R Z5577 u90 90) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5583 u90 90) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1168,(R (R (R Z7085 u24 24) u88 88) u98 98),Z1168,Z1168⟩,Z2351,(R (R Z4789 u72 72) u100 100)⟩,⟨⟨Z263,(R Z5865 u112 112),Z263,Z263⟩,⟨Z1429,(R (R (R Z7401 u24 24) u88 88) u98 98),Z1429,Z1429⟩,(R (R Z2883 u24 24) u54 54),(R Z5118 u102 102)⟩,⟨⟨(R u76 Z612 76),(R (R Z6356 u24 24) u88 88),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1734,(R Z7684 u122 122),Z1734,Z1734⟩,(R u63 Z3273 63),(R (R Z5268 u100 100) u102 102)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6795 u24 24) u88 88),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2036,Z3683,(R Z5419 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5676 u102 102) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1286 u81 81) u90 90) u121 121),(R Z7157 u122 122),(R (R (R Z1286 u81 81) u90 90) u121 121),(R (R (R Z1286 u81 81) u90 90) u121 121)⟩,Z2368,(R (R (R Z4855 u72 72) u96 96) u112 112)⟩,⟨⟨(R u79 Z344 79),(R (R Z6046 u24 24) u88 88),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1495,(R (R Z7503 u24 24) u88 88),Z1495,Z1495⟩,Z3018,(R Z5162 u102 102)⟩,⟨⟨Z689,Z6416,Z689,Z689⟩,⟨Z1825,(R (R Z7753 u98 98) u122 122),Z1825,Z1825⟩,Z3392,(R Z5297 u106 106)⟩,⟨⟨(R (R Z967 u81 81) u115 115),(R Z6839 u98 98),(R (R Z967 u81 81) u115 115),(R (R Z967 u81 81) u115 115)⟩,(R (R (R Z2077 u100 100) u102 102) u112 112),Z3763,(R Z5491 u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5753 u100 100) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1304,(R (R (R Z7208 u24 24) u82 82) u88 88),Z1304,Z1304⟩,(R Z2476 u44 44),(R Z5059 u90 90)⟩,⟨⟨(R u65 Z449 65),Z6144,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1512,(R (R (R Z7524 u24 24) u88 88) u98 98),Z1512,Z1512⟩,(R u127 Z3154 127),(R Z5204 u112 112)⟩,⟨⟨Z718,Z6576,Z718,Z718⟩,Z1925,Z3496,(R Z5335 u90 90)⟩,⟨⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R Z6947 u24 24) u88 88),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,Z2143,Z3848,(R (R (R Z5538 u90 90) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z5792 u102 102) u112 112),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1388,(R (R Z7247 u82 82) u122 122),Z1388,Z1388⟩,(R Z2670 u50 50),Z5082⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z6212 u82 82),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z7561 u24 24) u88 88) u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z3252 127),(R (R Z5231 u90 90) u112 112)⟩,⟨⟨(R u79 Z749 79),(R Z6731 u82 82),(R u79 Z749 79),(R u79 Z749 79)⟩,Z2004,Z3615,(R (R Z5373 u100 100) u102 102)⟩,⟨⟨(R (R Z1074 u81 81) u117 117),Z7012,(R (R Z1074 u81 81) u117 117),(R (R Z1074 u81 81) u117 117)⟩,Z2241,(R (R Z4759 u72 72) u102 102),(R (R Z5556 u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5598 u96 96) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1177 u88 88),(R (R Z7089 u24 24) u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2355,(R (R Z4795 u72 72) u112 112)⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z5958,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1447,(R (R (R Z7408 u24 24) u88 88) u116 116),Z1447,Z1447⟩,(R u118 Z2899 118),(R (R Z5139 u96 96) u102 102)⟩,⟨⟨(R u15 Z633 15),(R (R Z6368 u24 24) u88 88),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1765,(R (R Z7694 u98 98) u116 116),Z1765,Z1765⟩,(R u127 Z3295 127),(R Z5274 u100 100)⟩,⟨⟨Z917,(R (R Z6802 u24 24) u88 88),Z917,Z917⟩,Z2040,Z3708,(R (R Z5427 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5713 u96 96) u100 100) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1292,(R (R (R Z7174 u24 24) u82 82) u88 88),Z1292,Z1292⟩,(R (R Z2398 u102 102) u112 112),(R (R Z4860 u72 72) u100 100)⟩,⟨⟨(R Z377 u24 24),(R Z6098 u122 122),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1500,(R (R Z7508 u24 24) u88 88),Z1500,Z1500⟩,(R u127 Z3051 127),(R (R Z5174 u106 106) u112 112)⟩,⟨⟨Z704,(R Z6456 u98 98),Z704,Z704⟩,⟨Z1834,(R (R Z7765 u98 98) u122 122),Z1834,Z1834⟩,Z3412,(R Z5309 u112 112)⟩,⟨⟨Z973,(R Z6853 u116 116),Z973,Z973⟩,Z2083,Z3794,(R (R Z5511 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5760 u100 100) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1308,(R (R (R (R Z7214 u24 24) u82 82) u88 88) u122 122),Z1308,Z1308⟩,(R u49 Z2515 49),(R Z5066 u106 106)⟩,⟨⟨Z478,(R Z6172 u82 82),Z478,Z478⟩,⟨Z1516,(R (R (R (R Z7530 u24 24) u88 88) u98 98) u122 122),Z1516,Z1516⟩,Z3196,(R Z5212 u100 100)⟩,⟨⟨Z722,(R Z6598 u122 122),Z722,Z722⟩,Z1931,Z3536,(R Z5339 u90 90)⟩,⟨⟨Z1023,(R (R Z6951 u24 24) u88 88),Z1023,Z1023⟩,Z2153,Z3866,(R (R (R Z5542 u90 90) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5800 u102 102) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1395,(R (R Z7309 u24 24) u88 88),Z1395,Z1395⟩,(R u118 Z2794 118),Z5086⟩,⟨⟨(R u76 Z593 76),(R (R Z6238 u24 24) u88 88),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7571,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z3257 127),(R Z5236 u96 96)⟩,⟨⟨(R u79 Z754 79),(R Z6752 u82 82),(R u79 Z754 79),(R u79 Z754 79)⟩,Z2019,Z3620,(R Z5382 u102 102)⟩,⟨⟨Z1082,(R Z7040 u82 82),Z1082,Z1082⟩,Z2300,(R (R Z4770 u72 72) u90 90),(R (R Z5562 u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5615 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1236,Z7096,Z1236,Z1236⟩,Z2360,(R (R (R Z4817 u72 72) u90 90) u102 102)⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z5982,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1478,(R (R Z7490 u24 24) u88 88),Z1478,Z1478⟩,Z2977,(R (R Z5150 u100 100) u106 106)⟩,⟨⟨(R u79 Z647 79),(R (R Z6380 u24 24) u88 88),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z7727 u116 116),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,Z3320,(R (R Z5281 u102 102) u112 112)⟩,⟨⟨Z934,(R Z6819 u98 98),Z934,Z934⟩,Z2044,Z3733,(R (R Z5454 u96 96) u100 100)⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),(R (R (R Z5718 u96 96) u102 102) u106 106),(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨Z1296,(R (R (R Z7188 u24 24) u82 82) u88 88),Z1296,Z1296⟩,(R u63 (R u15 Z2411 15) 63),(R (R Z4868 u72 72) u102 102)⟩,⟨⟨(R u1 Z414 1),(R (R Z6114 u24 24) u88 88),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1504,(R (R Z7513 u24 24) u88 88),Z1504,Z1504⟩,(R Z3094 u44 44),(R Z5189 u112 112)⟩,⟨⟨Z709,(R Z6532 u122 122),Z709,Z709⟩,Z1871,Z3452,(R Z5327 u90 90)⟩,⟨⟨Z980,(R (R (R Z6903 u24 24) u82 82) u88 88),Z980,Z980⟩,Z2108,Z3826,(R (R Z5522 u90 90) u100 100)⟩⟩,⟨⟨⟨Z141,(R (R Z5772 u100 100) u106 106),Z141,Z141⟩,⟨Z1366,(R (R Z7226 u82 82) u122 122),Z1366,Z1366⟩,(R u49 Z2598 49),(R Z5074 u90 90)⟩,⟨⟨(R Z483 u12 12),(R Z6184 u82 82),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1520,(R (R Z7539 u24 24) u88 88),Z1520,Z1520⟩,(R Z3226 u122 122),(R Z5223 u90 90)⟩,⟨⟨(R u15 Z741 15),Z6632,(R u15 Z741 15),(R u15 Z741 15)⟩,Z1939,Z3578,(R Z5354 u102 102)⟩,⟨⟨Z1037,(R (R (R Z6958 u24 24) u88 88) u122 122),Z1037,Z1037⟩,(R Z2157 u44 44),Z3881,(R (R (R Z5547 u90 90) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5808 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1401,(R Z7340 u116 116),Z1401,Z1401⟩,(R u63 Z2814 63),(R Z5102 u90 90)⟩,⟨⟨(R u76 Z602 76),Z6260,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1629,Z7636,Z1629,Z1629⟩,(R u127 Z3261 127),(R Z5248 u100 100)⟩,⟨⟨(R u15 Z761 15),(R (R Z6765 u24 24) u88 88),(R u15 Z761 15),(R u15 Z761 15)⟩,Z2028,Z3639,(R Z5389 u102 102)⟩,⟨⟨Z1110,(R (R Z7054 u24 24) u88 88),Z1110,Z1110⟩,Z2327,(R Z4776 u72 72),(R (R Z5569 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5656 u96 96) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1273,(R Z7127 u122 122),Z1273,Z1273⟩,Z2364,(R (R Z4823 u72 72) u90 90)⟩,⟨⟨(R u15 Z320 15),Z6004,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1490,(R (R (R Z7498 u24 24) u88 88) u116 116),Z1490,Z1490⟩,(R Z2986 u50 50),(R (R Z5158 u102 102) u106 106)⟩,⟨⟨(R u79 Z658 79),(R (R (R Z6392 u24 24) u88 88) u116 116),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1819,(R Z7744 u98 98),Z1819,Z1819⟩,Z3335,(R Z5288 u112 112)⟩,⟨⟨Z960,Z6830,Z960,Z960⟩,Z2048,Z3759,(R (R Z5474 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5724 u96 96) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1300,(R (R (R Z7204 u24 24) u82 82) u88 88),Z1300,Z1300⟩,(R u127 (R u79 Z2443 79) 127),(R (R Z4879 u72 72) u112 112)⟩,⟨⟨(R u65 Z440 65),Z6122,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1508,(R (R (R Z7519 u24 24) u88 88) u116 116),Z1508,Z1508⟩,(R (R Z3119 u116 116) u122 122),(R Z5197 u96 96)⟩,⟨⟨Z714,(R Z6544 u98 98),Z714,Z714⟩,(R (R (R Z1918 u97 97) u102 102) u117 117),Z3488,(R (R Z5331 u90 90) u102 102)⟩,⟨⟨Z990,(R Z6929 u116 116),Z990,Z990⟩,(R (R (R Z2134 u97 97) u106 106) u121 121),Z3831,(R Z5531 u90 90)⟩⟩,⟨⟨⟨Z164,(R (R Z5785 u100 100) u112 112),Z164,Z164⟩,⟨Z1371,(R (R Z7237 u82 82) u122 122),Z1371,Z1371⟩,Z2664,(R Z5078 u100 100)⟩,⟨⟨(R u76 Z496 76),(R Z6198 u82 82),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1546,(R (R (R Z7549 u24 24) u88 88) u116 116),Z1546,Z1546⟩,(R u127 Z3248 127),(R Z5227 u90 90)⟩,⟨⟨(R u79 Z745 79),Z6715,(R u79 Z745 79),(R u79 Z745 79)⟩,(R Z1950 u54 54),Z3591,(R (R Z5364 u96 96) u102 102)⟩,⟨⟨Z1063,(R Z6979 u116 116),Z1063,Z1063⟩,(R Z2214 u44 44),(R Z4752 u72 72),(R (R Z5551 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5813 u102 102) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1409,(R Z7387 u122 122),Z1409,Z1409⟩,(R u127 Z2841 127),(R (R Z5106 u90 90) u102 102)⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R Z6294 u24 24) u88 88),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7649 u98 98) u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u63 Z3269 63),(R (R Z5261 u96 96) u106 106)⟩,⟨⟨(R u15 Z768 15),(R (R Z6779 u24 24) u88 88),(R u15 Z768 15),(R u15 Z768 15)⟩,Z2032,Z3661,(R Z5402 u106 106)⟩,⟨⟨(R (R Z1123 u82 82) u88 88),(R (R Z7068 u24 24) u88 88),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,Z2347,(R Z4783 u72 72),(R Z5579 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15331 ok15331)
