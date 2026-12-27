import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s26827 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 57349) (lf 57349)) (node (lf 1867908) (lf 1135043453861691416) (lf 1867908) (lf 1867908)) (node (lf 62127843434573) (lf 1008919573745631310) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211023) (lf 8707854076080038838292) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476770955) (lf 927848735286345744) (lf 11476770955) (lf 11476770955)) (node (lf 130853629149350) (lf 9150593952646429409308) (lf 130853629149350) (lf 130853629149350)) (node (lf 134704470204565) (lf 14966669354) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880279) (lf 13959299120) (lf 16577880279) (lf 16577880279))) (node (node (lf 1204243) (lf 9297915697060171284496) (lf 1204243) (lf 1204243)) (node (lf 12550824091) (lf 837765195719196718) (lf 12550824091) (lf 12550824091)) (node (lf 123709890928797) (lf 990866690986606600) (lf 123709890928797) (lf 123709890928797)) (node (lf 1007727) (lf 9003056050843736145988) (lf 1007727) (lf 1007727))) (node (node (lf 14698111115) (lf 783712100156669976) (lf 14698111115) (lf 14698111115)) (node (lf 128107132035271) (lf 1135009369000869946) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 8707691942095406694412) (lf 16040927463) (lf 16040927463)) (lf 3490079))) (node (node (node (lf 1409392645) (lf 3195235) (lf 1409392645) (lf 1409392645)) (node (lf 31339370061863) (lf 7600842270470639566876) (lf 31339370061863) (lf 31339370061863)) (node (lf 62128917192721) (lf 1135023662652325972) (lf 62128917192721) (lf 62128917192721)) (node (lf 111225898279995991998988336) (lf 9003074048749571244070) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5167620109) (lf 7516815427) (lf 5167620109) (lf 5167620109)) (node (lf 102816619585683) (lf 7379535391378320605224) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116066455) (lf 12348809272) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775554745) (lf 8707800049377184710706) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1220629) (lf 7822239221555506102288) (lf 1220629) (lf 1220629)) (node (lf 565315) (lf 7822347324439237607470) (lf 565315) (lf 565315)) (node (lf 1827031) (lf 114358336749576) (lf 1827031) (lf 1827031)) (node (lf 2105473) (lf 8707854109065387671632) (lf 2105473) (lf 2105473))) (node (node (lf 121506840682637) (lf 1134999473395925016) (lf 121506840682637) (lf 121506840682637)) (node (lf 58829979607051) (lf 7896134315027861192776) (lf 58829979607051) (lf 58829979607051)) (node (lf 62129453998121) (lf 120955675049996) (lf 62129453998121) (lf 62129453998121)) (lf 3457327))) (node (node (node (lf 9597689991) (lf 3277173) (lf 9597689991) (lf 9597689991)) (node (lf 12416524425) (lf 7822320292945868685340) (lf 12416524425) (lf 12416524425)) (node (lf 120410953392339) (lf 1004400582565707784) (lf 120410953392339) (lf 120410953392339)) (node (lf 16309182643) (lf 107763548586026) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956871) (lf 927820693310210064) (lf 9731956871) (lf 9731956871)) (node (lf 93694038668630720082395158) (lf 1116985074618302504) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956933029675210) (lf 1004423677276291154) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255135803) (lf 8707800052675719594040) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691192343) (lf 8265042144118633463824) (lf 3691192343) (lf 3691192343)) (node (lf 954873085387358340) (lf 7379535399074901999670) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 942187) (lf 7305577262904345001996) (lf 942187) (lf 942187)) (lf 3227907)) (node (node (lf 86441664369572614215221262) (lf 102259682131992) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 51132458688525) (lf 9298276015816687157320) (lf 51132458688525) (lf 51132458688525)) (node (lf 1117020816129196200) (lf 8707628896098669903892) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3391803))) (node (node (node (lf 79791760533807327459983364) (lf 3473789) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7315218445) (lf 9150512887853136592924) (lf 7315218445) (lf 7315218445)) (node (lf 51132995624981) (lf 1004393986301149204) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104664461525) (lf 12348489776) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 82208726765350394861289480) (lf 8043483056850111528976) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8120639543) (lf 1008898683024703528) (lf 8120639543) (lf 8120639543)) (node (lf 53332555767885) (lf 9002641686692668473352) (lf 53332555767885) (lf 53332555767885)) (node (lf 14020088513050675347548) (lf 8707773037675025088580) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10330428900450345598984) (lf 7896161305839299887120) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8486466154191170060422) (lf 1135007169977614390) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258181) (lf 8560054939110678544396) (lf 7047258181) (lf 7047258181)) (lf 3375385)) (node (node (lf 2214797329) (lf 954876376337989656) (lf 2214797329) (lf 2214797329)) (node (lf 43435743043599) (lf 1135024762163740748) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584194667) (lf 8117450179329202356244) (lf 7584194667) (lf 7584194667)) (lf 3457353)))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 7600815248872875294748) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62128917192783) (lf 8265105231896812109908) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943791) (lf 9003074038853966594068) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476885643) (lf 1116999919636250640) (lf 11476885643) (lf 11476885643)) (node (lf 3288719401) (lf 9298275991627431346204) (lf 3288719401) (lf 3288719401)) (node (lf 1098995421161226388) (lf 122607492284464) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9150697582724241866934) (lf 14764703792) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570256915) (lf 783705505100316688) (lf 5570256915) (lf 5570256915)) (node (lf 1126002723126591642) (lf 7822320302841473335342) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1008927827197329564) (lf 8707691939896383438856) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 115457138689183988937637950) (lf 127556637229126) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51129237020685) (lf 85769423388696) (lf 51129237020685) (lf 51129237020685)) (node (lf 128107132035209) (lf 9150539925943575281722) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911047) (lf 107761535320076) (lf 16040911047) (lf 16040911047)) (lf 3424553))) (node (node (node (lf 10000343173) (lf 3211625) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241161) (lf 783712104586002460) (lf 57727112241161) (lf 57727112241161)) (node (lf 123709085524113) (lf 9150593986731289870426) (lf 123709085524113) (lf 123709085524113)) (node (lf 7852679251) (lf 1044928579018031146) (lf 7852679251) (lf 7852679251))) (node (node (lf 702640716170477700) (lf 116555749425187) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133053390700723) (lf 9150422822457658785832) (lf 133053390700723) (lf 133053390700723)) (node (lf 1108007568553853078) (lf 14966882372) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956185273) (lf 9003074055346641010738) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1677893637) (lf 9150404794865009737744) (lf 1677893637) (lf 1677893637)) (node (lf 1614019) (lf 954858786031042606) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600452128) (lf 115457848393736) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8658034801) (lf 9003002015344788996178) (lf 8658034801) (lf 8658034801))) (node (node (lf 14832345237) (lf 95662612267032) (lf 14832345237) (lf 14832345237)) (node (lf 129207314800843) (lf 954873079682203720) (lf 129207314800843) (lf 129207314800843)) (node (lf 108807751456828358694338600) (lf 8707854071681992327180) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3375413))) (node (node (node (lf 11208351879) (lf 3424633) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 9150485866255372320796) (lf 1400875) (lf 1400875)) (node (lf 120410819158163) (lf 1062972116733624328) (lf 120410819158163) (lf 120410819158163)) (node (lf 8389599349) (lf 129753781469226) (lf 8389599349) (lf 8389599349))) (node (node (lf 13892706443) (lf 1008885487810838544) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957927) (lf 8265096200508301541416) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 15839518828) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599003) (lf 127555697705016) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159251) (lf 927820693310636048) (lf 12282159251) (lf 12282159251)) (node (lf 47834058006599) (lf 7600959378354602573878) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892581) (lf 8559955859918876213260) (lf 1892581) (lf 1892581)) (lf 3449251)) (node (node (lf 1826977) (lf 954873077803057176) (lf 1826977) (lf 1826977)) (node (lf 44535388872717) (lf 113257214492748) (lf 44535388872717) (lf 44535388872717)) (node (lf 8255266891) (lf 9932505108) (lf 8255266891) (lf 8255266891)) (lf 3522875))) (node (node (node (lf 92918464454791) (lf 3383707) (lf 92918464454791) (lf 92918464454791)) (node (lf 164933992316940) (lf 954848890426392604) (lf 164933992316940) (lf 164933992316940)) (node (lf 64327672045637) (lf 1004411578487455764) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135041812513980628) (lf 909834881834975280) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 82209907429036952849072136) (lf 9297861653864642740240) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639513) (lf 1134999473396514856) (lf 8120639513) (lf 8120639513)) (node (lf 53332555702301) (lf 81372987424776) (lf 53332555702301) (lf 53332555702301)) (node (lf 16980599021) (lf 8707800059272789360708) (lf 16980599021) (lf 16980599021))) (node (node (lf 3959660571) (lf 9298113855443775946768) (lf 3959660571) (lf 3959660571)) (node (lf 57729259987013) (lf 9150539923744552026166) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906709733) (lf 936825693676109836) (lf 15906709733) (lf 15906709733)) (lf 3490073)) (node (node (lf 1319069) (lf 981901273039798296) (lf 1319069) (lf 1319069)) (node (lf 114912858300615) (lf 1135026961187029068) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389533805) (lf 8707773011286746021908) (lf 8389533805) (lf 8389533805)) (lf 3359055)))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 1138823) (lf 1138823)) (node (lf 100616656707719) (lf 8264898035527627112476) (lf 100616656707719) (lf 100616656707719)) (node (lf 62127843418185) (lf 8265123246295321624660) (lf 62127843418185) (lf 62127843418185)) (node (lf 1076488969238724782) (lf 11140464678) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1155085) (lf 7516741656) (lf 1155085) (lf 1155085)) (node (lf 62125695688721) (lf 783718699239850024) (lf 62125695688721) (lf 62125695688721)) (node (lf 65426781003847) (lf 1826864) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528306077753) (lf 1062970465587003440) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013707411) (lf 8264925050528321617936) (lf 12013707411) (lf 12013707411)) (node (lf 2072733) (lf 9150485876150976970798) (lf 2072733) (lf 2072733)) (node (lf 1135030266232471708) (lf 107761266884616) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2105567) (lf 120959835799626) (lf 2105567) (lf 2105567))) (node (node (lf 10478164982626875817996) (lf 900812289282998296) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1044945627757707400) (lf 1135009369001164858) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15503777959) (lf 8707754992490189996044) (lf 15503777959) (lf 15503777959)) (lf 3391789))) (node (node (node (lf 1155205) (lf 3285391) (lf 1155205) (lf 1155205)) (node (lf 10920724719606218145800) (lf 7822239228152575868956) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 123159329751184) (lf 1117015860944175200) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577896691) (lf 8560090984400371990570) (lf 16577896691) (lf 16577896691))) (node (node (lf 85771571798148) (lf 136352529055856) (lf 85771571798148) (lf 85771571798148)) (node (lf 7852204083) (lf 900812291967615016) (lf 7852204083) (lf 7852204083)) (node (lf 67626206978131) (lf 1062972120894373958) (lf 67626206978131) (lf 67626206978131)) (node (lf 1121531563521933496) (lf 8707746009480191049784) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 117108525670533) (lf 7600896307069098344464) (lf 117108525670533) (lf 117108525670533)) (node (lf 1613893) (lf 9150566940944269787182) (lf 1613893) (lf 1613893)) (node (lf 1013431976714698912) (lf 129751499767816) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 17249050849) (lf 129757942218856) (lf 17249050849) (lf 17249050849))) (node (node (lf 270359) (lf 1008901980485435416) (lf 270359) (lf 270359)) (node (lf 1053955576127045770) (lf 8265105225299742343240) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136904835915945) (lf 747678905225494548) (lf 136904835915945) (lf 136904835915945)) (lf 3522869))) (node (node (node (lf 13356032135) (lf 3539321) (lf 13356032135) (lf 13356032135)) (node (lf 102816082649227) (lf 981870486714155036) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056162730178) (lf 1004417075508805644) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8389566549) (lf 828760191729549360) (lf 8389566549) (lf 8389566549))) (node (node (lf 26939175854093) (lf 6198808649475800924176) (lf 26939175854093) (lf 26939175854093)) (node (lf 828762948696850582) (lf 8265105207707556298792) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725987057755) (lf 1099008059235991647) (lf 68725987057755) (lf 68725987057755)) (node (lf 9298289549712696230074) (lf 9003056044246666379320) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429905047) (lf 79172354015248) (lf 14429905047) (lf 14429905047)) (node (lf 98531217785703672605851654) (lf 9298059833138968330294) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925351) (lf 6789149493632830849036) (lf 1925351) (lf 1925351)) (lf 3293449)) (node (node (lf 1237135) (lf 113254932774936) (lf 1237135) (lf 1237135)) (node (lf 51132458639373) (lf 1008922871206674508) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906726059) (lf 1098959680723877908) (lf 15906726059) (lf 15906726059)) (lf 3195205))) (node (node (node (lf 900799099506311300) (lf 3506559) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 91276186993368266130636814) (lf 8265105201110486532124) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12544308438262509764628) (lf 1004423673115541524) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8121147447) (lf 1044942872669356080) (lf 8121147447) (lf 8121147447))) (node (node (lf 88520417976457) (lf 756683907336044560) (lf 88520417976457) (lf 88520417976457)) (node (lf 16711622825) (lf 7822239238048180518958) (lf 16711622825) (lf 16711622825)) (node (lf 68725718556701) (lf 765686706665242632) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980549869) (lf 9002956971651933814852) (lf 16980549869) (lf 16980549869))) (node (node (lf 6107389979) (lf 9150566924451595370512) (lf 6107389979) (lf 6107389979)) (node (lf 57729259986953) (lf 1116992771199991862) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676933) (lf 1062926485121531916) (lf 15906676933) (lf 15906676933)) (lf 3391773)) (node (node (lf 1843361) (lf 1135023662652096536) (lf 1843361) (lf 1843361)) (node (lf 113813078204559) (lf 136347495825484) (lf 113813078204559) (lf 113813078204559)) (node (lf 138554371817700) (lf 8117513229723985657876) (lf 138554371817700) (lf 138554371817700)) (lf 3490127)))) (node (node (node (node (lf 873778601320824964) (lf 3490145) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1035923583082487942) (lf 6715398554930970476572) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 62127843418129) (lf 1008922872280514644) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129454063665) (lf 8707691956389057855526) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1946296333) (lf 1116999920441557020) (lf 1946296333) (lf 1946296333)) (node (lf 62125695639569) (lf 9150368779262130241576) (lf 62125695639569) (lf 62125695639569)) (node (lf 12618104422856248573974) (lf 1004418177570586674) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872496543863466164280) (lf 1099008059235991600) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013756563) (lf 6863008529720864587792) (lf 12013756563) (lf 12013756563)) (node (lf 516143) (lf 1008901980485681198) (lf 516143) (lf 516143)) (node (lf 778327) (lf 7674737322161552801800) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 9003074068540780544074) (lf 2023663) (lf 2023663))) (node (node (lf 10537361549) (lf 963862685005709336) (lf 10537361549) (lf 10537361549)) (node (lf 50033081294923) (lf 1008916274136842312) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642341) (lf 7748569336651822268428) (lf 66528037642341) (lf 66528037642341)) (lf 3522861))) (node (node (node (lf 1105927) (lf 3457393) (lf 1105927) (lf 1105927)) (node (lf 15637749927) (lf 7822257242551085383708) (lf 15637749927) (lf 15637749927)) (node (lf 50033618231379) (lf 1826879) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 101166478721066) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301723147) (lf 819734300642705424) (lf 5301723147) (lf 5301723147)) (node (lf 169332575764530) (lf 954855485617045544) (lf 169332575764530) (lf 169332575764530)) (node (lf 104576584825608357357895706) (lf 1099000918181838922) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615731) (lf 111063023042616) (lf 8389615731) (lf 8389615731))) (node (node (lf 116558232961156) (lf 9150422809263519252496) (lf 116558232961156) (lf 116558232961156)) (node (lf 97926681115941660810297348) (lf 9298167915131978907694) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 6124985642184786214924) (lf 843877) (lf 843877)) (node (lf 2105569) (lf 9003074085033454960744) (lf 2105569) (lf 2105569))) (node (node (lf 221207) (lf 100060658843672) (lf 221207) (lf 221207)) (node (lf 51132458688581) (lf 1008916275210747976) (lf 51132458688581) (lf 51132458688581)) (node (lf 136904835670185) (lf 7231889370199221420052) (lf 136904835670185) (lf 136904835670185)) (lf 3473719))) (node (node (node (lf 22541666230281) (lf 3375485) (lf 22541666230281) (lf 22541666230281)) (node (lf 128654538793098) (lf 1134992876326453276) (lf 128654538793098) (lf 128654538793098)) (node (lf 8929206034056095482002) (lf 1062926485121654796) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664576213) (lf 990889780730806320) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 26939175837705) (lf 7379400270195359711248) (lf 26939175837705) (lf 26939175837705)) (node (lf 1107986125593821334) (lf 8265123222106065813544) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 51133398294557) (lf 630578717843881992) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658419804) (lf 8560181070686570725444) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 84626873552489231146975240) (lf 7896134284241535614992) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 127008023060679) (lf 981884780365316150) (lf 127008023060679) (lf 127008023060679)) (node (lf 1089999768121016514) (lf 6789167508031340363788) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3440913)) (node (node (lf 1318945) (lf 123151745384472) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 981902372551442508) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 8707691946493453205524) (lf 16846250155) (lf 16846250155)) (lf 3342661))) (node (node (node (lf 1138699) (lf 756683906732064784) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 981870488190664732) (lf 96218744414351) (lf 96218744414351)) (node (lf 117112149942421) (lf 1004423674323501094) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130803) (lf 1062958370958917680) (lf 16712130803) (lf 16712130803))) (node (node (lf 7674566190327676371080) (lf 8043537100045640073232) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11585104751532957909034) (lf 9297978763947629002798) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123709890977949) (lf 801715503818473480) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056891) (lf 134153572876356) (lf 1056891) (lf 1056891))) (node (node (lf 14698127515) (lf 1116971880479064080) (lf 14698127515) (lf 14698127515)) (node (lf 57729796874249) (lf 981886979388571706) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876165) (lf 7305739392490930634764) (lf 1876165) (lf 1876165)) (lf 3522845)) (node (node (lf 15369314437) (lf 123152819290136) (lf 15369314437) (lf 15369314437)) (node (lf 8781650092016033906830) (lf 8265096221399022469198) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16913375460) (lf 127553281785876) (lf 16913375460) (lf 16913375460)) (lf 3342675))))) (node (node (node (node (node (lf 286725) (lf 3473751) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 6420223628153316507676) (lf 1368103) (lf 1368103)) (node (lf 44535523155985) (lf 9150593980134220103758) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584210991) (lf 9003001981259928535060) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624254603) (lf 107212048302096) (lf 13624254603) (lf 13624254603)) (node (lf 130853629149326) (lf 9298167905236374257692) (lf 130853629149326) (lf 130853629149326)) (node (lf 1098999269653364932) (lf 1062942977796333610) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880247) (lf 990906273405468720) (lf 16577880247) (lf 16577880247))) (node (node (lf 1812111379) (lf 6715398548333900709904) (lf 1812111379) (lf 1812111379)) (node (lf 16845856947) (lf 9150422825756193669166) (lf 16845856947) (lf 16845856947)) (node (lf 139103322218653) (lf 1044909887320358920) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007711) (lf 9003074065242245660740) (lf 1007711) (lf 1007711))) (node (node (lf 14698373275) (lf 900805692213133336) (lf 14698373275) (lf 14698373275)) (node (lf 114912455614601) (lf 927843785336537146) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577798375) (lf 9002839847275296391180) (lf 16577798375) (lf 16577798375)) (lf 3522847))) (node (node (node (lf 4630618117) (lf 3228003) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663433) (lf 7822203199355556839452) (lf 26940786663433) (lf 26940786663433)) (node (lf 123709085573321) (lf 9298276022413756923988) (lf 123709085573321) (lf 123709085573321)) (node (lf 111225898279995991730552880) (lf 828755793683021866) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 86321394720907) (lf 138546787221539) (lf 86321394720907) (lf 86321394720907)) (node (lf 133603213631667) (lf 837761894768394280) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108007568553951430) (lf 14966784056) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775456441) (lf 127555295051826) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1946329107) (lf 7896026197850478526480) (lf 1946329107) (lf 1946329107)) (node (lf 581699) (lf 7896161322331974303790) (lf 581699) (lf 581699)) (node (lf 1827023) (lf 8117504215927661133832) (lf 1827023) (lf 1827023)) (node (lf 8658067577) (lf 120960372670546) (lf 8658067577) (lf 8658067577))) (node (node (lf 14832378013) (lf 819750793317302296) (lf 14832378013) (lf 14832378013)) (node (lf 99740291233317385855918146) (lf 8265069196502723313736) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 66527500509225) (lf 127552744914956) (lf 66527500509225) (lf 66527500509225)) (lf 3506479))) (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (node (lf 15637881001) (lf 7896107269240841109532) (lf 15637881001) (lf 15637881001)) (node (lf 133605092925651) (lf 1004410478170505224) (lf 133605092925651) (lf 133605092925651)) (node (lf 9224480056519836713138) (lf 8707746001783609655338) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745239183) (lf 954842291477086224) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855654) (lf 1134999473396219944) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8191345281055680184474) (lf 1062972121699680338) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114248065300118170422165562) (lf 115461069619256) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 5838675991) (lf 900799097828081680) (lf 5838675991) (lf 5838675991)) (node (lf 1026930679425286276) (lf 7822257256844736544822) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 942147) (lf 7453151215494289850380) (lf 942147) (lf 942147)) (lf 3252619)) (node (node (lf 1319067) (lf 954865381221548056) (lf 1319067) (lf 1319067)) (node (lf 59928551710733) (lf 954876376337989708) (lf 59928551710733) (lf 59928551710733)) (node (lf 1117020815994978472) (lf 801722100888240148) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3440955))) (node (node (node (lf 79791760605864921497911300) (lf 3506557) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7315267597) (lf 7896161312436369653788) (lf 7315267597) (lf 7315267597)) (node (lf 64327135158341) (lf 122605479002132) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982863588) (lf 990893079265738800) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 82209907356971112272592904) (lf 8264843985735028801552) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 66524279136281) (lf 9150593959243499175976) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057749) (lf 666607514862911496) (lf 68725987057749) (lf 68725987057749)) (node (lf 14020102025498824900700) (lf 114362363281476) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10330428900450345582600) (lf 8265096187314162008080) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8486466157489704943750) (lf 927841586313281590) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852630117) (lf 801717702841729036) (lf 7852630117) (lf 7852630117)) (lf 3408153)) (node (node (lf 6509830169) (lf 1008919572671741976) (lf 6509830169) (lf 6509830169)) (node (lf 100948774286038799349235726) (lf 1008926169741606988) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315742797) (lf 8560172037099036901396) (lf 7315742797) (lf 7315742797)) (lf 3162443)))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1138821) (lf 1138821)) (node (lf 100617059377319) (lf 7822176177757792567324) (lf 100617059377319) (lf 100617059377319)) (node (lf 53331750412305) (lf 963886876006727764) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040911055) (lf 8707628905994274553894) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624369291) (lf 116553870237720) (lf 13624369291) (lf 13624369291)) (node (lf 3288719377) (lf 6715398561528040243240) (lf 3288719377) (lf 3288719377)) (node (lf 9003002017000365523092) (lf 122609103093808) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2039929) (lf 15570108464) (lf 2039929) (lf 2039929))) (node (node (lf 5570453523) (lf 7600842263873569800208) (lf 5570453523) (lf 5570453523)) (node (lf 1532061) (lf 8043681231726390607918) (lf 1532061) (lf 1532061)) (node (lf 9298167940976811344028) (lf 7305793433487435923464) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2105595) (lf 129755660517446) (lf 2105595) (lf 2105595))) (node (node (lf 10477894764999764770828) (lf 1116978477548142616) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1044949476249747652) (lf 1008908578629353530) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040911015) (lf 8117450174931155845132) (lf 16040911015) (lf 16040911015)) (lf 3457321))) (node (node (node (lf 1122437) (lf 3309929) (lf 1122437) (lf 1122437)) (node (lf 31339370061833) (lf 9150368772665060474908) (lf 31339370061833) (lf 31339370061833)) (node (lf 123159329751240) (lf 9298167939321234718810) (lf 123159329751240) (lf 123159329751240)) (node (lf 7852679219) (lf 1098971775351783466) (lf 7852679219) (lf 7852679219))) (node (node (lf 79174300680324) (lf 116555749425219) (lf 79174300680324) (lf 79174300680324)) (node (lf 133053122240658) (lf 900812289551695912) (lf 133053122240658) (lf 133053122240658)) (node (lf 9076798001593970114710) (lf 1004423676336767044) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284712) (lf 7453367412465659838520) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5704458261) (lf 9297978747454954586128) (lf 5704458261) (lf 5704458261)) (node (lf 1630403) (lf 9150539919346505515054) (lf 1630403) (lf 1630403)) (node (lf 12987084341976450695200) (lf 9002956938666584981512) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034785) (lf 9003056058540317540434) (lf 8658034785) (lf 8658034785))) (node (node (lf 14832345229) (lf 927837185984806936) (lf 14832345229) (lf 14832345229)) (node (lf 120410416439435) (lf 9150539933640156676168) (lf 120410416439435) (lf 120410416439435)) (node (lf 108807751488355205487591464) (lf 8707908114877520871436) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3391797))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (node (lf 3959808043) (lf 927827290380402716) (lf 3959808043) (lf 3959808043)) (node (lf 133605361377491) (lf 1099000913752653832) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121131109) (lf 134151828045866) (lf 8121131109) (lf 8121131109))) (node (node (lf 11745222791) (lf 79172353589264) (lf 11745222791) (lf 11745222791)) (node (lf 101717107859607) (lf 954855487496159272) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 16376389748) (lf 1810525) (lf 1810525)) (node (lf 16846315739) (lf 129754720993336) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642899) (lf 954842291477512208) (lf 14429642899) (lf 14429642899)) (node (lf 56630151028807) (lf 8265042165009354391606) (lf 56630151028807) (lf 56630151028807)) (node (lf 1925349) (lf 8707529812508821061644) (lf 1925349) (lf 1925349)) (lf 3383707)) (node (node (lf 1269911) (lf 1008916274136809496) (lf 1269911) (lf 1269911)) (node (lf 59929625501773) (lf 1135020364117164108) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040960235) (lf 990873288056373268) (lf 16040960235) (lf 16040960235)) (lf 3350935))) (node (node (node (lf 92918464454789) (lf 3408255) (lf 92918464454789) (lf 92918464454789)) (node (lf 1433647) (lf 9150539909450900865052) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 1004413777510744084) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135043461982748884) (lf 936856480001851440) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 82209907429036952849055752) (lf 6420223621556246741008) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 66524279021593) (lf 9298275998224501112872) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725987057693) (lf 8707529810309797806088) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599005) (lf 115461874925636) (lf 16980599005) (lf 16980599005))) (node (node (lf 6107144219) (lf 963849492611383312) (lf 6107144219) (lf 6107144219)) (node (lf 40136939708425) (lf 963870383332311094) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443580645) (lf 9395634188) (lf 16443580645) (lf 16443580645)) (lf 3522841)) (node (node (lf 15100813469) (lf 1008922871206674456) (lf 15100813469) (lf 15100813469)) (node (lf 131405666967755) (lf 123152819290188) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584194637) (lf 8560226080294565445652) (lf 7584194637) (lf 7584194637)) (lf 3408207)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 756690506821730332) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535388905489) (lf 981901274516242516) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129722695761) (lf 1062940778772693030) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1140957195) (lf 13087146008) (lf 1140957195) (lf 1140957195)) (node (lf 3288670225) (lf 7822203205952626606120) (lf 3288670225) (lf 3288670225)) (node (lf 47834326425623) (lf 122610311200816) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872528070710259515496) (lf 1098999263142838320) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14161191059) (lf 783705507516235792) (lf 14161191059) (lf 14161191059)) (node (lf 16912957596) (lf 9298059828740921819182) (lf 16912957596) (lf 16912957596)) (node (lf 1826911) (lf 8560172030501967134728) (lf 1826911) (lf 1826911)) (node (lf 2056439) (lf 129755928952906) (lf 2056439) (lf 2056439))) (node (node (lf 10478164980977407000588) (lf 92364077334552) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1044949476249747592) (lf 954873077803089992) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1908841) (lf 111060070252556) (lf 1908841) (lf 1908841)) (lf 3440941))) (node (node (node (lf 13221601413) (lf 3375473) (lf 13221601413) (lf 13221601413)) (node (lf 10920940896786848227336) (lf 819740901605031964) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1008921229322158224) (lf 1135030259722092640) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16846332147) (lf 8707664936990316838954) (lf 16846332147) (lf 16846332147))) (node (node (lf 1171471) (lf 702640708586242064) (lf 1171471) (lf 1171471)) (node (lf 7852154901) (lf 9150485872852442087464) (lf 7852154901) (lf 7852154901)) (node (lf 67626206978123) (lf 1004417079669555274) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153058410315186360) (lf 9002893914660080746552) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 85771907383428) (lf 7822257235954015617040) (lf 85771907383428) (lf 85771907383428)) (node (lf 46734412161093) (lf 9298140893534214635566) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564941984) (lf 134149546344456) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105597) (lf 134155988795496) (lf 2105597) (lf 2105597))) (node (node (lf 270351) (lf 95665028186136) (lf 270351) (lf 270351)) (node (lf 1053962173196812426) (lf 963880278936961096) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 128108608430249) (lf 8707610881700160389140) (lf 128108608430249) (lf 128108608430249)) (lf 3359031))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 129205167055019) (lf 1008892084881031196) (lf 129205167055019) (lf 129205167055019)) (node (lf 8043744303020015894674) (lf 1004418175020449804) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 112434676557187077582389332) (lf 882803388063301680) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 26939175854089) (lf 6420169578360718196752) (lf 26939175854089) (lf 26939175854089)) (node (lf 1107986675685277862) (lf 963862686750916648) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332555816989) (lf 1099008066416705644) (lf 53332555816989) (lf 53332555816989)) (node (lf 2072701) (lf 9003074058645175894072) (lf 2072701) (lf 2072701))) (node (node (lf 963870385950048390) (lf 1116971880478769168) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 98531217821732469624815622) (lf 927841584031563830) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 91268860657676) (lf 1990887) (lf 1990887)) (lf 3326217)) (node (node (lf 1826967) (lf 116553870311448) (lf 1826967) (lf 1826967)) (node (lf 59928551661581) (lf 116555749425228) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 7231952420594004721684) (lf 16040943819) (lf 16040943819)) (lf 3227973))) (node (node (node (lf 900812293645844612) (lf 3539327) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 91277957943850287122169894) (lf 963856089681149980) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134705007206611) (lf 1062972117538930708) (lf 134705007206611) (lf 134705007206611)) (node (lf 7986896951) (lf 1062957271447273520) (lf 7986896951) (lf 7986896951))) (node (node (lf 114908697043081) (lf 7600815242275805528080) (lf 114908697043081) (lf 114908697043081)) (node (lf 136351858475176) (lf 8264961095818015064110) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725718491165) (lf 6567806576947399835656) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980549853) (lf 120959433146436) (lf 16980549853) (lf 16980549853))) (node (node (lf 85232590957988797898440714) (lf 1008885488885170192) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 57729796874309) (lf 1135007169977909302) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941733) (lf 1098955282677366796) (lf 1941733) (lf 1941733)) (lf 3440925)) (node (node (lf 319523) (lf 117655261069336) (lf 319523) (lf 319523)) (node (lf 8191291231262545068174) (lf 138546787516492) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 138554371817700) (lf 8707809040083765051412) (lf 138554371817700) (lf 138554371817700)) (lf 3539279)))) (node (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 1035927981128999046) (lf 6862972507520915324956) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 62128917192777) (lf 9150593983432754987092) (lf 62128917192777) (lf 62128917192777)) (node (lf 111225898279995991999184976) (lf 127554489745446) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 42333143965709) (lf 107213658914856) (lf 42333143965709) (lf 42333143965709)) (node (lf 11216124826914795094032) (lf 9297942731852075089960) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804116164807) (lf 14966734898) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259417144) (lf 101167015591986) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161240211) (lf 7379517363785671557136) (lf 14161240211) (lf 14161240211)) (node (lf 1515681) (lf 95665028431918) (lf 1515681) (lf 1515681)) (node (lf 778319) (lf 108860778528776) (lf 778319) (lf 778319)) (node (lf 2023647) (lf 8707809073069113884752) (lf 2023647) (lf 2023647))) (node (node (lf 14832345243) (lf 1008898681950502936) (lf 14832345243) (lf 14832345243)) (node (lf 43435877294091) (lf 109958679593032) (lf 43435877294091) (lf 43435877294091)) (node (lf 66527500738633) (lf 8117504218126684389388) (lf 66527500738633) (lf 66527500738633)) (lf 3359023))) (node (node (node (lf 2617319431) (lf 3482023) (lf 2617319431) (lf 2617319431)) (node (lf 101716168335497) (lf 837755300114546716) (lf 101716168335497) (lf 101716168335497)) (node (lf 102158438020456222141603906) (lf 129757338239039) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880243) (lf 8560118005998136262698) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723143) (lf 837748699420622864) (lf 5301723143) (lf 5301723143)) (node (lf 1387172460663029780) (lf 981877083783921704) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 121510733439179) (lf 14966980688) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615723) (lf 8707773031077955321912) (lf 8389615723) (lf 8389615723))) (node (node (lf 954848892909928580) (lf 9297996761853464100880) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 97926681115943859833552900) (lf 1116988373153480750) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942181) (lf 666609713886167052) (lf 942181) (lf 942181)) (lf 3162371)) (node (node (lf 221199) (lf 954863182198259736) (lf 221199) (lf 221199)) (node (lf 59928551710789) (lf 9150593976835685220424) (lf 59928551710789) (lf 59928551710789)) (node (lf 1117020816129425608) (lf 7453250299084138692628) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3506487))) (node (node (node (lf 40133852274697) (lf 3391869) (lf 40133852274697) (lf 40133852274697)) (node (lf 128655344099466) (lf 7822347314543632957468) (lf 128655344099466) (lf 128655344099466)) (node (lf 1744981) (lf 1062926485121916940) (lf 1744981) (lf 1744981)) (node (lf 139104933028069) (lf 1044932977064558640) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 44531361882121) (lf 702640711807500304) (lf 44531361882121) (lf 44531361882121)) (node (lf 1515577) (lf 981877085260431400) (lf 1515577) (lf 1515577)) (node (lf 68725718605901) (lf 6789032397843495747592) (lf 68725718605901) (lf 68725718605901)) (node (lf 14020102025499227619436) (lf 8707755023276515573828) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10330320810210796666888) (lf 8265069165716397735952) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8486466157489772093634) (lf 1008906378532192310) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1876069) (lf 7231889365801174908940) (lf 1876069) (lf 1876069)) (lf 3457297)) (node (node (lf 2214830105) (lf 7516815384) (lf 2214830105) (lf 2214830105)) (node (lf 44535523139655) (lf 1008923970718318668) (lf 44535523139655) (lf 44535523139655)) (node (lf 15772246187) (lf 9002839851673342902292) (lf 15772246187) (lf 15772246187)) (lf 3162439))) (node (node (node (lf 5033385995) (lf 878294295977984016) (lf 5033385995) (lf 5033385995)) (node (lf 131403384971431) (lf 9150566931048665137180) (lf 131403384971431) (lf 131403384971431)) (node (lf 134705007206597) (lf 1062972118746890278) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130791) (lf 13556596784) (lf 16712130791) (lf 16712130791))) (node (node (lf 936836693155233932) (lf 8264898028930557345808) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 11585104751532957909018) (lf 7379535394676855488558) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103053766869) (lf 882780298319101960) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056887) (lf 8707854102468317904964) (lf 1056887) (lf 1056887))) (node (node (lf 12550627475) (lf 1134986279256981520) (lf 12550627475) (lf 12550627475)) (node (lf 12101532530700077023240) (lf 1008908577555447866) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7047274567) (lf 7453313345080875483148) (lf 7047274567) (lf 7047274567)) (lf 3359007)) (node (node (lf 1376388) (lf 1117015860944044056) (lf 1376388) (lf 1376388)) (node (lf 1712209) (lf 954876378217087054) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 129752305074196) (lf 1957999) (lf 1957999)) (lf 3490133))))) (node (node (node (node (node (lf 155655) (lf 3490135) (lf 155655) (lf 155655)) (node (lf 30239724216359) (lf 7379454319987958022172) (lf 30239724216359) (lf 30239724216359)) (node (lf 53331750412361) (lf 1117005965339525198) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449731119) (lf 8707908119275567382548) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 1116971880478433296) (lf 11476787339) (lf 11476787339)) (node (lf 130853629116558) (lf 1116978477548830748) (lf 130853629116558) (lf 130853629116558)) (node (lf 990909030104334484) (lf 1098971775352168490) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577781943) (lf 1044949469739221040) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 6862972500923845558288) (lf 3422724115) (lf 3422724115)) (node (lf 12550758555) (lf 900815588086579246) (lf 12550758555) (lf 12550758555)) (node (lf 139103053717661) (lf 1062924286098276360) (lf 139103053717661) (lf 139103053717661)) (node (lf 974959) (lf 114362497499206) (lf 974959) (lf 974959))) (node (node (lf 1286173) (lf 85767007469592) (lf 1286173) (lf 1286173)) (node (lf 128107132035269) (lf 8265096210403906191418) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 7453367388276404027404) (lf 15638257863) (lf 15638257863)) (lf 3162407))) (node (node (node (lf 4630683653) (lf 3309923) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128487) (lf 8043564128240474112028) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912858284177) (lf 9150593984532266614870) (lf 114912858284177) (lf 114912858284177)) (node (lf 111225898279994892218925104) (lf 882798990016774186) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 86321394720901) (lf 138551552344140) (lf 86321394720901) (lf 86321394720901)) (node (lf 133602945163411) (lf 7822257249148155150376) (lf 133602945163411) (lf 133602945163411)) (node (lf 999917328870719638) (lf 1062972119954849848) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141303956283625) (lf 134152364916786) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1946361877) (lf 8264961079325340647440) (lf 1946361877) (lf 1946361877)) (node (lf 614467) (lf 8043735274921919152174) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 8560226073697495678984) (lf 1843297) (lf 1843297)) (node (lf 8658067569) (lf 129756465823826) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537312397) (lf 837765192095219736) (lf 10537312397) (lf 10537312397)) (node (lf 99740291179273090748661770) (lf 927851481917931592) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108807751488355205487820872) (lf 129751768203276) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3522863))) (node (node (node (lf 11208302727) (lf 3375481) (lf 11208302727) (lf 11208302727)) (node (lf 15637749897) (lf 8265042150715703230492) (lf 15637749897) (lf 15637749897)) (node (lf 118211795902611) (lf 14966390792) (lf 118211795902611) (lf 118211795902611)) (node (lf 2007157) (lf 114360618450986) (lf 2007157) (lf 2007157))) (node (node (lf 13892722831) (lf 963849490866044944) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407855638) (lf 927833889731887144) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 14967079004) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599027) (lf 9002956965054864048184) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838659603) (lf 9150485859658302554128) (lf 5838659603) (lf 5838659603)) (node (lf 1026937276495052932) (lf 837769593765707830) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 942115) (lf 81373255860236) (lf 942115) (lf 942115)) (lf 3293443)) (node (node (lf 1319063) (lf 102262098051096) (lf 1319063) (lf 1319063)) (node (lf 51132727140421) (lf 981897974504865868) (lf 51132727140421) (lf 51132727140421)) (node (lf 1925227) (lf 828743699055116308) (lf 1925227) (lf 1925227)) (lf 3473723))) (node (node (node (lf 79791760605869319544422404) (lf 3539325) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 164933992316970) (lf 8043735265026314502172) (lf 164933992316970) (lf 164933992316970)) (node (lf 46734814781461) (lf 1004400583371014164) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982863572) (lf 1062950674377408560) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 82209907429028706310520840) (lf 702640714223419408) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 3825541145) (lf 9298167911833444024360) (lf 3825541145) (lf 3825541145)) (node (lf 53332555767837) (lf 7231790284410349322248) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067245805) (lf 8117504248913009967172) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1269787) (lf 954842293356625936) (lf 1269787) (lf 1269787)) (node (lf 1646665) (lf 8265096208204882935862) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 828739301008605196) (lf 7315693637) (lf 7315693637)) (lf 3424537)) (node (node (lf 6509830161) (lf 113257214492696) (lf 6509830161) (lf 6509830161)) (node (lf 100949364644900102929465358) (lf 119854284357708) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194661) (lf 8707745989688981749780) (lf 7584194661) (lf 7584194661)) (lf 3342667)))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 1204357) (lf 1204357)) (node (lf 96218610196615) (lf 7895963154052764991516) (lf 96218610196615) (lf 96218610196615)) (node (lf 62127843434513) (lf 9150548947436481200212) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911023) (lf 801731996492890150) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624500363) (lf 116561319460888) (lf 13624500363) (lf 13624500363)) (node (lf 7583703087) (lf 6862972514117985091624) (lf 7583703087) (lf 7583703087)) (node (lf 1098999269653250196) (lf 122609640030256) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 66528440295481) (lf 15838576688) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10134659219) (lf 7822203192758487072784) (lf 10134659219) (lf 10134659219)) (node (lf 2072763) (lf 8265042160611307880494) (lf 2072763) (lf 2072763)) (node (lf 1135030266232520860) (lf 7674728314962298044424) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105591) (lf 8707908146763358076998) (lf 2105591) (lf 2105591))) (node (node (lf 85837127537679366701088780) (lf 783718697226534936) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 936859236700815496) (lf 9150593969139103825978) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16577781959) (lf 8707745985290935238668) (lf 16577781959) (lf 16577781959)) (lf 3522857))) (node (node (node (lf 13221568645) (lf 3244397) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128457) (lf 7379517370382741323804) (lf 57727649128457) (lf 57727649128457)) (node (lf 1008921229322158224) (lf 1117012562409291866) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8255332435) (lf 7305712387385840779306) (lf 8255332435) (lf 8255332435))) (node (node (lf 85771571798154) (lf 1117009268907638868) (lf 85771571798154) (lf 85771571798154)) (node (lf 133053390676114) (lf 7822320299542938452008) (lf 133053390676114) (lf 133053390676114)) (node (lf 1794139) (lf 1099000917779185732) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360888) (lf 7748515317645549535288) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5704491029) (lf 7379535378184181071888) (lf 5704491029) (lf 5704491029)) (node (lf 1663171) (lf 9298113871936450363438) (lf 1663171) (lf 1663171)) (node (lf 106390194929471084095471648) (lf 120955406614536) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8657969249) (lf 129757136912476) (lf 8657969249) (lf 8657969249))) (node (node (lf 8117288054694580748428) (lf 954858784151683096) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1053962173398212802) (lf 9298113886230101524552) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 108807751488355205353373736) (lf 9003056020057410568204) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3424565))) (node (node (node (lf 11208417415) (lf 3473785) (lf 11208417415) (lf 11208417415)) (node (lf 3959775243) (lf 954848888547278876) (lf 3959775243) (lf 3959775243)) (node (lf 133605092909203) (lf 1004384090159480844) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121131093) (lf 8707908131370195288106) (lf 8121131093) (lf 8121131093))) (node (node (lf 13892968591) (lf 1116971880478343184) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669479) (lf 9150539916047970631720) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555817045) (lf 1062972122370768988) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846250203) (lf 134152767569976) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159239) (lf 981863889644388368) (lf 12282159239) (lf 12282159239)) (node (lf 56630687948871) (lf 900819988549009462) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990885) (lf 9002677717688710758412) (lf 1990885) (lf 1990885)) (lf 3178761)) (node (node (lf 1269903) (lf 109958679560216) (lf 1269903) (lf 1269903)) (node (lf 51132727140365) (lf 963886874261880908) (lf 51132727140365) (lf 51132727140365)) (node (lf 16846266603) (lf 1044916484390125588) (lf 16846266603) (lf 16846266603)) (lf 3547567))) (node (node (node (lf 110512261111941) (lf 3441023) (lf 110512261111941) (lf 110512261111941)) (node (lf 26941189349415) (lf 9298113862040845713436) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327672045589) (lf 1004418175557320724) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023543) (lf 13153894448) (lf 2023543) (lf 2023543))) (node (node (lf 79724190736521) (lf 6715371526736136437776) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639145) (lf 7379517380278345973806) (lf 12416639145) (lf 12416639145)) (node (lf 68725718556749) (lf 9002677715489687502856) (lf 68725718556749) (lf 68725718556749)) (node (lf 17249050861) (lf 8117513256112264724548) (lf 17249050861) (lf 17249050861))) (node (node (lf 3959644179) (lf 9150548910053085855760) (lf 3959644179) (lf 3959644179)) (node (lf 57729796874311) (lf 1008906379606097974) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908965) (lf 990868890009862156) (lf 1908965) (lf 1908965)) (lf 3244315)) (node (node (lf 1319057) (lf 116555749425176) (lf 1319057) (lf 1319057)) (node (lf 114912858300559) (lf 1117015860944044108) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389501005) (lf 8707800032884510294036) (lf 8389501005) (lf 8389501005)) (lf 3440975)))) (node (node (node (node (lf 1204363) (lf 3440993) (lf 1204363) (lf 1204363)) (node (lf 100617059360903) (lf 9150341751067296202780) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192781) (lf 9150566961834990714964) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695729) (lf 1098969576328527910) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 42333143932939) (lf 85767007526940) (lf 42333143932939) (lf 42333143932939)) (node (lf 7583703081) (lf 8264925063722461151272) (lf 7583703081) (lf 7583703081)) (node (lf 12617996332616565440534) (lf 129757338239024) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 113643749955258445950943288) (lf 1062977062656868400) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013723795) (lf 9150368766067990708240) (lf 12013723795) (lf 12013723795)) (node (lf 516155) (lf 927837185985052718) (lf 516155) (lf 516155)) (node (lf 794719) (lf 8707745983091911983112) (lf 794719) (lf 794719)) (node (lf 2056431) (lf 134153975529546) (lf 2056431) (lf 2056431))) (node (node (lf 10478164982626875768844) (lf 927833887449874456) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1044949476249731208) (lf 963880277192048712) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 66528037642343) (lf 8117477196528920117260) (lf 66528037642343) (lf 66528037642343)) (lf 3457325))) (node (node (node (lf 1220741) (lf 3408241) (lf 1220741) (lf 1220741)) (node (lf 12416524455) (lf 9150404801462079504412) (lf 12416524455) (lf 12416524455)) (node (lf 123159329702032) (lf 9298276029010826690656) (lf 123159329702032) (lf 123159329702032)) (node (lf 16443662547) (lf 7231952432688632627242) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154255887) (lf 756683904919994384) (lf 3154255887) (lf 3154255887)) (node (lf 7852204053) (lf 9298059825442386935848) (lf 7852204053) (lf 7852204053)) (node (lf 67626072629275) (lf 14966931530) (lf 67626072629275) (lf 67626072629275)) (node (lf 1153058410180968632) (lf 108863999754296) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 954848892909928580) (lf 8264979093723850162192) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 97926681115943860034904130) (lf 1008901981559586862) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9445746397716005126304) (lf 8707908112678497615880) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 17249018081) (lf 134156257230956) (lf 17249018081) (lf 17249018081))) (node (node (lf 516129) (lf 1116988373152940056) (lf 516129) (lf 516129)) (node (lf 8634058124478159274122) (lf 9150548940839411433544) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136904835899593) (lf 765693303735009300) (lf 136904835899593) (lf 136904835899593)) (lf 3408183))) (node (node (node (lf 13745036271623) (lf 3219847) (lf 13745036271623) (lf 13745036271623)) (node (lf 102266259726474) (lf 85769423781916) (lf 102266259726474) (lf 102266259726474)) (node (lf 8929188018558074372242) (lf 14966423564) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028083) (lf 945853783786012720) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 44531361898505) (lf 6715317483540607893520) (lf 44531361898505) (lf 44531361898505)) (node (lf 1107986675685277846) (lf 9150548923247225389096) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 51133398294605) (lf 5460866824533992112136) (lf 51133398294605) (lf 51133398294605)) (node (lf 68727732019293) (lf 7674737355146901635140) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 18143619751945) (lf 1134986279256686608) (lf 18143619751945) (lf 18143619751945)) (node (lf 118211393167559) (lf 954863182198439990) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990891) (lf 8707610877302113878028) (lf 1990891) (lf 1990891)) (lf 3375377)) (node (node (lf 1826959) (lf 117653516156952) (lf 1826959) (lf 1826959)) (node (lf 59929625468941) (lf 1117009263874179148) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943787) (lf 7748461254658811691028) (lf 16040943787) (lf 16040943787)) (lf 3260741))) (node (node (node (lf 900812294115631238) (lf 107212047581200) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 91277957943850287122169870) (lf 9150548916650155622428) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510330785941) (lf 1099000914557960212) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986798647) (lf 1098986069003108400) (lf 7986798647) (lf 7986798647))) (node (node (lf 114909770817677) (lf 7822176171160722800656) (lf 114909770817677) (lf 114909770817677)) (node (lf 67623924949019) (lf 819750797209681966) (lf 67623924949019) (lf 67623924949019)) (node (lf 123709890978005) (lf 6789167505832317108232) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980484317) (lf 127556503011396) (lf 16980484317) (lf 16980484317))) (node (node (lf 10537361555) (lf 9150593946049359642640) (lf 10537361555) (lf 10537361555)) (node (lf 44535120437257) (lf 900822187572265018) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 6789203536828359393292) (lf 16443547845) (lf 16443547845)) (lf 3473693)) (node (node (lf 352291) (lf 119854284357656) (lf 352291) (lf 352291)) (node (lf 8781650092566125297806) (lf 1135043453861691468) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906717924) (lf 9002956945263654748180) (lf 15906717924) (lf 15906717924)) (lf 3162451)))) (node (node (node (node (lf 1409359877) (lf 3539297) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981531652230) (lf 7379481341585722294300) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 53331750363153) (lf 9298167936022699835476) (lf 53331750363153) (lf 53331750363153)) (node (lf 111225898279995991999184944) (lf 129753513033766) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 5167521805) (lf 107214598438966) (lf 5167521805) (lf 5167521805)) (node (lf 1466419) (lf 819747498674798632) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 1062972119552196658) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872528070710125199416) (lf 8707746006181656166450) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14161436819) (lf 819734302119346192) (lf 14161436819) (lf 14161436819)) (node (lf 2105529) (lf 1116988373153185838) (lf 2105529) (lf 2105529)) (node (lf 1843423) (lf 8560181037701221892104) (lf 1843423) (lf 1843423)) (node (lf 1958111) (lf 127557308317776) (lf 1958111) (lf 1958111))) (node (node (lf 121506840682645) (lf 92366493253656) (lf 121506840682645) (lf 121506840682645)) (node (lf 58829040082955) (lf 1117002666804346952) (lf 58829040082955) (lf 58829040082955)) (node (lf 66528037642313) (lf 8560226075896518934540) (lf 66528037642313) (lf 66528037642313)) (lf 3408175))) (node (node (node (lf 4764803079) (lf 3506545) (lf 4764803079) (lf 4764803079)) (node (lf 128105521160359) (lf 900805692481929244) (lf 128105521160359) (lf 128105521160359)) (node (lf 102158438002440724053245970) (lf 1004384089891045384) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315731) (lf 8707691958588081111082) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301985295) (lf 900799095143333904) (lf 5301985295) (lf 5301985295)) (node (lf 169332575764500) (lf 1008898681950797864) (lf 169332575764500) (lf 169332575764500)) (node (lf 138003542139091) (lf 1062972121565462608) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615707) (lf 114361557975096) (lf 8389615707) (lf 8389615707))) (node (node (lf 116558702747780) (lf 900799095412162576) (lf 116558702747780) (lf 116558702747780)) (node (lf 117111478853765) (lf 1135002771931398190) (lf 117111478853765) (lf 117111478853765)) (node (lf 876647) (lf 6789068428839538032652) (lf 876647) (lf 876647)) (lf 3187075)) (node (node (lf 188431) (lf 100063074762776) (lf 188431) (lf 188431)) (node (lf 42336231399437) (lf 1117002666804641864) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117020816129425576) (lf 93468420816916) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3522871))) (node (node (node (lf 40134926016521) (lf 3416479) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288686605) (lf 8265069172313467502620) (lf 3288686605) (lf 3288686605)) (node (lf 51132995625029) (lf 1062972117002059788) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028053) (lf 1062947375842476080) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 44533509398541) (lf 7600761199080276983824) (lf 44533509398541) (lf 44533509398541)) (node (lf 3825655849) (lf 9150566937645734903848) (lf 3825655849) (lf 3825655849)) (node (lf 51133398229021) (lf 76974940848136) (lf 51133398229021) (lf 51133398229021)) (node (lf 14020102025499227619420) (lf 111063828348996) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10330428900450345598996) (lf 927820695592353808) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 7896134315035445444742) (lf 100063074943030) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315726437) (lf 7453250294686092181516) (lf 7315726437) (lf 7315726437)) (lf 3490065)) (node (node (lf 2214830097) (lf 136347495530520) (lf 2214830097) (lf 2214830097)) (node (lf 44535523106831) (lf 117655261069388) (lf 44535523106831) (lf 44535523106831)) (node (lf 9224444023324234301610) (lf 7748515297854340235284) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293511))) (node (node (node (lf 9597722763) (lf 878297594512916496) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 9298140883638609985564) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330671253) (lf 1099000915765919782) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130775) (lf 990902974870536240) (lf 16712130775) (lf 16712130775))) (node (node (lf 936836693155233928) (lf 756683909751963664) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 11585104751532957843482) (lf 7822257252446690033710) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 121510733455517) (lf 936823494652854280) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056879) (lf 9003002007648207601732) (lf 1056879) (lf 1056879))) (node (node (lf 14698111123) (lf 9298275985030361579536) (lf 14698111123) (lf 14698111123)) (node (lf 114912455614661) (lf 102262098198586) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274535) (lf 101164465455116) (lf 7047274535) (lf 7047274535)) (lf 3408159)) (node (node (lf 1867944) (lf 136347495825432) (lf 1867944) (lf 1867944)) (node (lf 44535523156041) (lf 9298113889528636407886) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584211051) (lf 134150351650836) (lf 7584211051) (lf 7584211051)) (lf 3359063))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539287) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 756690504405811228) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62127843434569) (lf 1135020364117442638) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040943823) (lf 9003056024455457079316) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624270987) (lf 1116971880478695440) (lf 13624270987) (lf 13624270987)) (node (lf 1071952929991475342) (lf 1134992876326748188) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1098999269653364884) (lf 1099000916034355242) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577650871) (lf 14093533232) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 7379481334988652527632) (lf 5570207763) (lf 5570207763)) (node (lf 16845856939) (lf 7600959373956556062766) (lf 16845856939) (lf 16845856939)) (node (lf 1135030266232520916) (lf 101164197019656) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 974943) (lf 8560226107782356140102) (lf 974943) (lf 974943))) (node (node (lf 51129237069837) (lf 954848888546885656) (lf 51129237069837) (lf 51129237069837)) (node (lf 114912455598217) (lf 954865383100809274) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257831) (lf 7674728317161321299980) (lf 15638257831) (lf 15638257831)) (lf 3309863))) (node (node (node (lf 9463472261) (lf 3178857) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174537) (lf 8264925057125391384604) (lf 31338833174537) (lf 31338833174537)) (node (lf 123709085573265) (lf 1117010363386036310) (lf 123709085573265) (lf 123709085573265)) (node (lf 1990771) (lf 11408900138) (lf 1990771) (lf 1990771))) (node (node (lf 702640716170477700) (lf 113262784806990) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 102266796662930) (lf 837761897184313384) (lf 102266796662930) (lf 102266796662930)) (node (lf 1108007568553951382) (lf 1004417079266902084) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641238713) (lf 8707854092572713254962) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 46731190542357) (lf 819734304535265296) (lf 46731190542357) (lf 46731190542357)) (node (lf 680003) (lf 8265096203806836424750) (lf 680003) (lf 680003)) (node (lf 12987084341976450695248) (lf 8707800026287440527368) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658067553) (lf 134154512400466) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506572181645) (lf 900815587817930776) (lf 121506572181645) (lf 121506572181645)) (node (lf 99740291233316286277107722) (lf 8265096218100487585864) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 108807456308923179341512744) (lf 134149814779916) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178801))) (node (node (node (lf 13355786375) (lf 3408249) (lf 13355786375) (lf 13355786375)) (node (lf 1044936279962468488) (lf 900805694897848348) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605361361107) (lf 1004423672310235144) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727597867093) (lf 120957688315946) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745222795) (lf 981863889643962384) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407757334) (lf 9150512894450206359592) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029609626) (lf 15571083368) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599019) (lf 120958627840056) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838921751) (lf 9298059812248247402512) (lf 5838921751) (lf 5838921751)) (node (lf 1630279) (lf 900819986133090358) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 8117234002149041668108) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326211)) (node (node (lf 1319055) (lf 109956263641112) (lf 1319055) (lf 1319055)) (node (lf 59928820162629) (lf 1008919572671742028) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742795) (lf 882786895388868628) (lf 7315742795) (lf 7315742795)) (lf 3506491))) (node (node (node (lf 79791760605869320014209028) (lf 3359103) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 164933992267788) (lf 8265096193911231774748) (lf 164933992267788) (lf 164933992267788)) (node (lf 64327135158293) (lf 1004410478975811604) (lf 64327135158293) (lf 64327135158293)) (node (lf 1117027414004498644) (lf 1098979471933243440) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 82209907429036952849072140) (lf 9150287701274697891856) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639529) (lf 1116985074618597416) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057741) (lf 7748299118475156291592) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980599029) (lf 8560226106682844512324) (lf 16980599029) (lf 16980599029))) (node (node (lf 1946378259) (lf 9150539902853831098384) (lf 1946378259) (lf 1946378259)) (node (lf 44535120453701) (lf 954863184077553718) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564549) (lf 882782497342357516) (lf 7852564549) (lf 7852564549)) (lf 3473689)) (node (node (lf 10805813393) (lf 963886874261880856) (lf 10805813393) (lf 10805813393)) (node (lf 100949364644900102929432590) (lf 1117012562409111628) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930637) (lf 9002893894868871446548) (lf 68727060930637) (lf 68727060930637)) (lf 3391821)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 8043537106642709839900) (lf 127005338443943) (lf 127005338443943)) (node (lf 53331750395977) (lf 9298122900026426048596) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040714415) (lf 891803990382477350) (lf 16040714415) (lf 16040714415))) (node (node (lf 7453250302387237781643) (lf 7516479512) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688745) (lf 7379481348182792060968) (lf 62125695688745) (lf 62125695688745)) (node (lf 1761367) (lf 778288) (lf 1761367) (lf 1761367)) (node (lf 70926621122665) (lf 16375513136) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10403094675) (lf 8043564121643404345360) (lf 10403094675) (lf 10403094675)) (node (lf 16980074653) (lf 900815590502498350) (lf 16980074653) (lf 16980074653)) (node (lf 1135028616763703452) (lf 7748515291257270468616) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105583) (lf 9002947967751213940810) (lf 2105583) (lf 2105583))) (node (node (lf 10478164982626875818004) (lf 819747494782369816) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8560226109437932765320) (lf 1116994970223247418) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781927) (lf 9002893890470824935436) (lf 16577781927) (lf 16577781927)) (lf 3375405))) (node (node (node (lf 10000375941) (lf 3309933) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999369) (lf 819740899189112860) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912791167120) (lf 1135026961187209306) (lf 114912791167120) (lf 114912791167120)) (node (lf 7718199347) (lf 8117369126630537445418) (lf 7718199347) (lf 7718199347))) (node (node (lf 85771370446980) (lf 1117015865977405536) (lf 85771370446980) (lf 85771370446980)) (node (lf 3825623061) (lf 8265042157312772997160) (lf 3825623061) (lf 3825623061)) (node (lf 51133398278219) (lf 14966898758) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315284664) (lf 107764488110136) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 117108525670547) (lf 837748700628860944) (lf 117108525670547) (lf 117108525670547)) (node (lf 1728707) (lf 9150548926545760272430) (lf 1728707) (lf 1728707)) (node (lf 12987084341976450596896) (lf 127552476479496) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17249050873) (lf 134155183489116) (lf 17249050873) (lf 17249050873))) (node (node (lf 270363) (lf 981880382318559256) (lf 270363) (lf 270363)) (node (lf 981897982089117834) (lf 8043744296414825070664) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136904835915977) (lf 9003074034455920082956) (lf 136904835915977) (lf 136904835915977)) (lf 3506485))) (node (node (node (lf 13355901063) (lf 3506553) (lf 13355901063) (lf 13355901063)) (node (lf 7181131819) (lf 963856087936237596) (lf 7181131819) (lf 7181131819)) (node (lf 133605361344659) (lf 1004400582834143244) (lf 133605361344659) (lf 133605361344659)) (node (lf 8389566565) (lf 9003074050948594499626) (lf 8389566565) (lf 8389566565))) (node (node (lf 1187857) (lf 1134986279256260624) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 9298113868637915480104) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555817037) (lf 1099000919389798492) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846119099) (lf 8707908139066776682552) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642887) (lf 1008885487811264528) (lf 14429642887) (lf 14429642887)) (node (lf 47834057990151) (lf 9150485880549023481910) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876163) (lf 6272640659568023879692) (lf 1876163) (lf 1876163)) (lf 3211529)) (node (node (lf 1826971) (lf 1117002666804314136) (lf 1826971) (lf 1826971)) (node (lf 59929625468997) (lf 981901273039798348) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726091) (lf 1062930883168043028) (lf 15906726091) (lf 15906726091)) (lf 3178821))) (node (node (node (lf 110512261177481) (lf 3473791) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941189316623) (lf 8043744272225569259548) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327135043605) (lf 14966489108) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147479) (lf 990899676335603760) (lf 8121147479) (lf 8121147479))) (node (node (lf 114908697059469) (lf 7379454313390888255504) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622839) (lf 819750794793762862) (lf 16711622839) (lf 16711622839)) (node (lf 51132995575837) (lf 91268592222216) (lf 51132995575837) (lf 51132995575837)) (node (lf 17249050845) (lf 8560235113882099269700) (lf 17249050845) (lf 17249050845))) (node (node (lf 3959644171) (lf 981863891120898064) (lf 3959644171) (lf 3959644171)) (node (lf 44535120453641) (lf 9150593966940080570422) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443613413) (lf 1044912086343614476) (lf 16443613413) (lf 16443613413)) (lf 3375389)) (node (node (lf 15100813457) (lf 1117009263874179096) (lf 15100813457) (lf 15100813457)) (node (lf 131405666967751) (lf 1135030259721961548) (lf 131405666967751) (lf 131405666967751)) (node (lf 110016824881924623630630988) (lf 115458653700116) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3457359)))) (node (node (node (node (lf 1597579) (lf 3473761) (lf 1597579) (lf 1597579)) (node (lf 819750800968704134) (lf 9297915703657241051164) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 53331750395921) (lf 9298140914424935563348) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129722499121) (lf 101166210285606) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1140957189) (lf 85767007789084) (lf 1140957189) (lf 1140957189)) (node (lf 7583703057) (lf 783718701655769128) (lf 7583703057) (lf 7583703057)) (node (lf 12618104422856248672278) (lf 134155384815664) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259515448) (lf 1099005860212703280) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161207443) (lf 9297942718657935556624) (lf 14161207443) (lf 14161207443)) (node (lf 516151) (lf 954858784151928878) (lf 516151) (lf 516151)) (node (lf 778331) (lf 9002893888271801679880) (lf 778331) (lf 778331)) (node (lf 2056415) (lf 8707854105766852788298) (lf 2056415) (lf 2056415))) (node (node (lf 10537361557) (lf 954855485616750616) (lf 10537361557) (lf 10537361557)) (node (lf 1663051) (lf 981894675969966152) (lf 1663051) (lf 1663051)) (node (lf 62129454243881) (lf 8707773006888699510796) (lf 62129454243881) (lf 62129454243881)) (lf 3506477))) (node (node (node (lf 1613957) (lf 3441009) (lf 1613957) (lf 1613957)) (node (lf 11342766217) (lf 837755297698627612) (lf 11342766217) (lf 11342766217)) (node (lf 1728595) (lf 1135043453861691504) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 7305739408983605051434) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301739535) (lf 783705503086870544) (lf 5301739535) (lf 5301739535)) (node (lf 169328549183508) (lf 927833887450169384) (lf 169328549183508) (lf 169328549183508)) (node (lf 104576584825608357357961242) (lf 1062972121162809418) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 8707755016679445807160) (lf 2056315) (lf 2056315))) (node (node (lf 116558702747794) (lf 837748703044780048) (lf 116558702747794) (lf 116558702747794)) (node (lf 97926681079912863791333380) (lf 9150593962542034059310) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564843680) (lf 9003074032256896827400) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2105593) (lf 9003074078436385194076) (lf 2105593) (lf 2105593))) (node (node (lf 778273) (lf 1135002771930857496) (lf 778273) (lf 778273)) (node (lf 51132727140427) (lf 981894677446475848) (lf 51132727140427) (lf 51132727140427)) (node (lf 136904835899561) (lf 6789167512429386874900) (lf 136904835899561) (lf 136904835899561)) (lf 3424567))) (node (node (node (lf 13745036271621) (lf 3244411) (lf 13745036271621) (lf 13745036271621)) (node (lf 128655344124075) (lf 1116978477548535836) (lf 128655344124075) (lf 128655344124075)) (node (lf 8929206032956583854226) (lf 1004423672578670604) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905641320661) (lf 11945787440) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 44533509398543) (lf 6862891436130552741904) (lf 44533509398543) (lf 44533509398543)) (node (lf 1107986675685179542) (lf 9298122875837170237480) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 68725718605909) (lf 6272523563778688778248) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329366109) (lf 108864805060676) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 31337759285257) (lf 7822347307946563190800) (lf 31337759285257) (lf 31337759285257)) (node (lf 113812943986823) (lf 963870381587398710) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990851) (lf 9002758782482003574796) (lf 1990851) (lf 1990851)) (lf 3408145)) (node (node (lf 999887088542466190) (lf 119852807847960) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 100344827885064449117683724) (lf 1135023662652096588) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846250187) (lf 101165002326036) (lf 16846250187) (lf 16846250187)) (lf 3293509))) (node (node (node (lf 900812294115631236) (lf 756683904920084496) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 91277957943850287122137102) (lf 8265123215508996046876) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134704470319301) (lf 14966636582) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986667575) (lf 13288128560) (lf 7986667575) (lf 7986667575))) (node (node (lf 720655664502898824) (lf 7895963147455695224848) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11584834533905444192282) (lf 9150404811357684154414) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 139103322218715) (lf 8707628889501600137224) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872513900345131228) (lf 129755526299716) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10537361547) (lf 9298167898639304491024) (lf 10537361547) (lf 10537361547)) (node (lf 57729259970569) (lf 954865381221695546) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007269) (lf 7231952416195958210572) (lf 2007269) (lf 2007269)) (lf 3490077)) (node (node (lf 417827) (lf 1135026961187029016) (lf 417827) (lf 417827)) (node (lf 8781650092566125265038) (lf 8043735292514105196622) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16913375466) (lf 120956211920916) (lf 16913375466) (lf 16913375466)) (lf 3293523)))) (node (node (node (node (lf 4630585349) (lf 3162467) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 783712102170083356) (lf 1384489) (lf 1384489)) (node (lf 62127843385361) (lf 1117009263874408532) (lf 62127843385361) (lf 62127843385361)) (node (lf 111225344864161882050265136) (lf 134151559610406) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 42333143932933) (lf 119852807847971) (lf 42333143932933) (lf 42333143932933)) (node (lf 3959873587) (lf 9150404808059149271080) (lf 3959873587) (lf 3959873587)) (node (lf 135804116164759) (lf 12348547128) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775554793) (lf 8707773027779420438578) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7748434236364146507923) (lf 7600878292670588829712) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17181376672) (lf 1135002771931103278) (lf 17181376672) (lf 17181376672)) (node (lf 1827035) (lf 111059801817096) (lf 1827035) (lf 1827035)) (node (lf 1153058960071049438) (lf 129756331606096) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 10805813389) (lf 1116985074618007576) (lf 10805813389) (lf 10805813389)) (node (lf 58829979639883) (lf 1135017065582264392) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642281) (lf 8707800028486463782924) (lf 66528037642281) (lf 66528037642281)) (lf 3440943))) (node (node (node (lf 4765048839) (lf 3539313) (lf 4765048839) (lf 4765048839)) (node (lf 128104447402121) (lf 7600959364060951412764) (lf 128104447402121) (lf 128104447402121)) (node (lf 102158438020455122562727954) (lf 122604673695752) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315699) (lf 9002839863767970807850) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956875) (lf 79169937670160) (lf 9731956875) (lf 9731956875)) (node (lf 1499191) (lf 92366493548584) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 14966997074) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615675) (lf 8560226100085774745656) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237015) (lf 7822320286348798918672) (lf 1237015) (lf 1237015)) (node (lf 1026937276696404162) (lf 9298276001523035996206) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 942183) (lf 7231790286609372577804) (lf 942183) (lf 942183)) (lf 3219847)) (node (node (lf 516111) (lf 1116992771199516696) (lf 516111) (lf 516111)) (node (lf 59929625469003) (lf 1135017065582559304) (lf 59929625469003) (lf 59929625469003)) (node (lf 1049465172316979368) (lf 8117333085738890510356) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3359035))) (node (node (node (lf 40134926082057) (lf 3441021) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315267627) (lf 927827292662120476) (lf 7315267627) (lf 7315267627)) (node (lf 64327672045651) (lf 1099000914021089292) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641205973) (lf 882806686598234160) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 44533509398537) (lf 7822122127965194256400) (lf 44533509398537) (lf 44533509398537)) (node (lf 3825655833) (lf 9298140890235679752232) (lf 3825655833) (lf 3825655833)) (node (lf 68725718605853) (lf 8707493781512778776584) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020102025499227553884) (lf 8117477227315245695044) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10330428896601853558792) (lf 9150512881256066826256) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8486430125394151096454) (lf 1116992771199696950) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852597349) (lf 93467883945996) (lf 7852597349) (lf 7852597349)) (lf 3522833)) (node (node (lf 6509830173) (lf 138546787221528) (lf 6509830173) (lf 6509830173)) (node (lf 61028197556295) (lf 1117010363385823308) (lf 61028197556295) (lf 61028197556295)) (node (lf 1941613) (lf 107762072190996) (lf 1941613) (lf 1941613)) (lf 3342663))) (node (node (node (lf 10403029131) (lf 878301992559493136) (lf 10403029131) (lf 10403029131)) (node (lf 96218677297294) (lf 1008892085954936860) (lf 96218677297294) (lf 96218677297294)) (node (lf 134705007206549) (lf 1004418177033715754) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130743) (lf 1062960569982206000) (lf 16712130743) (lf 16712130743))) (node (node (lf 936836693155217544) (lf 9150341744470226436112) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12550824107) (lf 8264979110216524578862) (lf 12550824107) (lf 12550824107)) (node (lf 139103322218709) (lf 9127198728) (lf 139103322218709) (lf 139103322218709)) (node (lf 1007735) (lf 8707908145663846449220) (lf 1007735) (lf 1007735))) (node (node (lf 12550627467) (lf 756690501989793816) (lf 12550627467) (lf 12550627467)) (node (lf 110514274869385) (lf 1116994970222952506) (lf 110514274869385) (lf 110514274869385)) (node (lf 6912794663) (lf 8560117989505461846028) (lf 6912794663) (lf 6912794663)) (lf 3440927)) (node (node (lf 15302197380) (lf 138546787516440) (lf 15302197380) (lf 15302197380)) (node (lf 53331750412365) (lf 981897975981359182) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211047) (lf 8560280123490093989908) (lf 7584211047) (lf 7584211047)) (lf 3408215))))))
set_option maxRecDepth 524288 in
private def p26827 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbc0d28132800b005c68380390009042635a870d0d6103260d580ae800b15cc76585771d9a005c68385791d5e0ddc06480051d720eec2e383250ab60cdc3e8873f10521f4c3a1882d1f2a156c2d686490bdd032600f810a800b03242a7854b000a0c8419183271d5e3ad476185711d960ecc1d884bb07d23b1c75e83cb0c262282002c0050215018606780aa800b03242a7854b000a0eca01cc22d1cc100160028ec70aee3b3419a80c9002e341c1bb813b0f9e1cf43ed83310b26153c2a5854907623e7c75e8395078a2e4c241848d086e12fc2208121172a018401c803d1f6101862c98331002e15dc76680c91a0e0ddc09d87cf0e7a1f6c7cf839507b21f4439f874f0a9e15247b18eb500c20d840a1805100ca08a470b4061802e341c2a785491946328475a849506c20fc43fe804f00a21d2c0eb8e170ec20764114815d00c900162bb8ecd066a032400b8d0706ee04ec3e8873f0e9e1f3c39e87f50fb60cc42c9854f0a96327c65083a5095a12ec3528ec30c5210fc21d8005028a04241d88f9f1d7a0e5403083c7033901862658b9309fa13ec27a8a3d173e2e640ef87270a563e2440a80d50e9201843b2815c874b03242a7854b07650cd6237846908c6375c7638ec302260cd209dc55b0a9e152c19c846908c63e741d94017802e042e2bc8eae802f3a6c09d8e9b002e35f40408fa71c71005e2bb8ecd021615142a185410a7e3a6c00a83bd002e15cc76583a504c238e21d2c0231f590cd62a7854d08b6118c7cc41f58dea17da085c19d1d3615dc766855b0af23abc7d0801703ea1f3c39e810b1d7202340418e3904c235f20fac321066a116c7c7410b8216171c74d85791d5e3e841908079002a00442ad87e3103e0e941ec843d1d6a15ec0fa8546887b153c2a4838306bd07d60fa81f71d9238e2085c5c71d3615e47578fa1064201e42c985491d7a0dcc309843d0e7a1f8c08583a507163e5a21ece9b0016156c4138f8c821715dc766855b0b8e184c74d85791d5e3e841b9832100f20054008800b0a9e15342a487e30fea0e9c1d284ad07b20d8c085845708b60cd47d787d08217123c2bc8eaf064215346518ec31f16118c21e810b1f453a6e2b98ecb1d3635f41318e609f630d8475a4faf8e7e20a47c6cfb303f53a6e7d7854f005600642bc8eaf064215cc76585771d9a156c6518fa91f62375c7da817503563b1c1e78f8d0fa21cfc41482b303f63a6c10f8237022a385c73081d70afa185407685a706ca01c27dac02b015d3ece10f82370b4e15f470b4fb19f5206947ba80ed014d3ebe2a7800900263ebc2bc8eaf004600946be8dd7034a029c33581fa9f5f152c6518fa71c723ebc6be825b008601040048fa9060a075a7d7cfa71c72011470b85791d5e15cc76580471d6a0da42bd83230072004c2ad83d3066e1f3c39e87db06a20f642b98ecb07a607cc2bb8ecd0a9e152c7d685c707623ae27d6c55b066e1f3c39e881f0a8e18ac764cec91d353eae421882c9f4f15cc7d38eca9f53067c07880a69f4f097c7304fa58a9609627d1c2ab1d35005e1b280169f430eec1e98eb9010635f27cfc3d907d23ad42bd803d06a13e7676384bb1d853e46343815105a93b262a682ff0559005e00b813b9d72032604680831c7235f4130819c802f3e6c09d80c90f9e1cf43f183210a9201e400b801106d23ad41af83d9074a171c0cec5731d9504ee011801f1afa341c7c8856d1d7a0dcc76440c9819215dc76640c98642156c19d845b1f1a11a42318dd71d8e3b0c0648f9d1d69032600b854d002a115c0c084550a9200440058ca306be127406481d7033a04ea7cec3691f3715b47644f999d8612ec22b4f97802e00441ec83db06be3ad27cac6151cc13e4e008800b00e13e46008800b01e601c27c7c3211f1a375c00a800b066a0cdc23480231d8e35f40d381349f1b159c012846f06753e2e3438151094d3e260ef81c10a561dec43488108d4b12b425d8ec3064e18a4083843e8d3f1a7c352871e9f0f00cc1a14f85828619bc0b08f838d363e063b4881b109d3dfe0e381c5050a1c6416b4f7d862e050433882c70d361ecc43488449ef71b24262413d8ada07f209bc13d001a04da03bc081014d01d603b800900e90b2e28e8536847b161c11e82cb1ef3013410d4f7782663dd6087810d03ad3d9e11a81fa8f0b3d9c3c243f58c1e0fd27b9c5230c1e0fe27b8c04f00313dbe2fc81d69edb148c1fa47dd901e1f727b5c1a501613da6434883280071cf43ed4001800600042be82069ecf214c4134f65877e39ba7b1c57b06a13d8639f88289ebf16a429f86529ebb15e41004f5b8e521a5a7acc8530f093d5e0758f55902e1d6e41d875a9ea7079c05281ac8bf3052c0a780188bef17e42a585f6829305340a480188893147c06280c10032112426284c30bae0ec27a8c051043506fe0df81bb0d7e0bf436f8f4f8f7e21a442c4f4d82220aaa335c06900d60062332c66b0a9a199275dc6190c2e3b3a755cf4d1d760f4c7554f4d87860ef47584f4b8abe1a443294f4986d20ddc68d4f418aa60a8c10e4ba39e822e8c7a28f479732108449e4f458836101c5e34f419e822fac4a8841d17353d067a08f439772105c4a14f41881e104c1fe895a9747104420a840117453cfe024804d03ad3cf601983449e773cec6d283d11e593cee1e983cf1b41) (q (ReplayFast.packedGroup 6 0x1882433c11d0c820ab23b8c1df0ee1112605f844890bb3da410c485b8a2a3e223ffc55f1ebd1f6e33787fe87e3077c3ed428f851e0fc2295c72b0a55214e3928e9a8a830b8c7be44bf8a8212fa425c51d1f79210e28f8fba896f145c25b483b87863bea40dc01f1f19203e18c8f9e901b0c8445046b18a2e1ac23e6c0271f5109d618c82748a5b1454296435386460d4a163c317058d08260f98208840f07cc1034277863209da138c31904e10b0e18b82c285830c5c16042f9862a0be2139c31904e50cde190833686770c8419d435186460d4225cc51709710f9628d83e48ef71f343bd47c98f9a1f223dec7cd0f791ec63e687b08f4b1f343d247998f9a1e623c6c7cd0f191dae3e6876a8ebf1f343af41c1903607023fdc81b0ff51dde40d87768fe3206c3f847cb903620323aec81b0eb91da640d8768800f1f2c00347538f961d4a3a2c80f0e891fde40787f6907320ec41c47ef90761fba3f0c83b0fc11e8641d87a08f2b20ec3ca478b90761e2a3d6c84b0f59200642588009083217442d480b90ba202a3f3c85d0fcd1f0642e87c08f5721743d5479190ba1e4240fc869103d1d1e4348746901321a440447fd90d21ff23f4c8690fd11efe43487be8f6721a43d9483190622102361c8430d8505ce42181728f03214c3c0473b90a61cea3fac8530fe91c26437870890af21cc384482590d61c22411c8710e1120864368708903f219c38446c390ae1b0a2a3c8230a8d1e0e41085468f03207c2a3477f904a151a0e0c78103811dee3c181c08edb1dfc0e047478ef607020b9c76d02e5001e3a380068e8b1d1400347418e82001a39dc73b000d0bde18a82f685f70c5417d42fd862a0bf224bc519092d126628c849887c7146c1f143e78a360f9a21fc4111e890e9e19283a687470c941d14327864e10fa7e6c5150a55149e28a85268a5314542944fc386523f0a7bdc51f1ef5362e0f88d8a9e7b0ca479e4faf86523eba70bc1e51c2d20660f68eae865b0cb440c4c9f8c82327a352c32d0d490cd60f58334874b0c541d2473f865a1cfa0a2c32302893e1e1948f868a87147c2a14f67806a3d9a1fcc52307f10d0e19483428983147c260434186520d021a2c32906890cfe194833e876b0cb41da43af865a0eba1d6c32d07590fce29183f287ef148c1fb4459865e1162229c32f08a50d8619583608957148425544a98a4212a2253c521094d0d8e195836286bf0cac1af435b86560d6a1aec32b06b90ec619683b087670cb41d94457865e115a251c5210945129629084a48a67147429944c98a3e1322262c51f0989130e28f84c2898f147c26345318a3a14c229ac51d0a693f061958fc0905315cc4144451865e11427c5c5211f151dc628a852b102621743b8831502d23e240c880b31f97024407b4fc983da0c7a7e3c15d1f8b20543b2c84b0ec9162e10b821b0b160a0a3bec77d03811e264258788900b206c40247b790961eda7e1c571068909f638f827d03ad3f06028859106c53efe06580c700310ce619083389f7b13fc29947e3882a1f8a6f7cdef08ce118c6ef4def9bde11bc7754eed88ce3bb2777c46f08ce3bba7ddc181017e075a3ffc72b0a3212dc21c8809101621a442e88110ffe14ac0d884969f731cac2728fb503be20740c787798f9a1de225bc1710d8210e425b452f8a2a14ba7dbc8151093212c4244fb58a2a077c272852a9e53161c2de4ec78af23b1a77ece031dfa11947944fb38e1a1c4c37b4fb1865a176c2ac4faf806e0d127d6c0450435114628f852108a13e9e2c7858b0e3d3e8e2328d1088ab0cbc22a4fa190561d4640787509f3f02d413b4f9d8bb6023412d4f9b8e46192436e4f998aee08027cbc5610b513e5630686090ab13e3e1ca839107de0d8a49ec93d013228f2784cf091dea0dc476b4f0986ee0dac7844d959afa055c6a24d8b8e720c7a6c2cd851b2a362c1dd8da89b2b36146ca83b91b193e361bb856106713da611a82d5043936561df8d859b2e36541e78d849ec700d40994f5197ca2fcc2688bea9e4318cc31b83089df70f041de8efa8faf203c3eb4ee58aee198a766c03103f53b2601882009d8f00dc0ff4ec38a9615343684ebd8b223d4275cc12d031d3ad63018319052202d413a4eaf818603ea74dc6030bd2188270bc5150e5a10842964d9b8656148c29083628d5307bc05845378e7214da351c6a30d521c7a6c3c5e90bd62fba683c03503fd14de28e81f10a6d328606280f8993f047422c42c5862e0b125cac13b0fa125262b681fe9143007c19b48558656012c0668362854b00640a482a505a920b62b68829806207fa40cc083075d1f8e210840912911e6e434879a8fb71454296818d0e9f204c3a5c85d0ee11d267b487e88d8f1b1c36285588e8707b4058c0c301f902b6056800b01611cfe04183b08e7b1cdc177831e8d6b06ec07340ff83da03fa358c16b09710fd629180cd07e91a9604183b28a871b2c22384c48a83150477483d11b3d15061e783d51b0d12fe6cd8f2107a63b92256c569092b173c2fa443d9036206221dc1ed01f90fc618b82050c0609dc0de82c687b300bc7ba8018874b1b040b882fa866b14742808532866300d424641d98c820474155419d818607b407b41458afe00fc1a9413b90aa1d3a085c02f026500160028f9a802f044400b403983de1ce421482ca802f) (ReplayFast.packedGroup 6 0x417a62cc1470cee07043dd82c4910f079481780e8910b110425346b99fa2062a069c51502863d7c29740d182d20c540ee80d30316034406c876d0eca0562069c7730ede1d943a380d302b1048e35c817d054d0256091809490d7183c84846bb80b6058235cc1d9214e0aa22a1c7390a650e962ec825a82471b4c14b85f70bd23a3204ac09506162fc409184e709da30c460f87390669048e5c781231b161b4c2fb8bf10bda027435c8b71053e0b6c39c86bf13fa050435d86df0dc21bec32882c5183e1ed428087c11d4e0e942a18c2c8d7721643df83a5208230b235cc2ed15ce27f41498d01035635c2091cb8f0d7e2fc461881e5082e405a04fc1b905f902563698c590e4a21ac47389530bce13cc04a8975015a17dc0508da9119a04940ed81951a961ddc09b886309ea420c36f409591ce254c27985e7110a221c39286d303be10548568215102a204c40b86ff0e021ae435d87650f6e1d2c42088390c42186c371864f21620b6c85a8929119a048c0928141032a0564163809f012a420285ac2db05da233447f8125045a42ce0c781b902b142c64a988e7015a17dc0508195056a3602857c12503b6063a856c1df082a4122435cc590da602b42fb829710d542ae35e86de90d721ac52b85e7013a35c2854c0ad0bee35c262dc7690f752196432819498b31b4c4bc8a8517e2077404d84f3215230c46c582db015a17dc2f68c5b18b235c41498ae705da27f45b88125028206546a587730ede04dc3b2815901a61d1c6d484f502d630b2854c979150a2fc4279809b03ba105c82488130e96065409289fca14f18fc26250a587ca428e3f78816a1430a7c1d2509f89c6078c84b4519828e146284ec111054d426e0a884a8a133138c70b50979f9a1b767cf86dc8a33146418a8677053e0b1480ac7bd10ad06fe12581be842b1c9c80a420d850a083410a82f2a12b3efc1425093a01e3972848c0cd0509423e33b82c4a07b107481e4d0195ce01641498d00a11b004c0994feb9fd6062a845c72503ba17a404c8d6ea087410c3f65035a06a056283ec2ed063e1c34387907ca1131de40c850878c06080c407508582c640d40714e178bd20a5c21087271c2e3ea4434c8170e0221a2841c6bd12e1420601d857d1df541fe18a87bf0e8e0bec09f829d05a941f6105828503a20b5a2a1c2a9054e04642a14fd588823e2a0b3c0cd1fa9048e0918166a07b0b7c81e507b8b5241e67b087d0a0ef014c1018593048d41d604682589f8700cc7e150739f3e3f32838c1cd01f941be2c68360a0db044409c506b8a96155433350698aee07f2833c02b0ae60802832c8011029418e4058812a0c302dc073505f8c0202dc6b7505d838e0b2a3fec7fd102214ba281c7310a0505d60ba81770031416e0a08160a0b3168402e861f19e203aa828c2cf05551fce40587ea8f4b14bc7e281628ebf180c05a87f30fd21d7c3d2883320a1415e30180b51022205c3cd875b1072414675a905101cd41561cc90538c0a0f9231dc63b0e3d41461308620a09f00d4100504d8882131438984a6a09702d43018d6ea09313ac393852c8fc31f8440b504784960bf2822c73903d614d40d58818a087200424c504189f214ca81fc05b01d13f967f28620a07b079402d903b8a5e3f140b04fa98e5a3ea470b502d813240b281cc27f050a182412d50378dea1cc40f88532a06b1d943ac503382d206443a588130a5140c602d80eb205f3d54297502d852e02d412580e71d6a40ae3cd8754a05313dc29944b98d820e6425c502780de03fa3bec16b0ef940962758fe082cf059c0c74fe183be108414b80991c2e3f8440b81bb0eb6039a811c4c9098e11042885021869219dc0a384989ffb18047fe501f801a0aaa3e5c5e70e4a13cc0b586bd07321b7c3e584b890cb1dcc3b2815c8efb1d2c3be47798ef2219280ec0c501f93f3e0c88fcf01cd406e09f81d6a033096418450178e4e139c2f690159f5214b235ac6b503213e267c481908b0f161c10c501383d60b2a808c3fb0a6d403e2b981fca01b05e4263500b8c020f92800c59106c11f2e3e588629fc3077c80048538d7e214c301824b10661e6c3df8fe104e906fe35f86df037e21643cd8274a013060c36784c687e70d541f946fd86aa0fdc312c7190951187e31286fd0c3d401e21e852ea00b1c04310500381860a0a281c5031fc5400670b8fff8e9e06427fec0b707c934064398d009ff705a40c843c99cde0f246b64ff9810602ba7fbc1911feb1d3c2964ff38d92131a7f8c60106920f9a7f7c1ef0a653fb605085eb04d1252601589489fd71d2c3b14fe985b60c7a7f3c42903de0b2a7f2cfd90a5d3f8e0f585329fc306ec17e4fdf835603fa7eec6010c453f6e2968fd9887a20f27ebccf101d13f56307828284ef181413b478d8f1a20fa7e9c0e919e2188a7e8c0eb1f9f1d6c3ba4fbd908220927ddcfcd1f531b7c7cfc84110253e367aa80e89f13132c2994f7d8fae1dfa7b4c14302b9388e7328e2304c235927afc74710213d5e02c809901d53d160f4831e8087079420b809d1eae14b2020c0410086075a77dc7450efd3a6e3cc88649c5315a42de48238382208a6b7c0e70c4233c63af883e99b30d5425448a1816e03a2439c02b03f521c639384eb1f9921be66c8d0504c233c2436cd6f1d2a0984714486b8bd202646b848699072))) (q (q (ReplayFast.packedGroup 6 0x2fa42578c6d193e319431585471f5631828c0c0db22b23132239c0db08e541e62578be888e743dc62a40db81b6451483c445188e6114283cccc92302036a7cbd0791f2d460e2be857b183546062858261190145b63268c20a2c30054099514f822204ca8a5c5791f5d036e8a58cc901b631bc28e851f03521bd4286514b84c6324287dc377101932c62be803b0452081a63dc5210a4600f401d8cb11f8231ea248c1a90a3a147c23f84909ed3174412d4c6988ea452a631c51d0a3e11ec8b64c618bde185463140db81b631ba1bfc5210a4615f42bd8c611f8231a2187ca5709a62fb206dd17b198a0c3c65a80db22c21c4438d86ab0782147c65f84af17cd036e662917b061e32d41e09161198e148428f90fb19961a3c65f84af229e0dfc06d8bd91ed214ba06dc51f0a462f141ed8405195e036c5cb4f698a3e0dfc16d88150eca3da44eb437f83c6275a06dc09103aa072428f837f06fa311465d80f901b625328a7c51d0a3e2f8a87dcccb0d22328a329c00b04b510b687d87ae861f32a438d917b0e221aac6628cc70a3a148c2b0865319960c3c3488ca3230646146228229007646048a79117019e036c2168cbaa3033114663856106ca46041ca5185805209040fd51839ece31da64cc22d1921314e01e83690ac21474291842d019e445a60dc5210a4631dc7e08cae982b0114039465388d2332a187c30f19950cee290851f18a50c3e01185610a3a147c234833b0faa20c48c18483182a306c26884d30ca6308c53586270c5618a418791771931460e290851f022611642a6904ea30314742919117019e10c28bec51d0a3e13648be517f88a232fa8bec4e517c545ee8aa8c6ea2f30984664517782220ab28bac57722e700ac100516b8a3e148c19643df83c645ac1ef46938d2645c64248820a2df14742908bb108122eca8b6c6f30a0d45ae39687270bdd45a67db869aa2cf050c0f1872722cb3f1c7e64f8585d63e128b1c54b04b50e8e2e383bf095e0e8a23bc47708a10dfe290852306fd44462a4911086ff011c1bf835c805b0e1c016516188f2452a8afc01110b9142e28f8523011a176c1da44918de6142a1efc49309220f841ef8822a2bb0ffc20489da8177274420a89e4817302e405d873aa2b7212434d51598aee3b228abc5210a3e452219dc3d106752f86290851f17b213445f05155806a3e624f3c52113cd454e7ec8622a2a31b0486990a0a29f0d942908523198e31141bb8371195232bc1ae835b001215241a14c5382261162080c5210a3e0404083810518a6313c3208458a297148428f914aa29b04447b144518c6a11428a5c11308a545261978c9ea24f169c8938062a28f15cc82751458a3e148c2e783aca2871c9c371514194da134453250c989ce1a5c7db8fcca003014480050c7a192431c51f513fa0f2169a881c22d220544f601f8206a2771f0417d51398d92130289bc4af179d44d62e885f4a267173c1d851318a0e14440bc84c886a315ec1b8803d06a144be2bd83710b5144b61e98336a25700540575129802a02aa893c291040d44962578326a247003400a80a8a24315a42dd511f86f215ec01e85a700c610341a8511d80c63e842d3511b8af6169a88cc63508a9445e00f8339172a018a88ac5491d91444e3db876ca22315442f84135835204d2887c1431e2e44367c0815ca21717c4884c5550cc5441e01e815700c9441614b8d6ea20718542d35007a00e1eea880c59100a2087287fc4bb0d493cf62ba8f3ca1fb1eec87dc76902b93cf623d8f3c805b00b41a150f98c6e0aa287bc5731d9143d6040825486a70dc42bd803d06a543ce2c283608c7f00ac2bb81fe89570c5435f881e889b154c1af844d095518ee31f863aa1e319c414f82e1058543be35f86dea1db026c0ee8190a1d715d47c346618cb219847ca50e98ba217c2829c0bd20a5439e21883948dbb134435e872703be1b7482450a583ca02dc852852e9ee3075c08b8f70a1cb060c36784c4a12f1c9c84b50e383c6016c20e87a4a1c302fc06080188a6307c429850df83ca107429750dd8cee051c16350db83da433e17890cea1b30c2c81c50d7828619bc24b50d58f6e1f0a869c7c1104943467cf86e2a19f1cdc18f50cd8a5e43143de881c87b302041ec50cb89be136460e50c98836101452f50c78812291a7ffc1df02d6134c7ff8fcc9dbf0b8c76f50c585c6050433882c69b0f361c61985ed17d5430e3378f17109e10f4402852f0362125a7eec59f1fb943062f486e2a17f1af410a50bd83c6058278bc66f0d2d3b7e0a090b08237361441d8edf07a63c5a08bc11b022e075a85dcf131b4a0ef477b50b989ce13a42678a7ca16f42dc2f589fea16f17b42f489da9e773cec77950b589ce13a42708a6ca1631cac81dc1e32075429e0048011015d416e27c8534a0a3016c82d4f419e824142848c72d0bd21af426886dea11f423c618897908163012847d08f08421034601508f92ea10244af50838c1e03341fb5081828e423a820c0812081417e03780fca083174412c502f84b2021404080fa9fa33f445f883ff18093f4620a841b17393d7e7af897512f210544a94f5f9ebe105c2108bf09ebf30c420c8bec90d305ac26c8eb88b8713cc2f3872503be10548248869042917062e085490b851ad60ee875d0eee1ad27aad0491eaa039a680c72d03ca) (ReplayFast.packedGroup 6 0x32c42848062999f2afc2f68ae8999b050c81d4cc3808e0d7a660d13f066d1f662be87d8997300d40fd4cab83ce03da3ecc01f06ee29c43a9c03b0f9e1f643e88f590ea63d848934ca584f6095a224c1cd08911e960f187a481a7078c069420d8196083264fc29120951d7e14b875e99330a5c82b4c9383c240c2645c29920b1321e0ee8f56854b155c15243db899a0f6a640c55d220531e626890be98eb102c8524c73809a3d02638c725218131b62068d0098d71c9c84f4c6983c241423fec5810ff9319626990ca98c302f482a44b982e212e236bc4071fe114ae28a852a829b053436b4c5989de45f2623c1eb20b530e60ef9048975f1cc4425481b8642206a0d3c121034d29c62b090fa806700cc7fc4a6f8af23b2209ac035026929ae343909a931716042c1871e905313f441449598ce20b124a4c56d048d20be040807d050520a6220836e83431cb42f390d1215902a600a800d01ea0684054436f82f213121aec04f06b90d9e1b3837506de3b5a1b3cd1b06ce3442226c013029611323fec5cb0ad215623fcc58906bd1fde38c8521029e12a43efc04b03ad1d163a2841d0836103c4a847458e8a25cc208894e8e8b107c2098bea8daf084416b43e3816e102c1f1462f83ce03040eb462d88d211bc6ff436d8e8a0db436b83710c5d0db63a2862d1a1a0db468947458e8a1f7a3f2c24100e91d1636b87450c5d1f7e3168d0a8e8b1b5c1bc8ed48c5f18bc77346d786ea1b5a103c57d040d1b5e1bb836b1e0d18be1bc836f1db118b63168d2506d23462316c37306ce3472122c2451291181e31d82ac8b8f148c06281d68aeb262c0958a6a85770a7c15d45458c0e15622a1c5e90e4a188229dc0b7081a18041f3450b83e2150a25bc08104b5120638787150ded0f8639786aa87bf2564204896a87b712dc8318528874f077c0c743a383be06421c5c30d054e00340fd43458e563c5a191ccb90a16321a0aac235201d01e639581e30ffa435a003c1c9039e147c2c986d708ee001c62a8cbf01b6048463181ad198a062403c8cb50a1645148bc8c8080f312bc1e08a5080c3148428f84e909a62f62016c51d0a42147c5278a6f099e29c2003c6d7006615d41a286d71e7a33148b58cb508ee32fc25780330aea31dc60d845b090231bc08390eb00f20d9465d802d188a0074003853b0aba0c9c66487f91052311c3a9821f220e328a003c6d7090231bc2ba8c1b1e7a33148b58cb508ee32fc2578079197600b4622801d21d60d94030810708b631dc19191830a3e001c31685c9064e1dfc3fc889f0ea60efc3ef40078dae1204637857518363cf46628477197e018463b9183000e43dc6644007905e45ac65a84af0646147c1c583bf113e1dfc317916b196a0efc08384af18720c8c28e85210a26147c291807917b22f8c5e28cbb02aa0d3c01687e5188a275c00e83df00f6001a03cc51f0a4601e2030c6d708ee32fc2408c6f020e116c79e8cc522d632d425785751836147c29187f70b8e1514875836500c232ec03cc3db175d01863a88033064600b46228c91007a0074116874500c601e40304155993645ac65a84af1872144c28f83bf07460e9c1ed83e100f632ec0168c4513ae05540ab8c5919460b245ac45c7820e44922e2c32d19690e2e2e285c7071632d236bc5930dae0dfa599c5210a3e18d422c46d796661b5a629c8490d2d216e14c80e88daf306c1a38593072232a442d86d70ac2009419c87d11ec21f643a987cf0006009442d85611836311464c8c53223e32ea62bc6370cc531368a08a668fbf00c462385770fbe07fc87b821f1892441c6524c478aee08d40ff4bb58e563ffa5d8cbfb1832102c4b24baf876e2f125d0c465197d216e42d8ba1195211bc6654ba19742116c8bf4ba190b61194654485b8af2216a599c7df18ed290e00e910690b7116c7d747df846e18fa347c7d31f5617ba309c23b1f5914267ac874c8927020412c433b805e069419d447f8ea61f7a23ec45d077244da1eec5711f0d0e2e28f852301060ed21bfcc6f034f0dfc87b81a68677458405741a786760dfc0d3851d0a3e142419d8c69197e0cec1bf838b07ba11f21c5c1a700620e2c76480af0a9200446cd447d8a42148c657911506b50f7638d833b08fe1c44355847d06fe069c2658cc7068e0e2c36b8a430926332c664885b19760f74309868f1779216e28e852308550f766648c39198e147428f85231976184c5238ba517722edc0b583dd10b5290e06d851d0a42147c2918bb514862e845d78bb10e5605ac8b783f08daf0da4654438b88fa069c1c5839101e611ce8918f6286ff036c62a433b81b61c5c388847306761bdc2bb8ec918a90cee1bf847301b60cec45186d70e3a1c5c0ea81cf034a3b247668f67050a0c4c2a5854d05da3d8c7a6801520311b5e62b8c5d0dae455462f48a585560c2219dc37f08e6331c19d88a383921c4418f433b806a3e6438e81d51ece413c0fd82850ab6152c2a68579043e090419d88a3199a324c6678c791956311c660861500760ddc2318b3d0516445a451c1d50e3a0a1428e851f0a460eb445188a51666361c30a84cf1ea12cce65b84af19852296617828d1665228e28f8c8b192a32341df907886ff11cc06d8cc70e2e1c44290851f0a4631341bf8c7318e215748c08c750dee1b5c1968c6b064a171c1df88a3114a)) (q (ReplayFast.packedGroup 6 0x1ec0f080b707ce0c4427b8baf0fd62a146168c1f0e9621a2217c29303f63b345738ac5085e002c18d80b707ce0ec43f5874b1a160c4427b8baf14262b6c56581dd10d1342e55f8ccf15d21924685442da30e04ac216442f83f63b3455f800b076210ba6afcd19025215b42bc839107de10c23eccd331e663be43ec8e1e9a33463c09447418c9245b2217c09d1b090f6e704817384c63532094c8f90a9615241ed831b0252415c6f18f570c2200c476680ef046a401c13f41298ada15e42a585371c5a10bc30783ef128633cc094897912a2244c0b9897b06220c3405688e504ae24dc050824b1abd05ce2bb85ed1a3104a602d81039a5e3d246884095839a448c13f407b812a30da02ac6490e4602dc28d81e10d2e213c42287690fe20704255881f02ba05841f2810300f61af4092812900aa05cc3a04e31830605e41894e2d85e210bc3078df39be623f414489129be70a2c1498a9699e7232c14589b29287250c1458b0e8f631ec442b4bb386020ab23b8cab10526250a1f5c9cd17522ecc5cd8bbf176e04ac2f684391be50f6e47c856d0aee15e416d854f0a9a152c2a487150e3a3fc411a81f922fe41641fd831b05da0bc47ab80ef220e427c8c2861109260fac1f7912703ae0c241ed8b6d166a2ee45c5829f049638b467983711c610f6e09f91270e2a1c3c1ed83130dee132c8c989fd13121dc44e2519383c614a440a876502ba049454287dba0c628ca3b8c72b0ee10f6e09f81ab0146131c2fc848d07b627f44ed89f513e627b44e284e10fb50f6e0f19193184e2e3c61683db183d464e83190b11e122d3282cc5790ada23e47f8823522fe0c6c82c51918f5a1dca8bfc2db23220fec219860f05da0bc48bf897312f2232c493906383c6418a8bfc28b16762bd44d9917f1669464616d854906360bb41789191128625cc4bc88cb124e078c3a29062a3230a2c8c88b3b15ea26cc59a8b0f0e5640f60a0903ca323183c5d187dd06da2ef45dc8b4d139a45fe0f290638ce2050439591909fe315b42bc854903f63b340049063161b3fc447e894305122c344894ff185160a4c54b8ab1161b183c219835f06d923e62b685770af20b6c47c823503f22c347f8831b05da40648c98295051a0a5c8bf91969b2f0e646cb517f852e0a3414a917f23362ebc8ca85eb12a9466e14b828d052a465430a85eb1e6619344a548518d2e1ec44285197a32e254a8ccc7cb12e1465e2f591959a623cc477b8d011c3940662a585491eae41642129018a3270a5414682970ada15dc2bc87150e1e464c48a88b712062444394917f0282078c48b83110dee234c265812522c9464e3078431231d464629788151dd31d943db88491dd1142600e8508a31f15b42bc8394a24b04dc8c44ee992b2057415986969db31d340314ea38c2a3ba26f6c5eb0142352a6f5cded1bd52c3647c81f9046a15b42bb857905b6152c2a48ff106360bb48928f57161a378c80c4b0d8a9a41647ab80ef220e0fec84f828d0a96152438a871d231e184424983ef224e0c240eb813f1d462bb458689a716222bec39681e3053e3b628c7d059230b183c2154ea39d463c2430a8d159e923452892c295051a0a5c2b685770af244948c28907122a22dc48187290b3a45fc0a086710d36245c422830d0f6624148c6c29f12b14616307842f0a6d45fe2f4864922fe34dc7108d011e0544961468297230a241c48a88b712062444394859d0ce2106c89251858c1e10cc5d18f1f9e3a185478f47dd8c1e1f726f1c42720ad18b66f1862d1c0d37b630c86171c0937ae6f686151bd523e614a828d052e32e40fd8ecd001246147f8831b1eae23ac30788ff0e520c6c2b685770af20b6c2a7854905e622d48c488f5072a3e3c24683fb1faa132c81888f911a205ac0ed8125031e1dcc3a587ad10260af4296864911f6462e5d78900a31304ac3268e070c2a38228c3c12b0c9a0af28c2c1fb00123b342b685790a920c6c7ab88eb11de183c1af9181885e0db28bfc5e90c923ce28bec7230c921a5a8bcc72b22df078c297516b884a03f28a0c199014d44fe1dd880c9ed700bc7b55137828240ea82cc54b0a924162892c1e31f591f763fc835b0022032c3fb9039060a09fa0a2c7870fba0512039c0730e3a004402091251bfd449e03f8199015d449618290388fc31f84297505783de152c2a486a920ad448e18280892071447e3958faca20f1c7415582a9060204540eb5019a0321842751cf331bf20acc7515103835204da87dc08104fd43ae0d5848ca1970494860cfc70a5d42fe18682aca15b05740dc818aa14b0c44056509f8e3a06947bb50799a3a2132831c1ed1eaf3d5c82dc1d101ed41663a1905781fa0314308505586e20ddc76d50519f42018a825c4ff0ded41263488f349d43067c05646c388620a7c75045478d86151a818c501086140666ff9007896e020418580ae9fff0494432c1db10c93fe60d580ac9fe315dc2b6870f0e321aaa7d7c22501b234027d6d1690a5d3d5e2a585491a1a03dc2e380c30c213d36338869a9e832054338915a9e7b19c480a4f19803e018c783cb9510193b6680389589daf3edc2974ed58e5219c430d869b109220da6ffc0c304fd366e40b8d1d9072186a68dc7d714e134663248f349a2702040554d0d8386073407b4d0b9e063c641de8dae9a03007c1bb85098076) (ReplayFast.packedGroup 6 0x1cac8dd90c085b3054416c5059824a028482c5073a0e6450a868c72b0c9243428f1c67123c547f64d982891339263614a828d13193fee3a78ffaa3f7051c24b50d189d6434461c51f991f240e27decfbd0db547de14a8297116947d63249140a3b7476c50951f395d20a4c4bd4eab824a04ac534480782821d944248161045a3d32284c1e30e5a475c14a88f3100e0a5c47681411d56433428490c0a3e3105c58d50158ce20c5c2fd830b06222e2c619829f0d7e1c8c80a8958a3df0a4c2058ac4a3db13a455f51eb862207a403d50b3950a049406890b323d32e3c1868c36a3c32574493842f20c52d1639581e320c614bc5a28b7323c2204a8f3c72b20c6477c51951e58bf60c2c188893512ee1afc255864922bd478e35f84ab22bd0d4e0f1872d0bf6418c1a9852f06160c4440989191256478642086490d7e1b6a8efc1e30a5e204c3a5812521821e940dc80d90315454618b915090071cb42fd835311ce477c49443538e5a418c46a891f0a5e200c0928811102643043d287e90e9606f40dc814307ce062c00d8352a3bf050486551dd85de1ab28edc29311c923ce14b88f2a3b30a5c47d51d7852a412a8eac72b15cd11fe533906314610d4e01e835308fe018a8c6d1d305162bd48c68b00a3a7249c49b918d828246328e8c6db0dfe1a5a3fccae7052625e23eec7f90fb9473e4b9828b16694736472828b145146fe5b68a7f17162fac05091be9dab167476a4ca5852a3292094c5730251245614682971229472e14682971205241e1468297120d46c620d91b0a3930a5c1468910a38f40dc2fb4145828a44f28d3c71d15ee2dbc06180952036469a8e2c1410e523b7c85e861916971da44278f4c96931c745768b4b0c1e030c04a8b4903ae102409f90b0a3870c442fb51c1852e25122bac1250ae946fe0b491b6a087410c1f350d3a1a60be26cdc4ff0919201e204880383c6366a3f7c14b08ad1dae0a083490cee126440188070fde1dac36b81b302c146f62ce8f1ca37706e41f851b9828225627fdc1df1ff546de0a081251fd543360f190cca36b1cb42974feb83b63fac0ae4ff789d23fda784c4f7098d040e78481028a8316742a051b3824a064a8d8c59d1b3546be3248bbea35b23e48d5d0d9015d427e017909e9b371cb46cd852ea3530d543084f0b86923c2a8d3c72d083640ea755c4091dbd35ee7558d811aee0eec6bd51a58e1e3f22782cf0506d63b8a7c0c72b02c23e0434b51a3884614da8d0c15105ad467e09290588a831ca42a0519d9b56337c1b88d9080ab19c40a08054a27b15fc89e4bb382322eca8cdcf311b460f4c77a5197822e115a844c16b211242aa718ce31098d064e0c981af03293a8632487250ee61ddc42488631f361b8c37f8ea0a32b218c855519387f60b2a8c7c18f02c7132c285415f82c606c40af5187825a3ee2859c1dd09d630e482c8815102603643b2874b216545fe0dc818ea2db0cd43324e33853e38ca8afc8590db545062758c391f3e31c282cc4eb18721d3c0ca4ea18c2a1a52652c29711dd2c3614a829711a121567e0885504fd1fe65ca80510c1e1fe2094c129161a3294387831f038a3f2438c85770ada08dc35682d7000a356671e82971d8105ee0bd866a994b21cc586c1290e1e3a8418f8fc9038a2c342b689490e1e1c642bb86ad194a356482c8ec1041633cc174912396760a2c4bc5059852e0a3471e820b122a0ba445b4e3d9c7a0ba417088b89c7b24a416f88cc994b152c2a4871904f638f46524b0d8ada2c32825c8ff052e2b9a586c70f1f920c6c3078d8b0a9215e42bb84310e321c3c7e486ad2096362c75d81fb00120e54586504ba09641641499107933a43ee1748ae6a0b323f44bc905785d6232a825c297052a23fc17488b49c7b0bfc8af82589ab335646c0825d1c79360e6c182631da53566131825f1ab13a86094870f063e3f24750501991a6049445b4ec19d820ba417089bc9d832dc416f89fc9d7f0a5c14a88f49d773aec76086151d7d401e7678d0906ee3ac2094cf83025137ce27a850a982b2cf4145897a80f701ec4bc48eb80fe450241fc28d052a20fc2ce8a98863737cc14b828d052a23aa039c0c3063630540394ff192a20a4c55f4f83848221ca7abcbd30bd22f5a78ac5e90bd62e7a716c0c508752a3e41f8ab105122c3a41fc28d052a2a3a3ccc799107d357e0c183089a332efc2f68b9a972b014410c4067972a019a685c5e90bd62b0a11ec7150e3a1c3c38c823d04f931a63388f8318d123e606390fa8fd72b2c14989648f0b15f465887850b4d1f664ae8973085f0ffc4a841298a9615242bc856d025210bc1c8839507de184418d819d00623b3411a9018885f04a447c856d0aee1c3c38c8d1907f6357c21186ab085e25e44a887eb066a239405687d910d31c54387904a8fd725944658d0b026e440c7f147d992f602842f686491b5d10be2b6857907220d1c2bb87190e1e1aac2a582db0ab617ec217823506360bb428588690fd60cd45d784f5015a0eb414987d90c922fcc6038c2f013a0e646c947d99e2a1f6479a83bb1df11fae26591031c5a27b45b38bfb17a6050405b83e70fda1fac3db884112b20a7c5c3830d0e8230842f687230dc538b63268d0b137a279405b83e70fda1eb415e82b9025a0a7c6f1c98906162712685c64d025637f2434c9fd180a)))) (q (q (q (ReplayFast.packedGroup 6 0x12cc1888e31118d0f7e45c86710c1e230410f82db06ca09ac38a85fb0e32123c1ef92050c8a193432488c3119e110c1868643094e052c15343df909e10f429781b3036249521a9c72d052e0d94307842f06a6186420483df123e050c7a69271108a23743d9830b12b20a7c498435383c61cb414b860f23fe418c40a8923109219bc34d861506a510be1b2842f052e183c38c8443094e1f8c09f81e30e5a183c860835320c604942ef85e911aa1964495442f83c61cb414b860f085e10244ab925b123d10be0f182970c1e47fc8318815124221243268ebf0d3224ac30a831110050e86105834f85b608f41b291f3069e14241d0860f0c961cac1b2842f028b1cac307826b0bf60a4c7cd814524b22a72217c8fd124e10bc40341458e5647bc1498f9b016e2a7440890cd0fd20512284d1f30e56183c13585fb052a0a5c47991f711da10240f1850923fe18547a0434f85b60d341a783a191960a4c4ce434f8c1e0b6c1a6864b23e608f41a787eb24720e82325cac5052625721d0c72b074223f44b5842f1f8d0e8639591ef05263e6c8dd8ad3102a476c337884906221a5c3248900869f47cc3958ebf0256240418891db09ca45fa1a6d1f30e5608f431383650c1e17ec14a829711e647dc43b88790812078c8ff88151022200442487e90dae1fac91c88f70cde050c03c869d09323c5c85890c1020e1d341a6834f0c9600743fa80b90f021cec19383a107c91b5e8f981e323fe204c3a58ebf12020c4458684e523bd08f6387923f10ea3f2491f887502523e54194800f065601bc06181ed033a1b5c893823d072121fe8ff866f22d121d6094820b1f2a220c4408875052e2274171889290eb21fc17188749103183c440488391620a5c444488191022274441889324ea229a440c29710fe220443a840920c5226e43d8297113549ee58691daa3e7475c3fc4901a3e60a5414b89009d7f078c39384e31f9a20543d6812b0ca20af23f5cebf0fd5492e10290dc9f370794205852e901713e49254055880601523bcc5530aaa184225cc51b09721b04405418f831e1de47cd5279828219c4907527789960dba8b2c72722c949b6393812524d944360e880fc9f6f04948864edf83c647fc7db872b1dbd49d62059062a4e71c8c93950798e5219242f390790d29072e0e58f7aa4e7077c9324eb982d23ae27b7c71d01ee02940cc80a31edd45960f1812b09c6459232cc7150e1e141432c86f6a4e3078c0a0872920c6049430c8b4b02b949be27a85329e6f06a479b4ed588223b52936c4eb22fd49ae2e585f2a4d31ca49324c6b8ca21afc635525b8282496a933c8671f1545fe0ed8fcd102a204c3b2874b22fe0572932c4eb0c9248b69168fcca3bf078c092818f0372477a405c80b1049498e2c085bca4c316042dd525f8b9617d292ec2ed1f91182e17190628a8b182c2a2525b8ce2491a92cc497102905160a283e6a4af1c8c3238696a4ab213c42287f10f660f9c0a282c6a4a70b6c6c552519f8a056a927cdfb0c2a37e2926c1f1219d0dbe223836ea497112c1b7486986663bd2226c60f0e323e54226866a8cc319844345249a206142a354c42900de1aa224bc849092e191478b52478256193490750cb8282078c16f90caa48b110c8d5c4a70946053c1af515b865e0cac251507d865e19042ac4625838a189283bc31f038a41da105c2ed20fa082c7bf507789520d7c00482009f5b16e43594edfa19a3b7c83b8f4c8daf37fc037819d010246aa33bc66f0e5a3eb434d81b3109e1fc436b44978cee051c38a871910021edc24b4fc78cde050c0f1852f20762054116915a900f078c8ff880710293ed60f181271f8e3ed2921c42b0e8549061b18390a47f04a40fe469d83c647fc40a88010eca19bc0a18499216205741a7801d00c5125e24b9081086e0a7432146998d3a1bec34c523d8c8e179c79a523b8886128a91cc4431f1548de39586710d2e213c422843d0fe21ecc29781b303620f9c89e82c6a46b0a7c33882b9246a1ea40dc9230a46b0ae43d487ab0f7e211c17d86f90d291ec633887b0a2bf1c8c5838aed15f62c1428d86710d7e12ac2f6915ea46719c47a6829f1f5a21140d892318f662562917c5ed21a148b640a88131092210434b86ff1f3548ae1ea8d888fdf12a43f784a2a453021412c4bc1978219345d652278c9a2fd2912c4b90fe63182911cbf520c62d82910c12b1571487e59c8b3f20c62be290ec1e30282477a90dc0bd1987051c66152198c92194459552178ca23822903d20710b141662f6921503c62b1c1ff90170d7e2aa4185905914294856324921488e313b4199812b0ca211c437047fb89da0ccc095865123a211c623887fb10c5474627686510dc546ce05091b2a08719248e84cc3869219dc82147f799860d6c1af800900961fdc89380f6a1931c9c81d48238d7a05ac41150978e46139c0f190970dfe432290ac72309ce078c8395213824e064a719c24b1c6548460ed8125241f443434b520d91aa2474905c0a1024a4802904c2ff04ad450e17481e320c623548a1891ca40f19c4255520585b60bb434b86711171450e05084e92285145e28b91509f7b17b47de4c5398a6217a57fcaf3053e2bfa901c7230c9248062f684f303261de4371508583c202640929084a3ff1cac29751df9f8e14a28ddc2e90e56477a8a1c12505d2) (ReplayFast.packedGroup 6 0xc4c47486490d2e211442387b3103e210486282c50d7a31c4101829d11c2132c04a83091c6202341d8444b83e21ca414b844b175e0c3425ac1db028219c4092924702ba24cc3b0829f2461112e094926b02520494827924e888f07c414b88d5024a111c5d78137238e493a223c29706971ca449586492419038e3948297124a238c0ed812501c508f6324920a81c70504338815d24f21d8432487b312ee0b14186829f1269035e14b829500e604a443d91d91f2a362c179812924c61c3c06b8311238624042f48649066a199479a40d79b160b6c0f88729052e0a5458681db024a035c47b866f0286443c923864923161faa06bcf8b2472471c31a91250fd501ce039823d13fa0a544cf80e30e1e3f2412080d70896038a11ec70f01c63f2416d80cf00e6035c28a860f04d604a438a85fb0e321cac11e8893139a27947ca840503fa087c105829b137a1e9c3388f59246e1914324864d13fe27b418689c522a227d427d84470246190a11ec0d700e6038c0f6870f1f920a541a5823c885f0904217434b8e1e3f24292824107bd08f616d860d0c1e1c644ca82f30fba2644204859d0cee426c4cc40e380e6038c4fe82971199038e06b860f0a4a2e8c03981290a2a183438785fb0e321cac07188931196273444889e5111e3e5414981e5016e189c4ce852f18ea082c40a8811103a26f43db88490fd20c5c3388cc307ce207c4f983470696172483b84a905b604fc7a689590d2e1dec2cd829f0c9212d42a340e38c1e149406b8433174601cc0949261052e46f445e407380e6035c071860f1fa21c3c11e8fc905b648fc1058b710282112c029903b217a432437d8761186e1ecc18682c5053e2e3a225c52507bf183c921423d8c1e30145de81290c1a1c3c2fd87190ff225e4105805b016e2dc46618c2720ee0b6c8f590851509038e06b807301c6183c7e8870f041608f40f68fc907be112c16d872d0a4a183413580530c2640ec0a091a687bf1c3c11e8fc905b6035c03980e304161cb43078fd1169e05041ef844b8cb21d0a1efc053207508f606b807301c6082c39682970c1e3f440f181290c1a1c54387871912be470429389290a5e2054400902112da41dc16d83de81c71cb414a860f1fa2078c38791f31f920b6c297844b10260c443a5823d142901ce34e80e301861cac0f180d70c12183c38e870f03da3f2416d86590e862064029802700e61b5c11d8dff012a23e412d81d721b20c3409f90c7217a1d9440a8fcd09d6301c2028bbe8d3b038c06180d70a4a09ac38781ed1f920b6c34e820b0cb21d0c029823b0dae471420d8b488daf0b6c38e8053047642c404a901a8d3b1c3c0718fc901ae19643a18819004e01ca32cc0d70a4a4612325c03100ed038e30780d70c9648fc10581e30a4a2e8c8ff88170eb63564831892716c62d3402d80b723ce038c188830b04c62d12325c60f0a4a035c5d18297247e082c0f191ff0e5638f483180dd12560c448a14527852a04a443a889b1f29142613d8f7e892f078c8cf922309d23fd48d9444b852a2bac82c8ac0874717a43968c392282205c3488d1c8743077c296881510261edc3a582c703720e8a17acfb503720bd21b7c4fd06dd03764098841102a212406e40d78252035c1d0870f1f920bcc221c06f085f3b240ce43a181ae0d4e094834d8e1e49740fe42f5824e3ee211ec1e3024a43043d281b900a6062c048819c81bb17a482140d78a4a183c38780d7069a03743fc908f063e082c0f48a8512f202644fe8b710282079428a8d59024a467c06891e881bb0d3406b823d0c1e1c5438785fb0e560e8406e88cb137a2794338831f038607a44c480991f3631d45da8815072e27d440084c9086e112c8fd89f281bb078c1d0872b069a035c11e870f063e07a406e88e5028b249c171812505ea49e206ec70f063e07a40e181e30e560d9430787150bf61c646ac8145085e19c40a08edf081603749238a5f176a2fec9328bff06a6301a217cb63081610ba0a2c60f028a192a1d0c129069f082c0fe434d847a14943078715052a0a5c1a6904b211e082c46689291c7a0f7a1a6c29701ae08f430787150e1e17ec1a6834f1172230418f8409038607a445986710e5a14548fa88cf061a22ec0b49151230e231c4618353888e13ec262434f869a35641a6829506a608f21a6c34d041647da1a6c20b05d20d3206bc5250a2a183c16d83a1069e035c847897916e227f40a091eb2165035e1a783a105b6183c06b91e111950bd649381410c9225ec188830d11ca474c09290fc81bf05043388ee881af0d3c1d082db047a183c06b89bd13ca02dc20586710e5617ec38c8f9b102a204442484970fd21a5c4f983e70c9a0d1c91d89ec81af079439582db0a2a183c2fd84430816037c06b8b63062e19c40a08f81217a19243b08c070f66207c3a3830d058a0bd45c1444385b6183c2fd871920c610be0f291ff10221fa440a884916c602dc8f383e706220d1c5b98ebf0c922d9c1a2923b16d50d3e1d082db047a14943078715052e0d3c84788cd12520f7e0a081e30e5a432c29790c111ce204c0958311061621044b3897d127217a484890ef24ee25c21a7c72d052e0e841a7821f05b608f430783531182102445c8671062e183c46082db0a2a1c542fd83df118a125c3f68815104214bc29381b303be132c1f288b3072e)) (q (ReplayFast.packedGroup 6 0x27f44f289f9119627fc4e28f950a360a4c39186bf133a082c4de867122a214644fa880b13e5035e03d830b0622015430785fb052e47dc46688c1119e22ec10587290a3617a432486bf1172481c36d407b825201ec38783331f9101ee02a807300f627f44fc8989119607c46c581dd0526026416d899d041626f406b830d138a09445d789ec84a305a4326812d057646440c540d780f60154465807313f2183c4c480990252182493589ff01ae2624465809913ca142c05689db09ea17b44fa83ad1b2d035e4fe89ff0c9204a44c489ed026e19940968ec91a9901ee02a80730c1e04a42fd829723ee233446488c104161ca428d88b90ce201ec18688bb22a2231c27b850a80f7183c46088b324d6233c2f4807b0a1622fc27a87cb118d01ee46688cf0c9222cc46181370cca04b4704405580e61c3c02a80d7186207c41288311061630dc5c7807b0d7e41142148bf10bda0cd45de8471183d0946039805501ae30c46c581f10c1e301428d8129150a0944199cec91f060672128c2db12f247cc1058b7100f60504092830d01a22e3a06bc05500e61c3c06b825106920cd4039805501ae0944094831124d60d248228429247e082c930870f018607a418f82db061617ec1ef924f025622b45b48c2317121c9435f8519066630321efc1a90a150d26061870f03d20c7c16d830b06220a542fd8ae3115e30d45c6820b0e4a1afc5b78519184a0cce1208f6e84a31c3c094831124d60c2c14b897523ae25f449c820b0bd224a414f833512ce199409586511d52427470440d782520944199925f096a04a438780d704a20ccc92f8fe724c23f2416d8055052a1834307871907be049450a8a4911322984544820b1f2a17a451a924506b629d41a4876b1e1a014c1bb819d1f0e3b6a1efc70f03da04a492f8fe724c20a5430783df249e07b4061871d213e3dd4099806b03390f7e5638a1515d62b043e5926f15b90cce12880d700aa04a42ba813724be0ccc930924e866710a435492631bd5094638780d71f920b6c02a829500e62b8c540820b16de0ccc02a80d700e604a4457860f18060a54571860d186a49ac18985e9085a2eec1288c2506b63c2a128c20b0e1e3f2430683df0c260944226442d8252110a199c30d171a038e14f829a81af0a5c02a8073025225d4473812501ae142c27f910301c50a6e092814103b605743b181b78f560ada071c8e724be02b46f6895281af239c092860f12be49ac4be85e901ae142c4a984f52331035e4be8967026e199490b405580e6035c071842d0e1e07a418f82db02520c44185826b00aa033c91f821f04160a6c3d38f59066a411421492610c1e17ec3328741067e06dc0958b67170e2fec6108bd3062e19c435f851b0e463ef20dbc741208a10a4307826b0bf610bc0db8c2117e60ccc77c41b78e821c8c2a386710282149c34b81b7109e21143b487b30956057c8628b8716fa32c4434454796ce2d742f687fa885f2e945ba8bbf169a146c18a86bf05761c8c3d8405581ae038c2fd870f0c1e04a4188926b00e610b40f4831f05b60c4419a86650e8210bc10587410a8e04ac4b28b6711562fec4548c2117a60c5c02a45478a1606a46fe452782ba49e43b187230f560aec5c8442f92021fac0958ff10bda13b479b8e08885b183c0948c010a360d341a78b6c869b1c3c0f4831f05b6050480a40e3885a362c09480e3069a10bc17944b58cc2003e0078200885f362c094842e88970284901442d8e1e038c216830d00e6035c7e482db247e082c8df442d80e6035c0b9ca7f18661c8c324920b17d5038e06b80730c1e0ba491f820b01c605cc0f88baf061a3aac09b80ad0896050425a88e514d2078421644b585d2076c2168965170e2fec28d80d088973aac4938a33013235120b9c2e90c1e29fc600897316da049428d814101a20c345c540e3a47e082c06b80730c12183c09485fb24d6038c0b9850b015a132c27a83ad08960c5c33881410a4e1c8c25a452792f62a1c6038bf3185e02dc0f0851b0efa46ca25ac649096a239452a8a5f14f202742f68d96896b076c9058bc912a22f9428d80b71045112e5198b7316ba08f6391823c82e704a49358eab026e1d043328e091d9205ca071ca7f186625cc09287230c9202649008bea81af1c3c06b8fc901c60bcc094870f085e3f22223c125249d09461288dfe86a713fc285434b8bd23cc2071c35301af035c105829700e6183c094870f0bf63564223859301c60c44185844b24d60cd433287290a8e19c40a08f4d108a1ecc16286710b360a7c49d40e3888e164c06b820b1ab21ca414b807301c607c41a58baf061a149c33881411e9a21143d982c5096a0a7c46b452791aa2464490812503b605a43268699109e1ddc8c7434b8c1e035c1058d59088e164c14b86090e2a17ec394834b0282149c7a681db1f6d111e06b820b1ab20a5c039860f02521c3c2fd844706220c2c935844b066a0a5c2a38671052e19942cd896912aa24ec32691890bd60a7c84e8ea88b371ca42f4864919a21a5c42288470956210449991d1125d151e495891d066a2484332923c88970c44394895b124a25dc28d86710bd24792223c0d70416356403980e301ae082c6ac84470ce207c439482970c12183c38a85fb0896149c5d7830d11be235c326812b10a20aea293c8dd0a36050433883170e52) (ReplayFast.packedGroup 6 0xa2c49b8927049605a414f82f6885b2c0448981690132062a1efc1290885061e0398187051625ec3248723028a015438783df030a0c2c19a842d085e24dc332824b19090f7e039897b0c921c8c02a91cd241625420c3c055028a061c38780731b160b6c59e891315ea1c8c0f086710282491c5948349066a47321a4c6490e46482c58d4187828a362c02a82ed063505160b9831106920a2c144807300aa1c3c0a28fc905b60c340c38ae114fe2e2c92e824b02d22db414f91b921aa0bda1a6c0c500de45aa0c3c72b03c61454186870f1f920b6c18882890bf60f7c22684970ce2037c3e188151f9a132c0c38a3b04960a7c8a891b905ee29e43dd8165100a3dec21b844121ae29ca0c3c1e30e56037c40a8fcd09961e4c0a086710a2a0c64092834d02ba19143b084810f66177c862826d04de1db40c38266892f1cac519812522fe13a45ae444d8e56078c22686710282491c53480e3170d113651982f516cd0f7e395870f1f920b6c92e8a13024a47b48bf4145a39e1cac18888e503b60c6c387871905d204948bf84cb09a605144b782ed063e070c0e2830d1ef6219c16a418f8d7a137c0b5818e869b049434b88470f560af20b9c3df06920a24039805502521c3c8e7926b15c249745b6817306160d342178b8b0496361c641417380e605ca1efc3df069201cc02a844c88e31924395922c889b1cac0f1851505120c64094870f0bf649ac2168fc905b61134185842f08e2497424b8b73172219c40a0906301be45449238815185e30847e684fd02462fcc1e58e32892f17ec324909716ba1cac0f185150ce2037c41086bf16f911c65748649212e2afa226cfc905b61cac0f1851505120c645438a130c92497451987db0ce2050406f83fb0d2e3e043c98815104221140298fcd0daa1ecc07f90c5012209b4133442d85160c6438785fb11ca25ec18d82e903d20c2c18f893705da1afc8c68f3d124d0f7e1a48073085a0f7a223c0911a1910b63878fc905b61cac0f1812524ca45fc2748bf287bf0a2c039872b03c625ec1749264869301541a4807316690d261a4831100e60154514805500e61c3c1ef8fc905b61cac092917f09d22c6a1efc91323e246ea1a4c05500e60d243878fc905b62cd459e8649212e2c6a1a4c2e900e601542fd834907be2cd45148b3d15ea14540f1872b06160c5c3388b010d7e037c41043498e1e0d241efcb3524e62cf21a4ca29063607a4176831e85eb1cac17a40dd84be3582039c07300aa0d2414682950e1e3f2418882db061a037454c8a2b160649740718af68537105427480a107e103760398055069204a438780dd24be48fc92e8729061a1c3c7e482db06220a3414d8a19143619c40a0829f12b21ed43d987c1108a428434b8a250c8a13dc240429b8e1e3f241888353024a076c39482db051a04dc14d8141088e05742c98b4a85372bbc2f58dfa81bb01cc02a834901ba1c3c92e8fc905b60c440f6828d0536289c50c91c520c6014c1fd840901fa0314510429b8e1e49741868fc905b60a3414d81250e5249c48bf84e915dd0a6e5798aff053503763878055052a0a341a4807306221ca47e482db152a280c092917f09d22a42039c05506920a3414a81290e2a1c3c2fd926b01ba2a6459f81ed0bd21c941ef8b37085a2c740398a2b09e646cc9378777232a2cc2216c055167e04a459592190cca10b21efcfc924ba2bdc0a082db167e1c948b28b2b07be28ac58e84150142125a1efc72506162c0c35f8519165e20a459890911e9e42821d1c1ef085201bc7ef853486972c2c58287cb160d037606e870f00aa0d247e482db025249ac14685fb074649741a58af9163e17ac7f38ed516250d2e387805506923f24094926b01ba0e8c92e82db0e520a342fd85e907be3f9c9308649069611342ce830b0a02457c2138530889b1ca4324834b0b3a28749058b0487bf015409485fb0cca192466883df085b10b4185842f0887393c12e8ec91b5d10be2ea8256885b04dc0958e0887bf19245788b170ce2482c34b8a23108a0c2c2558afc87471c3c14a92631a163f9c41f8f3081bb015438783491f920b6c394828d052a037454a8b3924ba2bcc33881410c921a5c42287b3058a2bfc1859211144d0376387834903da3f2416d828d0bf60e8c92e80dd243e105458f40dd83c61ca42f480dd242a46c48ff8b0507f6102403780fd018a2c521d1c28d052a2a6c2f4921515210d2614b828d063624541a491c91b160b6c176890307460c4418688d301c624121d1c28d052e0c6c1a491c91b160bb448181410ce20b6c39489170c921a5c48b85e90e2a211442387b310820b1463886db053a0a7c26586bd120a243c0c183091c62175483a434985d20a5c1468349082a24221a4c297051a0d2418888d303c60c6c38787190c1646d48e5881505da1eb418f81c505aa0a7409282b68693078c14b828d10fa04a438a89170bd20d2448683a30a8a0ba493488d312120dbc20a8c79121d0e8e1468297122e1c3c2fd890b07be102416d83a3063e07a446943df851a0a5c48b85e9025249ac18d890b0812182c8e582ed1d950d2639484e30c8e41ca199c011019640e2128c12709de219206bc1430cde01ee174924680e71c3c19a405582521c3c03d81e9063e0ccc03d805500e604a406b870f03d20c7c16d830b0622183c38a85fb1126))) (q (q (ReplayFast.packedGroup 6 0x1fe4740480599fe3a2c1148e108b031604401c5690b7d01fe03f80ae81c7038c67e8e8506ee39aa071c0e306e60de467d40e39a060dd4738404b87d6038c07e85c700951fee2d185a117e11fe667f83751cd9019e406801f00cd198e01e803b1c1d19063208662860300ec18045d58baa18423fbc72d22a510460ef9032880f1fdc208840714951fde52a83fd14bd1fb685190528fc3134c5e747dd85c649e23edcbd309ca29523e5c72d082a17ac7f247c9a36a16748a947bd8b3a188a221c7190b1246ac22147bb9be2118c6f043a782d6134c1d3447d9d1239b473d847d1d0d1ec673087a79d161a4474747a58e5a3f923bec8390c3903e60e281d101f10ca6195832907211dee442850c8ee316248d4476d8f5a0aea3b5c4e70a590d163958ed706891b5e36b89588ec70c5433882e1053e215c3de87c90ec325640dc82fa8e8f13ec37b470383ca1c0a08dcd85023620ec1ea83d11dc11c0e04d8ff6841300fc10446fb80b6057a068c12502820b8c14f816901a246e438186d7a2761ed2201c40318011b561488b268d5319946fe469d83ca47fa34bc72b10fd19de1aa8a6a8cc7047422b4661804e01c232cc6490c9a25a2313c1db024a42b20c7c31f038a0b5a0bfc1db031d05ee0bf817a8c27090411b82d686f71f841bd45c9877a37922cdc5e70429155e2ab86190c2a349a2abcd250c2e34d22a3c40114b914c617492728a4f3c7c30c86171e61146627484cf14f113f670e826d1c9112d62e3842a86cf0d9c7828d2088e3348477183771e39113600a82ac888716241ad4437838a416a1d0c549074110be326864913e10a960a682a487d7071488643df8c6e12d21d1cf8f0b120e42137c11104dd0e862a5861084df09bc870433f89e6137c5f143018aca3c62137c5570555065631b8ee4830f01fc03e81d682e732943b841719b4e0974725414582320c04153404b80960d7a044c4e9157101ce04481d680ab01540398145131a47f20a2c05500e605c4387818703da3f2416d812924ba05140b98311061a497c0ca89b3130226a405085eb0a6e10a493089a70b3a3b246d54195851a26f44c489c513b602841258169053e0bdc3e187c70f6e1ddc4ac81b11f1105ce3878fc905b617ec0b989b3136e268c338853707f610a44d489a70b3a41e20b9c70f1f920b6c14689bd13fe19c4324872313b617b462986e30db613cc35f8de2828b1c3c0c3807300aa49740b881290bf60514188830d085e05cc4d989b1130226944d187290a2a05a4338829f22a2461c4d789ad09f6048c92f89a90bd613a47534173862217ec14689bd13f226244e28671053e1454395824b02d245448c389f513da13ec0918e2f09d2276a0b8c9fd051a26d20a2c70f030e01cc02a925d0bf605141858171136626dc4d889a513461ca432485e90a2a478a0b8c319051a26f44fc89ff138a19c414f85150e56092c35f90d2828b1c3c0c3807300aa49747e482db028a0fec0b84145828a26cc4db89b123ea26020a2c28d137a27e44ff8989028a276a0b8c1290886061a0a2c4e70bda1c9c0ef8c390142405c40986ff0f22099c13683a081c7070c8384073832a0a2403981870e1e05c40718ae703da0c44186814514262a9c0ed8125049605a455f80a103161dbc3df82fd0d8240a456d40e382e20c44071817302e2061c387843681c705c403981870e1e3f2492e814505b60c345428b7101c62e3a0b9c05502e20c34217812924be01cc7558137089905c609481fd032a0c6403981870e2a1c3c2fd8fc924ba0b6c1ef830b067e0e8c0b98c31186e2dc45c7851503c61c9c35f8141053e092c28c82f9184e1f0c3e388290f6e30b4160817104de07021d1c187025214041008ec90a4d0cfe38781871f920b6c039833f02e630c461b8ebf183d0cfe02a870f07be0c2c217818724ba07b47e4812924d6065403985fb0e320e8c19f926108860fec21384fd0aa215547f184710fee440c0d584f904023e0c3f7800d08a60faa293d04f1f0634347a944fd8e1e04a49358443084e0fec1d1833f0bf61c6430885530b120804764904f1f06003468680f71ea6074427c84a908e211641f5c4fd07d63d248cd43df8e1e061c0f68fc905b604a4935819500e60f7c61b8a85024a149c298926d186114c65f884f3236649bc3b782cb185a1fa41fd842718c23012293cc37026e199460f8ec90ca20f6a1efc70f030e0c4c7e4925d0252015438a814507be15542ea852687bf1c3c92e8fc902521c5429b84270c22154c1ef852784023b247c1800d1a1a229227ecb9b17922f7490d8b5c890b121424686350cc512d683e8488892f0ddc66e44719c82097c77b444d9bf6097c6de444384023b2403580fe87bf096400582008693078c1748470831f04940c7419580e601540ca8a29062201540398b1b0252497c0ca8a2916761c3c59e85ed028a0c2c217864922da0f7a0cac07300aa2cec1a48b3d032a0d4c0a2443783de212a0cac07300aa076c59d81870e1e2ca40938b1b014213bc7e482db04a2065432681410ee62bd43b2884924ba057c34c822d152d0d26039805506922cea216c4e7162d061e0c3842d05160a34465442d80aa061c45b82971365061e02a8073085a061c891442d80e601548918311028a015418680731b160b6c18d91cd05da076c092918d0f761ed43bb87c1085a) (ReplayFast.packedGroup 6 0x93e0b289f1013e07b4105873d13de1994324824d932e09c44f84165813e07b4399925d02ca06e618f81af9f060646766819c82cb027c0f6873d13de27b404f873324ba265c4d682890c061ca42cf8165031317ac4e9416584ca1e6430e409f93da26ec04f89c3053e025c4c3816905ee1f143ca89d3014217ac133409f813e0c344f8409f82da27b439289bb03da025c4c3888d0bd2059414a828d132e26b486d80c313de015433882e10ec2192414289c304063a84371885f0f6e0b1c0d881b9013e06440bd844682db025c0c4898682cb26ec4f6816d132e17a404b89870e4a0b7413287930f1e1e543c887ad0f6e1e6c430883502ca062436f86ff0e020a3c31089ad07f61d0c39b81ed1f060c7a0c4c4cb09d6142c4f5416582ca27ba0b6d0db13de17a404b898704ca1e4c3ca87ad10c205962f486d305c2192415e866518e23a640c490f71ae5051e01d856106ee445a04fc13f028e279c0eb409783d21a344f790cf132e025c14a89ec812f0c444f8868d13de07a486789970e6e0c7c16d873d13760c2c4e1829f013e26b435f827304920934127816713c20be417d90a1037606e40d7816502da27a428f87a1118627b428d829f11161c942f486010f3a229c6b78837107a20cc04b87ad0f6e1fc425582b9058214ec33986750c9e208a3d0c0c31bfe0a0c0eb860d1ef10be618889f10d1a27bc0f490cf132e1cdc18f82db0e7a26ec18589c3053e027c4d682730492059c4f087c50f2a20e44f687250bd2180445382690a86230c04883fb1d5d09ce18889f10d1a27bc0f4873d13760c2c4e1829f0d7e0be43e2879504ca17b44e9409f8d7e0a24102824b013e0be438287c50f4209ca3cec41913a51a3618889f10d1a26ec3b0830b13851a363ce831113e2192434586650e46362c18589eb138627b428a83150d7e17a436d8861108220e43e08997041626b4301828d104a18743468e668f830b9c14a8e668f3b0c444f886490d16199417ec2ed132e09c64f682950bd2403c74c409f8d7e092c04f81bb037a0bf486a82c6810b033431e919680e709540428072813f092c35f82710f3e1e743db87c1013e0b1a4afc0b50c06203c81580e892bb0bbc33f86b292ab0b9402c81e1024a40d4643493b8e5a22742108c98903b0774816446788ce207249cc2e505d22b02458c8b10ca2489a49ac5b10b6e15622f8d15b094e075c08990e08b7b15a42de85f0926317ac2f68c20925f17ac2f68c368b7b15442a585bc925729ac1d187f6925337ec77b84651e4921f65268bd709d62f421a1c0370685208e0f98822908b036443e452d882a14b23d9c99d024a284a3b0c2e1053e19c435f8761108a45f236bc2e1053e1b5a3b0c7b30f7e1d823b6c76d0f85249636d87010c39248e02d815a923f071418f465f8256078c0ae46578cbe195c2ac490b83da417a0c0c181121523a601388e8923319f439b86b287531b342ac83a9098d243e33e8cd891f723ec20c8ae08d8f1c3c38686c6921705f400c49038016458247bc2e318d11b3636586cd0ab123ce06283f6814f00c405348ed8aa217d23f7c7350fdd23a60418018868715e41a148e180fa020c7b648dd806e3d7246bd1b520ca1262296c72d0a590d360f6834c91ab19fc38f444583c201647c2405180a21112463c00d2251164679f821c888b16441af432f865e11147df43a5860e0e92462c63b055123065e086510c922eaa45dce011bca0ee46f448b985020a0c065821a8c7b18f431c871e91632f5c3248bd48c67090c09e46318c6618c438f48af83ba02640c846698aee19a2456c6bd09ae1b62455c12f02623efa13bc0bd04ed22a665181d68cf319ec33c8558914f180420686208fdf19f435546c786aa33640e883f68d771cdc7e445b583c21aea1f0c5af0b690d6636486c50e260f8432e865b0fde0d6436348a58cba0f8244ec72d113916d62da86c68e5f1cbc37b489d83ca1084297489b893a013c1b048998cfa12a2227c44f0991224e67f8e8b06ee39b2444c889155922462c6871e90cb1cd4299462d90ca3bbc316488f9f3a0a1a3dec7290f7921964328f009017202c736485790ae39bc749846f1b952226566859d1595220e0ee8099211122062eb83ac8daf06c40d786d690ff499c7c847c98e52106c3e44007800e331a43ec03d0c2a1574116857b06e2447243dc5a10c3d21e608a8c7290a70a3442948778d923c2243ac2e3237121a639a8fe686df1b2c1b747f78d0e46821d1c59117290cae1958f7086530ca41d145358fee46d221fcef31b420ef4788440f83de14d2202c1e324a10c3e1878be687fb103c21f83fd080a2f223c6c78d04651e2e3c58766881f10fc5f583fd887e103c1fe8c00909713742748c10880f101c42548659e56119470341ff8ae607fa1e6c3cd07a239aa42bc8571ba211a46e3485788da11ac73a45198a322faa428c43705ad212e51f8a47080228f241fc0c301ed1f6e3968fdb0c41146628c87da896b03fc6868437096918462c483ef0c2120ee66d83771aed20a62d185a1183d208e01f8efa90432f4c5e884091785207e1368818903b374c6ed84631ba920661148d0088cf119c23784651d89119e75984671d5920364068ce519ce118c676480d901a11bc2328d2a901b345c2338d0e90173a3c2378dc8900f0034895436b9cee39b41b58cfe8ff3)) (q (ReplayFast.packedGroup 6 0x212207c4f7081d1b7e39285e90dbd2896205840d183128861d18a6a912315b444846818af2413a0a5c68102961292353c56b0d4e315a13ac2750e02411a50dc0991ea928661ea8e7282470b8409149f58e5a188a4f9c1251a7527c622084a4915f1d2c4574883824a37223efc04f0fbd1ad626f88828bb7026c35a417582ea06b2046c08d0bb609623b6c76d214127be85380f6910b110444284fb039522461218d068d03128c535868105550c9e08383268cab1c942f390aa84cb077c13245ad8e321c3c35645ab83c2016c7eb87bc8a7316b429c85aa8b131624448400f801e19522e8c00f0ba127ae0079094926b003c49a4657801e195a474c00f11d10ea600783a88d9b003c3664181801e0602455c00f115505d6007817487c3003c1f04359801e0d6233cc00f0cf105ee007817a8a8b003c2a247fd801e1ff24f4c00f21c10f6600783d893cf003c7ca4149801e0522224c00f089117e600785f88cd7003c3354019801e00622acc00f0ab1278e27c850a93c304944b5c67102820a7c16281b7836e1ed248ac91522450f7e2a683de8e8f077c4b5444f8d921d1a075c58d01d505f60be844e9387003c7df447f85d211fa4ddc72320850f7e2a983de81bf0b8406f499985be46da4cac2e124690a9634182a4931b076c8cf41a189ce06824c3c72b218525ee20e8c92909713bc425485582ce21522f7c5650bdd25e60628f6c92ef106404e85eb1add25b6396896c923f137491247978b3e188a169c3990f2d0b4616982d10e1a247a4bac7250bd21b6a371c1e100b20562370c6e30df21b824b9c2f100e91a3e29e868e92e3136427884e518551b7e27586de92df055c67f496d83ca108464f496b89ca3ae24aec5b9048d1cd639a8fac927719fc16b48f78e4e3f32032c01f00c923ce74880971cf912e618a872909712236394859d11ed12e630084b88c43108414b86209117078c860452b9f8a14aa42dc7331f9121660f2893a908b0b7492548338cfe1aba417c7370b7225721e1d0bb105e3b741e18d88887f10fc4198edd07823622417c3bb105d20ce1dc83d11b2520be1e98d92904b15ec1264823813235aa3f9c565227d019678380648aff1c4c38586ae841315fc10444659bde3be46fe84651e4d1fc60d484888f8b0b7c89b47c183c2016442d47a18e5202dc20686010532167c7e9479d83d2433a3ccc169215d1116394859f0889153e30087a4801f153c0074797a0161fcc35847959e463bcc2318f2e8f2703347b9479185de19fc16a81c50e791dee3bd85108f1f07b439e47038c7a115a35bc2d70d671c347e4437b8e5a16741bd468d899e13a42708a64842b13ac0ef82148d0f139c2708ace8b9b172c2e6871e8ceb138c56146739d5604b44c446438e16190a32ac17503ce075c07d80a3029119062a591088c7f0e9418e871e8c3304747c546178e6a404a133c14b04cd174632a865b0ab1162e0e382828a6714cc30c8ea28a673b9c30b8efe8957412479844a78e6e2572223d221132510be8ac90ea87eb163433e836287db090431f434196360a2c4a842fd8252080217cc1ed01f50bde25d848885b304a493542c7804a0cda161c0c5017e0ec2160c5610afa330215cc82f015d0a3e11b8ebc84ef19f4359427381860a12038c02b00e109c601b834084cf19f425342658bd6105427487da849f1a1c16c424d86ee3e5c538424989761902118c355084a23ca102ce991ae6098471541238b3a048a0dcc29f2142435484041b3803621120d7c08707da0eba0c4c141222621d20c1c41f191505b61bb8f1881d712841b140e581ca06cc07541238e5a106c91940bb813e27e44ec840113c5027e8ae80ba812f0eec7b2404593da048c4f589d303e201144618297012e261c04c809f13de1cdc20c8fed0f2e14cc26586b4824701144618097130e048c4e9409f93a6011446189ed012e261c04f89eb024713a47f0409f93da1ca402288c3052e027c04b89870132077405689d3024617ac4cb8c8b193e167c4e489ad0c3e20f43ae80e7016e278421183f51b3e12b46ce4123808a025c05689ed0e5201144618297013e025c4c3809903ba274c2f58c9f135a082c6b885f70de204dc37a830d1ae634ec6b682b309ba358c09189e8813f0fec02288c30a6e027c4f54165882e1c0a04fc41713a5011604f824903da059406182830e1e0c7c0d7816503da027c12480c305061c3c0b6830d13860c7c02289ef13da1ca402a85fb1bfe080c105823b13761d0c87883fb0f7220e40c4862082db07b40b2809f0492030c141870f063e01146ff89ef0cca10bc11a824c82cb027c4d6824b138601144f7830d13e2199432489f113da17a414685f71d31011686d873703da06e402289f1013e0c344d6824b138501164f690db132e027c12481ed0bd20a5435d82db05de26ec0b688610f2a09a40488165135a030c6ff819d008a162a0b2c20502c905b64dd82db132e0a542f48725012e261c0b6809f049207b487786df2156270c37f86b713d2147c0c18309053a1e844d6820505861ed43c88fed13a5059630182950bd2217c42c88610f121e6c3ca8839046209dc134854300a6278404883fb1941027e0f6809f0e7a05944f7866502ca27c4324824f135a07b404b898704ca362c4f589ed23ea17a414683fb1d3238ac2e8902e84cb05944f882fd013d) (ReplayFast.packedGroup 6 0x1cc481444b187d23f02026c04d0092069a257c4af096237d42348ddc8963117422f8de6895f1eec70144918cfe4772243cf151a3111ee1d883af0bae1312003c0070fbd11de003858888a3001c46243ed800e17321eec0070e050f66003863e801f001c0074073800e01ca1e5c0070be10f060038606830f001c0c343b7800e18f21c9c0070c610cae00385908647001c46a42c9800e18ba14ec007131509f6003863a84db001c195423b800e0f6208bc007022d01060038040840f001c13e41d7800e3e9a0eac0070d45074e003869e839f001c7bb41c9800e3dd20d9c0070e3d069e00381d682df19e43574155800e1f7c1af40d9a17205ba069cf61223500b6249854b1d91001e0038f831145001e45186331146034c00387110e36331c3558c77183608d40aa8ecd05e60b2401640d39922036446e82231146069c637801d000e034c290851f1996326c6548567229209b43198cc681b3228c7c18c44805b228c0d38c6f000e034c62083c1189e06cc6444007914600b466286f3039e1a9c6639183000e18dc10381c922f6124422883ed032a19a411d868b08b6074c6218c3f0ac2089406c41d3998e08a414e8c90839f034c64d41c9805a33141b281c908f609c20e4c02d198a1bcc45180d3193632a435383ed198e0ddc62240d9a0f60ce2069c3b703aa074c0e481cf11523e0c069863301b215dc0fe80d30242001c0168cc508a2331c10f820704763244622829d853a1584654429d995209b68c183770ea62e8440d4207805a318c66240d98c66331c159829d1896081c10f823518fa325c1368ec918be036446e8cac81b3036401d856106ee207c78c83bd064509b68c1855b0ae615e41e08cad0c2a0ddc2d38785105609b43eb87f30645081e3198cc723060acc14e8ec71d9a403c6568c5f07820ddc1e98a710fa23d8410340d381a631ba1c3c00921190dfe0048218864b00a48a7423b8476009400f8c3c8477319c00e8c42834f22440d342079902325a0dcc4d1141d04ee2ce85a1142904065128bf881f71804204872d1ffa1d2431040db816e18042f4910481a7413c2b681a680c32b0c2688aba805b040428e8061005a061409d8beb0c02081c1bf80d30242132c38b871101b61ca45f6865d228e1bda06dc51d13b20edc0ed85210a3a2f6c0a1851f17c605ac5f581d5039205747f587670122036c04c88390b26253c0dc83fb01f506e631182630c35018601681850276034c09081010e22072428f838700c2134c5f289d70e5a3fa40da402d805a1474080823b17d6148c5e386010a3e2f8c2908bdb01a6048438881c9062217dc6c38bef18761c940d2830b18ba2dec06d8593064a0c7c16d82ef03722d6a192c51d0a3e2f8c35e852117b6144c5f6866f0c921a4a11dc1010a3e148c192823b178a13441888bca864b040428e851f06223d4211dc72d0812034c38881c9063e0b6c28f810106222f84090839d036b050c445402d81a60484080851d0a3e04ec5298a55070e2614080851d14a61cb40168143076e222a069c10109961c7438b81d50e2207240e7851f01a606b409d8207064a0e1c1c98a550c021cb40da86f70bbe26140f187a5052e0a54146831f11b6281c50f80f7047609ca0dac51f02022944030820706fe144c322865d14ae19bc1db8987068a3c5c25881b522e10ede38881c91fd10e4e28f8101064a134c1c98c6e864b31bc26581cf0392034c0d681010a3a294c09289d8840f040428e851f02de2fbc5f184df14a505be1cd8a5909a22942069cc6f040e132c28e80d322ae0c940b78d8722b20f020b7c4cb040e034c192851d0a3e04047a883b717d2148c5e586010736296439687110a42144c7648ecd0a9a1164463816f09660c2c92e90db17022d843b18bf4878332741598cd2876f17a4664439d93be13444eb439b89a613ac5f443258e2e1c4437b8b330622201a069c0d302df147c29185c481a7081c65f810702021474290851f0a460c942578bd917ca2f8c5e2889f0e5a10241cd8be909d617a45288c3b197a10c421580f3019e0d946248c9513ae31ec00e829500c61d3418580b90e762de40b780d28737147c080831114a20e4e09289d6840f17dc188832d040e132c290851f100e1164243837e870f102452a84d317c90dfe080851f09ee0df61be84e50fc10df652884cd14990cb62aa854d0be9081e37885f68277040428e851f0a462f145e384d314950406080832d19690406196851d0a460edc1e083b9020210ac1e58ca707ba3142080c3b9195204041c28a2682030cb465a83b919520cb465a83b7020232ec28e852308560df46574101865a32d428e85230202289c2158387188904061a38a33065a32d41e083b7198e014c09d800706fe11dc0808c5107260f72080c01d045207cc1b8803d064a14742918431019e018c3a680031eb20d44103839b04d61cec0808107208232341368c7e82770dfc6638371007a28cc1968cb507820edc265801d02420c948c1851d0a4632ec62a8ccb08623f0c2af80cf090e32448ab822d1936018c0fb862b020a1d3409d8783073a1cea519c32d196a0efc664432da28a0cb2513c3b719750f2e51383cb077e32ca513ccb7076e32f2196c51f0a460cb466483d518a913de28e851f09ee299c52984d514ed13de28e851f18b2212c5e8406180c200b2042c60f0a46))))) (q (q (q (ReplayFast.packedGroup 6 0x642199c1fb03fa002431f41f38c1a07ca0ffc0010bee0c347b4800b03fd0cbe403810a84fb02844c64279916a0a5c4ce41d783ae086a107c3130a1a1b3c811827c829707640a5411f88d612ba069c4af08de3bf2063c12b095d029e2aa825a8003087c2c58001018e029c46e8279041622a46c5879d06160c44123820f01a6356435185f102ce439a069c055050607440e688dd0062456476481a51386156c2a682a91ab2047c17e86590e3a0cbc42a81030962097c71b8cf51c6a034c71d42fd9c7e097c76942b984be36da13dc031015509e606380c32006188465541c39316098c40640c7805608dc17e8280814f00042c5820b1152091c10780a7219e070c0e38283025216b44f381f31e420c4a053c27700aa0a0c06380a711a909de8d2900284a73c8480f8f9883e7015430485d10b590006000830b03e600ac11b852083e700043ce830b0fc2082c2c5819d03e62352106c5770c82194c10041f380020c2c3f0819d11ba1e7418881e90416162c11a886b012a1484199800b006a096c0d685510c8207cc1af81030be107ce1b280cb0cb240c41ca40cb8cae032c1318a251e71032e6c78dad0b123382000c20b0b1609ac46e820d04a6091c01584a1040214840e380c30196156c2bb830d05fe433c3258071048e087c1b28d591b061c7400082631c323ac4767857d00460ce43e787d11eb23d8489e85a71d6e0e0c75d40019aa235d46bb8d7f1b0207cc2be862b064218542d3882710563d643c087d70002178c19b4253841a2374105858b043e08dc10782770572192c4c391550aee080400583a504f609e46c585191ab21a2c39b81b3072619e433e8fb104a640047b9831308662e8c379865d097e1c5c4a388248a3322f435187ba89633adc7588d0901a63b3a1d4cd8d19be36ac8ce80d31b210ae613d82b884ef09ec1078237041a362c46e820b0b160ae4325898722aa15dc100800b001a0e9446a90cf0e6e09dc0e181b307260e441ca8fc1096219e412983130de6197408d83a90e2e115446289450b9624a430a8518930f08dc13d82b9041a0424325820d0416162c46acd5912350ae60ce80310571083646e858b1f0608d418e82f110d601541068273050a192c06383a511aa45542bb83931dca199c18686f31f3a046c1a98431072a1a141b6893d13d5235611a8f830b16261c46a480d901a251467585891bc9261e13188dd04d6261a512ce211e06162469b49879a62387477b8faf1e6123561788055046a0a1406383d9074a09cc325820d10d60c747c188dd0416162c4c388d50d0a46044f5c7bb131523562c5820b1f0608d418e82f100aa08341398285018e0f644c383a50c9623741b2898b0e2e12241c883b708ee23524c5c80d1a9233542c48d3e930f015414280c7074a0744325886b1ec6413c08985490a9a1a244c386850949261e46e836512fb354c66e8d890b12368a4abc9570812258a31ec63d1a61259e6ca8cdc928f251c14b809914a9251e4a88557117d20966a48cd51a82209469f46a38d46098c80349459a92098c70248c592960a5c5e945218402152c094852104b51f863f08ec88b9317ac2e488c4901b34e41318db2894300ac11b84a10401119e257880d02ae119a49dc3b7022e1152496c6ef0365236646c8d9519b5246e6be88d984c63b2a46ac49b0d1117262e48de8918b34fc6a583bb1a8522f669e82631bb1195e71082631aad172e6a382631c01162e2b982010016195c2fb86ed1152172c2c5831e915308d417880550501195e32b830d1ed1228e6bb825d1c69227e71d825d1afd222e237846d1de521466de825d1a8920ee71c825d1af9206e69e825d1b6d1a1623b835e8c5b119c31686911df91a0e34286830ab11eee3a68125148e0a5c46c474d917a0a5c4e645f18e9a1eec2f8876116ea0a5c49640d3807a206c88b87d1052e034a3f6c7e30fd91fce46380ab02a6061a2ebc5d703651fb620b87d8880b10148b747e18a9612da3efcc1f14d230645da8c128f772d3414b891a8f0b1c0c7e44783802a054a3b1c1f509191d4e28584308e9b251414b8bbc8e3f180428b427d83660c2413e86888cb31c7432c8967052e307a32cc659052e1d0238ec6510c9a25f414b8c368e370d542184305860a069a38bc55f052e19ce755867300891c4637486ed03651c0e37685f68d9b3b1c08144a182520a12027c04f09411ab682a8d148d4f028404e88d8892f368c24b8d888d4720ec6bf40eb81d60e4234fc24104860e52349d01f040119a667b85891c85173666f8dab1aaa36342c4c5cd051a1622045c08b2265172e30685ca8caf15cc874463f8a92086a31ec1571bf518ee6dc8dbf077236ea318d101072118be0d38149065518860948ec88aaf155c0ab8dea8c37497c1404607a38602b22e5c7190e1e04a402a85cb24d6174435645f1928e0a5c5df45cd8b120a5c40c45c58ac233022c4c03b0afa08b400f85610b1116462a4821c8b131e142d3828b20a1160e01d857d223915e62b491348acf23b42dd4111822200622afc55f025604b4459455f9186049446f41818302131214ec6e90539130636684c08a4724ec16b85830b7505be32b816e8a4300544f5451f84fa0aaa1dac5d707691286250906e8a3b0ee41e284691e1d144e3f68c3889ef497417689490e1a3b2442844d195da2d444298b408967) (q (ReplayFast.packedGroup 6 0x94446e823506ca032c07f842903da03dc05f8d0d041e0c1c1ecc97d04ba098c72443078626023418383d9245215442aa86892046143408d848d1161083e07f842900aa094446e8d0d006a413c099813703e615242a581130586083c2414491963a0a345f84197a09e065c284448b801a3e6223dccf3052e0a3445b438790fe3f021b6d04f070e1642166c2cd06d9119e01a904f229a04cc2a58015021a043c12c830306110db6679812523990d7e1c183070d090cbe14b828d065e192448b434b924e0a2c57a432f852e0a34469891722822442166c297051a4062128c3931dc908f60008a8f11ba07f42a481550205025604a85490aa61a4c18440dd847a03746d5423d84ba098c726420d809600041de81c3024a273414689a681572c441468bbc80970004025820d06360bb4018915911d6084448a8d13015a231c7fc80ab03d20c440d2808314de3b2487b831f030e15343858151098e1164245865905fa392c12f84aa84231cdc248420d809600040f6878f006245645378ecd1d9243dc89382ed24ba13dc109854b1b161c3438587330422124c11e830b014606ac0d281490c5e074442e82c310ce122c12882cd008a27e44ed820d13f90b362458467183e308460c8bd305d21d0484b42518916000414682cd0a6626b44d4851d01a508f689380af0626061c43c830884573f24386873305aa0c4c15089e8809729bc025420789420a344ff89fd138a1d844de407f851a268c4d589a5135e19c438f404f851a26a44db89b1136a26042f590d08097012c8528031009623ac000831b009e02b47fc80ab03d20c2c3ce8ec90be201542a4810302aa23842858434809f00c402580ad1ff202ac0f480110fe60e541c883550ea5012e8ac8031012200040f6804b0e660c447668ec921ee3f2486d854902520b6c03f9127214e201c057832f13d2020c0c380fd027e013c08183f9077a10ac1a98207173627341288ba8840f00041468b11134e4624584404f809e226c11581d71ef501fe0258ecd0e663b24094854b21b60c343f090f7062245640188091000201fc1a68395214e201c197873f085207440a980eb03ae06cc3648391091a12742328207008a1f7c14681cf824a288a025c1ed006200040e791271d9a3b2486d854900960fec0e8823d0616028c2fc834b02060d7c5df8b75169a1d845de435f851a13445898afb0ec22c421a5c00706c108f60189127039e3b340f680011d921524195824700960744077831d0a96124c09490db22b202448538807015e0c4c197851f01060c24367822b02060fe41de826d177e2ef45cd823d139909b6146834b162508ae1af889b084e1224115404b9d92152476690db006217dc0f6915907d6012c0c3836d015e121c0d2842f11823cd2115c46508f50886115822119dd073e0f680310002449c1ca8429084a03bc0e88ecd1d92436c2a4854b0a9a04a4195873f048e0c740e7830b014606ac2fc868903663b0c261826d072112c658d8b35167a2cec4d985ed242912864da89a3136e1d844d241cf9d9a00c489380011d9215241958247063a152c249812907f6456404890a7100e0c4c0e7820f02a640241c8848d093a11943ef828d164e288c59591f5165911ee3ef828d164e288c5958bb51649081e10384af162e0a343ef446f809a085a1edc3db14262b9c5748ae1199e43421edc28d1532280c54a91f515350ef650e828d148d0e964b3815704c634c21c1c00900223e94100432383ce06b2166c5571d7509fe37586c91102046a13cc47b023509be01a826e843718c4123420d89c218b2103c63b04be22ea0f9c035209e152c8b0825883af1bac4964095838e02520e8c0f501de069a0b9c5cd1d3a0ef474f4095a45215441954001812a0004439409583a20254000838302e6075c140827f00aa071c39e821a83af074404a81670002014436641d183ae08340e8805505de07ca0e8c1d7041a0c44399809502ce00048018281050649ec0e681c703a20c7c1668279040e049437386eb0d921b1476381fb197200341ca8431175e1fac22b84ae841b075c25385f703ae0254000805520060a0c480827923e607441748649041a1c3418e82d5032a0bf2106c001012a015480185f70506071c0e681d7050247cc0b3831f059a06cc7668ec703fa07ec01a8395041a0c2c0d68ec309f210c2181c71306060b52024c3230e661ba402441d7812a000410d404985020a0c02481d6843707f40fd85490252002410d82808647444416c88b884f309e41498295119502560008873012907fe4c98125140d025604a81ff0e6e1e44248873d06460bfc0f486e7062507fe1d2819d03fe00048f984bf09620836480927b07b60a4c14a820d11950f6e93d890104f2083665c81fd0c9204942bb83da812b0e940ce81ff0002128410681731d8e040c75e846f10d602540f481fd0a1315240aa446f897e1cdc75e886b06260c1c0fd80090d0908368f981731d8e0bcc3518509041a11ba284c293052a415a250c3a5033a07fc00084a109630c2c25844bf861a12c60fd81fd0016458a250d27b09620a4c14a84a1119512c693d827909433b1c1b283911d7a07ec092803503850836188820c88df09e4179927b1ab207ec09280351179083648091f306163564179820d0c92360a191c7370e7a0bbc2848322874b000476643838002) (ReplayFast.packedGroup 6 0xae46ec4095809601b40b981330002025423d891501561924174818722ea360a0c3c07722b20bf203bc07701020c2c12a4173a0ce012a065c00108f62454166812912d6032a099c04b01a301bc43940ab9f06012a03fc187015d00460088782809f2d1c4e3860b1739012e000804b009e07a418580ab0e7a01fc18d891505da002c23d82e9107501fe02783110bee0c2c0f4804b000210dc68685c7059201cc06e80d1047a07f41b28549043201fc131825f0c2a335c1168cce81a3013c18580ab009607a421b82ed1b1603fc68685c70856237427b8387072102ae027831106160004055831b025202543ce89150ec2032e065893705162c02065c297051a2412055c04f062217dc18581e90096000421b8d0d1956171c164807301ba23740558217047a07f41b2854b00fe0b0c131825f0c2a35746ad83bb02e502ae027804b03d2000421b88dd1a1a171c07f80cb009e0c442fb804b03d20004185843700e6237406e82350156098c12f8cd71ab6353c1bb85888197362c1238631085502ae0278311009607a4000830b086e01cc46e8d0d0592171c07f831d046a01fc1b281030856065c0aa8685035a15442a984f90da101fe02783110bee012c46e80dd0b9a09743348e0a809f012c000807f009e0c6c1768d8b01561ccc186800b059a11ec065834101a20ba448a8791042218dc24590be81a3237440d9147006a413c8aa8133026e35ec2a58015089e0eca065c297051a2424482891111a605a4396829a815701fc000804f06360bb402585f70626025405583410bda032c48a8791059a119c17f8d4b04ba3702065c31b05da0b3423d846705d222f2055c001012a0c6c1768d8b052e0a34484891111a610540d0832f0c8a084448a404f80fe012c00081ed086e34343c780f70b8e0154060804f0e660c3492e88dd047a07ec0fe800d0a920f0410c824f2481013e02581ed1a1a10dc2e380ff07f601fc3c78001009e02ac214823c809f0c4c2fb807f0f1e01540258d0d03da10dc2e380ff07f603dc00082ed048e49746c5822b0606084c38681f905aa0bfc15185590bba0e5c02784b1019606240688c37186209f45424189931227fc4fc851313c9032e5f98beb14aa124429889da809f17dc189804b086e01fc176925d0e1a0b5417f878f01ba03fc6c583fb00020a3402786150196034459f8b3704fa28aa068c2e91235032e58f8b1d1632434450f407f8096000403f831b01960c34166847b02520b7c00580d110360db412340d1800201fc065830d06360b3423d812903120d04178891501a20a2c4728937014205a44cc40d1922628a40688b008017095412b800b0a9608020c4c2df052e0a344698909120a076c0508169053e062c3b987ad056d04a68e5834a8197000403f831b0196091c88088dd020604a448389428253000403f831b0196237410d40cb800201fc04a85f70636012c16d831d05e2015448a82cd08f6237411a82510c92032c15e87af0f5a1eac3b4885f108e057c4dd869906ee098c6c74095982a0a5c146891680ff012c00080ff07f601fc6c586bb1f921ccc189809501570f6c14a828902e62cd459e8a29245e2cea04acfc90e1607b407b8d0d048e0254195407f809607b468684370b8e01fc11e8001009607b407b80c100fe085c21b8129061a01cc1b2900f01ba23741c581fd0a960b0c05583c302e709b455f40ab8096000414682950c2a2a345488a8b053e05ca03fc1ed0002012c21b8129063a03dc0608d0d0b8e436c46e807f03860624248827f0d0a040c0554189809607b4000843702520c34039831d21b6237403f81c301ba08d410f80f7018202cc68685c701fe0fec0f9818904fe1a1408183bd041a07fc8aa844f026d06265be89db16ba29545e4831502d20a7c0ed851b031107ce46e8001051a167430a8b0503e608320e1c04b01fe34340f684370b8e10ac02a8001061a03dc05f80c107f61ba489981b30d0a21dc3368103077a07fc14681c3162107fe5cd8b75174a2c3c48f8bb683870a3457d8b07160a2c2c26e84b880ff012c0f68001086e04a4186807300fe0d9411a88dd07b1031e063828d038626a203fc04b0002237486d805502520c3418e81ed01ee02fc68684370b8e0cb437a86f10dd215cc8a39133098e06cc2fa85510d1201fc21f849080ff012c07f842903da000421b80731a1a171c1fd8391091a126c232804500fe3aac42840c797d6276c3058b5c80ff0a34394807f018e11fc59390cb15e1070e577860b163104a602581ed1a1a10dc2e3820f047a083c763804b01fe10a41b2800103da03dc060820f042e0c4c2fb831d017e34340fd81fd197200342a581290386147c12c82c306121b3c286811b03fe0a54136c2891635083e18985f7063a012c0f680f7017e030468684370b8e000410f90db11ba08d4107826d092224bc0f9820d02061a1436783b5078507ce46e804b1a1a07b421b85c70002413c09b81f30a92156c22d80dd02aa0ea435680a1077909b60258d0d03da10dc2e3820f21b6015418e800104a208d446e83130bee03dc05f80c104da0834081835f0d0a037436783b50b3a05c432483c317e509b610790db00aa0c74000804b04a208d446e83130bee34340f684370b8e03dc827826f03e6152418481550d9e040c1de80cb04da46ba107c5f721b6015418e80010096))) (q (q (ReplayFast.packedGroup 6 0xb9c4e743df9f163af425184a50b1e3de21eec0010bd2187a002c00503f90cc6763833103f50f6e174813287b334cc15a8cb919d10f1e17280010b820b9c4e789fd0b423a2a1cdc39b15650f0612985e9197218f21dec13d0211099e15581d904cd0ede6858cce86ff0b94173837e832f25c42718196876b106420143b39096299a1d4c40117f10e96204854e834704b40958984833f1cb43928c1c8337068c0cd81a68333067c0cc81a6823f3a3473683c71d01034e06984af08da047a1cdc2e913210e4e2b786f122150e2e2b783ed0dca17ca09cc1c902710e1e6e68e970566396a08cc119022a069a16ac2d50ff62afc2ce8ac087071674745437f85ba26fa1bec2e505be2a7a1bdcdc51cce0acc728436d87a6373a1b4c3691ace2864737436986d20f3c1e88d7086d33a441e98d6c841f1ccc10742f785ee12321b3c77907250d062e985d6860f0d04183435f8ae212521acc1251b9d0d2e6b38e7304c238921a0c7e312a2102c5e4432f91f6105c20a88fc864b1974084418f8e6e19fc0c7431b85ca011218ac8bf13b610844ec43099cda35ac1e98e8c860f253c5e3840d17d50c1622e8f2686072f444a5842117a50bf67478e6d08d23a2209dc13b150a168c50942d9957e23c42108abc85ab2aac5ce859f17350b3652a8a4b0812294a15cca550b3e295a15bcbd51572167c5e942a38a9223b214ece8f1cae0acc6e4418f85de063a14dc1a5085d09a60008268852f00043e54295800221b2021c00100850a4e274839a851b136c32a426580020992145c3e106b10a262aa83de850700042a1428183be21c213fc731081d09f62068ffc82fb1b2c0be425b85fe15342a5844d04b509be14b897684db0a5c84542638526255212ec7291fb9095e20d837a84a70b9487d42198426086453342519de63be42368dde849f3a3471382611ad505fe5cf8b9d147a271c0bf8b96847f052416a423d8f9e0ce208fc461023e3bc2115c8b10437392c6998f331df2387c40f8e8e80df01bc4ee421989de13cc60e40d39dfa034c77684ae8427149485a8212842f045c1ee421390fa138c2728a58814b028c0528018841f1b240d9420d9442093a103c4cf09d2283a0e7c4e7039d08163938fba83ff07e45f18bd109b2294a0fcc68d06f902260448a0709c2282a044c4e5011107ce56c84dd1421073e2798a10838b000473041c38a1a1fc428341a186120c4a0cbc4cd14f906262a88362830f08a42c1417b83fa07ec2a4837e82e7176412b41718bb206ca094c1fd0aee1aaa06ec9a105d22baa063c49f091102ae3058a2c80df277c4e08761137101a62b0855d1ce50126000886e808f0814000c00100de031c2b48047063602ac0b8806905de497c024406982e2011c0378001018e02ac18d8737063e071c141871905b21bc4357405583c2238a023c0010c6608e40b880690b7201541408173008e20ea034c171018e000411c85690c3605c40638001047218cc2b4806f08f601a4867879d038a148c09480dd000218cc16f883a82e3031c2bc800082df1a0c16a40c78002031c09e413391fe016c55940c782f60bc40378171000205ec2db8239219e071c14289e70c121c6443585b91b1610cc39b8133209e09142d880c70d5e05bc3a6863504e2110c1b3417b8002090c0b8806f0002091411c820b01e22352099c001048a04ca0b8c001048a05c20b9c06f122a0ba423d41718002090c037847b02e200042b6904f018d05c60008243000204ce11c80f192923b22063c0c711b1037603780ac815716f437680aa80df01bc09e8000815716f414e8e28809f013c5cc406f80de01c4000408d8e521a6a037c06f01e2362a037c0010486000486d8055008e03747e4885b0e1a1c2c099806f204e10dc68683fb070a17dc000823905ae0234055830b040e20ec063c96704c618f2055c31306120764129848901562142046c5f7011a05c445e8ec1051a17240638b1c82e317dc48d83c3074a031c4ee41338002011c12280f383da12d2078c243000103760ce823f04e502ae339828d0156073c02240ab825604b44c0409589121194022407787d601fa038c56d209d01b61c983b7091101a62b4856680970ee47894047800215b476440418e321c3c35740278c323e42007c30500e500060258873000201b4025800f12e601da007d0db00030004020891508f6012c036800f015601c4174804b008e009c00088dd07060252013c06d0002241c01340418156362c055804b001e05cc0008fc90e1a08dc8b9854b0a9a15dc020891b1d820b443099209022a05c4156830b08ce0ad442840419f921c84000828d0a4e0fec02082d12412037430a8da504ba3922020c04b00a600040208b37136a1f1457b40418002246c17482e11345009e03680011285003e013800f0156216a013c04b004e01b44758f930cc21f34020400f8096009c0b9806901e603b4120917301e20c4c00780050a4e3b02078c04b04823f243858d8b026608dc07680f301e201a40b9805500da00040bd8309034e045447489790a4e12c427e825f090e0ff47224133800200b2065c6cf1abd0256451889f06d235e412e8e3680db0004099831b009601b41788077a2e615dc084406d8266000418d8095009601b40b98133000211ec48a8311061a0b3417480cb05da01dc45e8325046e0b4203bcf6b00ee) (ReplayFast.packedGroup 6 0x79c21b85c7107e116c11a821f019e0c2c176831d001611440694049809239b2036c8dd00d9008600d802119c501b604384371a1a08d410f81ed219e0bb418e80f70b8e02fc246806d01e6366c27a83af028e05ce0008892828f0f0c0bf40f3843e07b486784b500db07b407b80c1086e03fc214839101e601b41b0832881e712240ec819d08b6033c186800b0002034e1a5847f00930a540a38048810f3434043832303ea3434043843703ce171c41f830b05da0c74005845100020ff402382b31cad021e86d80d303ea021c3818fee810f034c2b98201001a343421b81ed0b8e03dc0fa85f7065a021c85f8ff303f200041de40d381fe452c11a80d303de10a421380f7107e0304285831d01e60c4c28786cf0d0a040c46084871e6903ce28581ef01ee030405f80ff084e10a406784b3061a1bac0d782550d0a086a069c0f301fe452c1fd8d0d084a0e440f682ed033a0c7407b80bf06da05cc18980d304be046c80488b103f23cba12fc341058508ae067822a81a71c4c24d80d3098a09e422e4173833a0c347d984810dee05cc10781f91e5a3a2412f8e4686db144418684510002202c1b680448937126c2c686390d110db61b68bd516aa182c5e8436d892a117c1b68dc689a341442d444cd846a3b32261c6ff0d2912f65fd83ff183107562d785d503a9086e081821b07862e743268b92897304ec5028a490b3e291a25bc59d0d310f364448829079912c65c985eb17511176458845c895f151c53f44ab9b9a0ddc671404b879e012a252caaf094a2eea1c5c7130e160e2a237cd0d033a11ba252c5a30b3e2ee21e4c52507920c3a251ce991cba0acc6e744a189be13ac56c43c183b60f02149c7270a5d03860de80e080db01b4149414b94d6052a198c3310482403a198d00f05e2471c2fb900f05da1ba437682430661127e3319116893b451c24644959a7635cc1598d6288ff38546d882b31c190ef623f8e92872b10e456e42058d7e0812198c32d07290a4e1de848d0662122206cc0d91d11073e0e78495142d036614980d914a62a0c26d8a768663143425e8330892b13a457244438b7204220a7c001029d036e39280da867f0004221429385260cfa248c1dd1f9d053e0f187ca81d7053c07540db881a036a233c41f0b5506fe00081be832f31340cb8466891717f42ff878082032ec4080895688ff372c1598e5887df0dfc297410188420402097c131025e00621cac395072210c41f7835506610dfe0f1837e88f7133c4fb44779502137461443b3876608621e4c4e9099e29ea08cc119054d0cfe19f83c882ef077420c809b1add023e0bb808e88e710d41d18e8088db2ecc0d643a38e8a0e8a22fc12508fe15d21e6cba90b3e2eaa1e4cbef09ba30aa055c0ab14910e8e22f8f43083210544a042cb88be013a087c3a30721043631282ca8217042c239810d021e07420ffc3670ccd07e60fc846d03fd0ed601a906c860f0c1c3f683b4878b0f141e48e82878b0f346b383c51ad1100610c8e88810f021c89943b5876a256c20087d888bf1d147a38b9a83e7081c0f943b3876613c42778ac28767285c2768a06860b1e54182846908bd0c161828ef883ff07e41d981fe88e327245568059127d11b60ff84d509de29da233ca8309ae29da10cc21910f9118604d80e488a30aa43bc845088bf117c775419b8336144222eca4d17ae2f3c36e8bd088b32af433a8ab8889b253c04c8a528887079450d443f802643ca007d229001d10be353893c881f397c6b283d11cc50de61bc8a07013223c2205c3410d490ff600083fc88073a3c1588e5687fb373c1f6cdb504c234ea0b8c171096d0f86123800487b7071c45581ac866f0cdc34785c487830774464437f83ca077c45942e186fe0b820dcc4eb03710ef6244849d06c10ee61dc80a1013a237a1dcca4d0132252a1cdc3b91cfd00166c5800485af2ac42f48ab480a3014416b437d82320aaa197c32906620e4216cc32f05b10d763078793019a223a113ccff044e38421adce6112de372216bc7f706b60d742c682d686f3028404e88d086eb32c440c8787013a346a143c60f050d0dce23883751a5e0dcc688437586f20dd477a436387763c42143c0cd050d0d86244848d09361dea198c1b308ee1a22173c39b13b50b7602c81e10f41037645387490a7500260008e80800b03741de8009000a0b9417389fc801303741de8361000a0b9417382dd13f626fc76381fb20d207f409e8cb9001200342a4854d07220e5404a8363119a0cc4500873307b60df422a4363832210944958362866341a470b909909960cc418d437d83fa15cc2a681fb001a41a47638489089e1c6c22c40dd877a071488383bd038a0df44cf80dd20d20c444bf899f0782048415a82af025a3b1c0fd8ea5132e0a2400690be87830f0465c8dfc87831a440fd813d006a37e206ec0dd0bd21924834900f1e690df61de81c506fa0ba41e08733062228547e488ff1fc213a449c43c181ba17dc1e0437d95c60ba44cd42e186fa267c170898e86fb0ba41be43db9f22009c85f43d9868e235a1e3c04d0b0d0e6e2f489de86c30ef40e2839b078e41a42e08361133e26742ce8f33056a32e46fc4361877a170483483c7038a0f641cd82e907b60df476381fb03fa064408180090a9224ac1b043c7877a0f1c00243bda0d20ef21cdc39b05ca)) (q (ReplayFast.packedGroup 6 0x1f7217aca53059a182a0eac729024a1f720e5c31105e20bb416d800116be2d74517872903b604940e58b5b05ea45fc5aa84d316b2021c5a380d1069a003c5a986450646443c40a8b57109222143368f5a810f1f242ce841b010d072e1888a2f024a00041a981d4809f0bc417682db009e24745af8b5d13720e7c5ad81f10a0602b45178099175e072a1cfc42122f2205440987650e960c4451780990c4d013e188804f117e00044c282cb815a208a0e5c001026e068c69d404f85da0bc416d8001073e254c1888a57015a02640928d3b026e0d4c52b812512a602645f8800117da3d7c3968fe121c635a40da84cb009e0b2c2188bdf06aa11040e589f0873f0e7c4a883a7062229521d3c099133205a41868b7c873f0e7c1d0c1e303c2076c4a7850311b50e7e3948671028201ec1cf81f10a0602b45d78001149a0ee409b89f2873f0e841d183a10e5219c40a082ed05b61ccc188839f0842236c06f81250ee60e9c0c6920f129a132c32286c90dee237419843a185da182c1cfc001062202b4529844d024a34ec1868b7b213a0a7c6b141b7853e06da1bec8db088a2612195c60b145d0c7e0c28137034622c435441a3830a04940d189d285430034150823e85a73e7c36d416d80d205b2116c21f10e608964028225045a088c70d42259a5e20141128cee855b44047c58fc0838f11a46fe411d84723ca2070c1dd03261dcc3ba87650eb603840ad40ed8132284a071c37d0db5009e26e82d2802f030c05f8001006227a41cf84cd074245641958ecd14de009c00b86b3047d009e01380bf038e038c11f870d063d038e07680ef071e038c08e90db0f620ab2013c0c5004d0d061a08820804f009c7e0432b838e073488a832a874308e4416439f80623e640768ecd1d9215b4120824686ef00ec00f85610afa0ddc268439d8a7a1692160c37704520b021b8c251111611ac797404986e200f40244187807608a400f8377030e17ac78c4323881245e20a2cb7717ae0c8c5e94129827a04a208ac2a7028a114408a85c687371ca43cb437d8df2130a064c87319c5020604080c886bf138c1af437383be0f021b6c12b08bd0cde2ae833686c7077c27480a11ff614b21b0c65d0e5d0d7e0f188f686b30c5c39186710e110d2e05b816b0732034c3b787e910120f9438086b0868312f420a83a8867712bc20a83ff14bd024e049873a86530cb425687fd12f106be2b8835f0a8a25e2074c0e919e227d2054d0ff097615540d784570152045a193c3cf07350c8e4298b1686270e74273847a861f1b5460c40658aca0192180c0c303710b9e6e4846b1d1101860308ae509b62af2030c4cf00c10b268678ac88587078c1d242ad88ca12245d542a98e6e0bbc41942418482031a13ec3631e5909e623688c70559041e0228bd317862f544a582dd157102e6083801d0af6000c3fa848b0f020d44193839f01720f920ebc1dd01321ae2027c04f061d043608681d684cb22841cc87550fd209f212cc1bd110d095602c811a845710d4740421b902a1d940a082df0cbd08660a185b4842f110c079420f816a180c148846683f301d467f41d788460d54363905d07ed075609b8dc8821b108c1aa870f0219074622180048313409c0c441b990e603f20d2c1a50e5a47520d2cae10e522b8a0c6c1e30a5605720c4c87301fd05fe12c85d903a9051e86d8393001d047e86d8665001d029e15382a9002a029a08dc2e5217903ae0758f3a821707b4081c0d1203903ae075922b1ded03d607a8a1115ca2b4422084a081eb03d427584d315ae110456f40f5941a285c22081b881e721cc00240eb87a20f3c6d240d383ba026c0c64073886e03dc0618072819703044f740c7a1b6003a031c1a5021501260318fa1225d011e3868642801f003c448800f228e031c0078049026e079c41f80350d020804655854b24520b0c09b910302360c4445880468093031c0078d0d086e032c00780350402152c06389030092067412c4049801e1a0411a80c708b6087c067800100923842065c2c9195602fc09740c78676003e121800e815f07bc062842701f9021e382911e80ff0efc76e407d92623d5a03bc92f17ea17a45f8406da16e0b9a027c3c908ed003e03690f7001d004606080c503120b0a007c06d14de013c246807707d600440368ec90a9629bc11a81ed219e1d0c007822b0002047a03bc04f00da29bc246806d01ea03bc02780111d9215342a58a6f046a433c176837d0a1600044058e6d1d12086405190d90946124c1e7822a809f00440368ec90a9a29bc01881ab062607b4176807701de0df405780810196143421480011126121c251401180da29bc008848d00da29bc11a821f019e013c1b980011cda3a3467f8e11023e0c02027c06d002212047d98a6f01de03d418e820f0816085c000847c802301b401884cb03561bbc375807f09fe02bc03e843b00da00c4057823511f2449c764854b14de024416d83fb01ea074409f90cf05da004406381b30bf618441d08103084a013c0438fff139a09944e5407f80da06ac537807f0d3e0dcc000880b1482220c4e4407f80da00c40d58ec90a9629bc11a80f500fe02bc47c82ed0022034c000880b1126011452084b106b1034e21283910ee203ac0eb40ab8956371a043c98301562912036c08700da23743b1406d91ba00040438d0d00da) (ReplayFast.packedGroup 6 0x28f416d8d8b0002294c4c2839f05d60b8c3e48a07145e180c1058a1e8447082c51742198c922962102c0cf083e10840c08a3d2346294a04bce73012e39a20ffcce91f4634a20ebc8731a0507562738ad883a70b9c73641cb85321084395805905d6096485841c786760b320e0c001049d001e00383f480ff01fc1ac41b180fe41fa091c07f03810446088823e823309441b881231bed012e0258118832f3444696846b19d1062e2b5925f05460e2c0e9912082c30a7c0cb4135822604d208fc10d179901fe0008c8e8047008c2b2912c8097012c03f8ef6823309f47794115843e21cc16d800481a721cc0f380fc813700045948115135a026c16f8af10cfe0b9454982db02320c44511812501a600a448681e101320c3457e816903ae062c02d874b1612204c39a889d164d046608a873701360b6c7a2811906362a4a08cca23165a2ca408a8119249a2c9a08cc029204a2432069c3fb0052243429b81b0813700a448680d3164e047c04d40e780b6078440a88170eca1d6c0b081bd0231026e58b809b1446039c1888b2c81cf034c5938029121a26b439384e701ce2a4c02c804281cf1e7408a409b8052243404d80d3164e13a44d681e1024a071c07381bb07e21cb459441c7935a13a43ab874b2365034e4d68029121a07c40699011038e2cb42818a23162e049428584b309960d2c59241c7838e034a09fc347027e22620e3d0110052243405b81f1135a045458b8b290e4a179c453883d219e1d743e08a9281a72c8458b8029121a04548d18b09082626b402d81f11652034c59685e7038e2c8c10c8767107221ec8678a9281a7142c26581f1135a00a448685030966288c592812508c205ac3ab874b01a5071e28584cb0052243420989ad00b6045439285e7038e288c230875d107a40140e541c78bce142c2658029121a104c08a89e3164a1af40e381cb8e4a20f4431861f0db2164c32287ee838f00a44868413135a016c3ae809d01c906c6593811f882e2c5a08acb29165626b417489ad022a2c9c014890d113a205c41c8815109210840008b2b023e2a4c2cf839b02731c14046411f964e26b4595811f1cc10456014890d03c22cac3948115164202dc300826f162d04568d18114823f0bb43058af0822b04545948b2b16122c9c014890d03ca26b402d8257068e047c4468b2314d62bc208fc029121a16740f2841d05d21a5a08acb29161200a4486811515260a642e08383165504565958d8b005224341768af1111a26b207ec0ff002e03f2058c5fb04e501ae2148300805f068c5264029816201ac09e802f016201ac2b6811d048a00a45958045048613dc6c580f115e22c9c07f83fb0c1502c60148045005e2cac594859f0b3a2a4c58480d1069a02c46c5885b164e2cb421683488163047c12087330aee07fa035c029005e2cac03580b110b60904176830d0c8a2bc44ca8afc816301ac0148045005e2cac1748665165a09040d8406b80522a4c0bd822c805f436c439802921b61cdc59481ed005e000439e831106162bc408a8b2d15fa0a7c2f49092805f00a486d8a9303da00bc048873d08de08b431986ba805f00a40228a23024a04dc86d8a9303da1cf4766846f1a7633541118d38805307b4061802900d607b406190db10e63b3407b4029827200a401780f680d701140dc81c7018607b403580f70162047c76640b183da02c41fd80c301ee09dc0e5820b0009072e6c5836d06161f82035c0c310e601ac0e582372359072e0e5830b00023e0c6c585110801072e06182f910e6082c0688f8304ee362c7e48f9d08561c3c1fc828f10d5071e42d8f83061a216c06181ed01ee13348fc41b9800237220dbc741183d06c63248ed0817317dc7464079800217a43ed401d83c6050c3378729236a235c81d8815102200f442487e9028619bc0f188d700f21ca478b8697036a40ec3148599003a02e476c419782d20bea0c0c8db1496103452a4159832e31944b88c1709d630420abcab3156a12944c881570a6212e20abc4a506162a8455a899103c60b5c10284e71555048e23581c68233078481f40cb9a0a055c6e740bb801e3b32033c0c50371013e25f8294801f0b6c000821f05da0bc402780cf03da0c44186811913b626e44ee898513821ca4338829f02b206c41a989d90246271c068834d0196003c05d89d10c8a0e4c37386f321f20d143008e5d19f2275428b85e500ce275c7298441067a06020d8c9b913820a7c4c28001008a04dc0d1864d1b8643e46e84159853e06c40ef895913b21ed41a987ab008a068c32682ba8233013c0f6830d06220bc417682db0002072c0ac811905ea06dc0ed8a37053e1b5c43a87010d821ee4528883904fe0fec21487bd147906de16d82ed05e207b408c87290ce2050418881b700f701ec5d78a4c836f0b6c17682f103da0464394867102820c3403d89e1175e2dda08cc141062e0c34188800114ae2dfc0ed812502d20a7c0db82c50e0e1bfc1a982fb026e1f1c6e181c1016604620acc141062e07b417882db073e075452b8b7f17da04940b4829f0a2a06dc16286ff05f61f0c3e387650eee07040ac818b0166014c7e541d5873e0b6c0ea832305e90e7e0f181db14a50c8e1918a3714a6048c51e43238e5204943ee864504810bd652a89e116f9075617880d1069a003c32282f503b607545f581250e56)))) (q (q (q (ReplayFast.packedGroup 6 0xc044d441d793b6038c4c985a1009e277c2f4808d13a61c94000865103ae20d41ee861d07f6107c30188bf208a26a20ebc04f13be276c42089750d7e075618589c081c707c486789db13ba167402789df011a274c32385e90002494c071408d8e72023419a801c811b023445f89db009e277c00081c9830a17a404c90a8838f02b46b8408d86ca071c213873900d202320e3c00906ca276c20f88bf03331ce40348fc8827b007409b8198809f013c4c980b9117e000418882cb003902e6007885a809f02e402780bb85de035a027c0b9043e02ec4ed89dd0b3e403c09e804e834745dc13c41998346375a03fc79b0f7e01fa0cac0690389039e20e80e721bd05ce0e4823b0cd603da0aac0c7038901a67c180ff00d2051e0a3900e81ff3b348ac824080d318cc7c1834303da033c07f8d0d033a12d4213873902e6065400084871dee3a54682806902aa0bc4120817b86ce3b920aac633197241a40fe817b101615241168155093d06560b98f8303da12d40ce8633068600040ca8cb920d205ec405822d175e2ab20cac241001e1bcc1b441739f0618cc1a18172830315b42c285ba82eb1cb47e68fd90c3905be7c1885b0d7605bc036807780ee0ba40e2416f8002419c746415f80020d6a051c0a302920662030c0611576075456f413988b204a63438ae509da2b2208dc1e702e904662fa84310b9e1e4a085c1cd07b503a60f280e881e741f40b740dfa49237f2039d0f500e5037620d91b481af035c10f8873027a089206bc21f066502e610f80f281630464014408d9f92362c219408785261c9c169407f82d2092c13a407b80b207e200ec0b1003a281c52a807f149e0df452a80dd016201fc527866f0d16007450382b9011a213c21e898500f6034401c8a5322f20fec71681c680f702c4345801d140e0ae44c28001023628f200ec0dd016201fc527866f130a050c00e88db03c2021c52a80b9145e0bb403d8a590bee17a476540b98162261400e88db03c201fc5278a550e52021c0a1866f01be01ec285885f14b2132c3248c70810f294c52a801d11b602c44c288590842287c3058222803b01fc52780b1130a087c06e8895112e033c52a87290172294c1cf808701ae28f4085801c8173261439c925d145e3f9c05c410b869a071a06ec0b105d2261203fc0dd145e01fc51e80b10d16000408588db14aa08dc4c2859d010e1ce492e8a070237170402f81d6821701fc058823701ba28bc03f8a3d0162261452a841f041e086450f884f04161da43ae8a070b6a06f43e040dd80fe261405cc0b10ce228f400082e314aa16742a0888d011a080c46d884d107202e450f80c3050a21ac2fd84070f7902e651e80b105c602e45298a55000219c42ce808d0e72213441c888d11b607bc30191930f7902e60588525010e295203fc98514aa01fc52980b911b602c406e81cb140d0376058807f14a602e446d842122f220443cd832b00020bb410587f7210e287a03fc0b911b602c40868a4b14aa0604394807f145e29ac1a3853b130a078416e8a0704161d7c50f407f930a02c4338810d1496295430080b90302236c0f082e3028201ec52c828300fe042c41b407b8162295439481f100f502e605c83fb01ba1c3c1188537038d042e42492571499037605c8fe7038e0fec08540b9816229544c2868b000202e401c8a5322f2205442480dd0236281c09c839a82372614058925d065503764c280b1000200e452980b914aa1a2c387873304622964525825d140e182c1748649145e0bb47c881951ccd02e64c280b1107a10f48bc803914a502c64c2811b11b602e406e852514ae0bc40f680b107f6019c0e340b194aa037405c8a5705de28bc16d82f1140e14941cf811b11b61cb400091b5226e20543db8129149e437442282030452287c0588534825302e452b867d05e21cdc094411b8172037452a872d14ae108411f40b994ae1aec46d8a5702be293408d8a3d0172197410b411b823628bc4c280dd14aa1cb481e415f81ba2954210811b145e2614396821b22dd02e605c8a588237295c52a825714ae094406e8a550a4a26141cf91b5102e1d6c40a876502be281c02c87c1037a046a0afc0dd14aa295c00090db0416236c50f889d0c0620443cd813f901e080c0c740dd94ae294c52a81f101ba433c50340dd930a07c41278a59175e293409581370002087c17280dd149e14dc1fd815f11b60e8402c82052346292c45087590eaa1d943f486e3027e14ea102c07519d1057e10f8985000221a44398a3d00be338a06ec98503e2093c52c82e5175e2934095800101ba21a451e85a100be08cc3c5815e81bb07c41278a59175e29344c2814305ca087c09581370002236c1d0820500b21b8c3b3875b1142292c8d1807519c501fe52a85e9021a292c30087250002093c01c8df314ae236c52888a701ba1af441c834700fe29ac517413994ae0bac15c813881c71c9412c884901c61a5443087050ef90966392883710be2492127d24d140e1c9400085e904b2218441c853707f6093c43d88db10d228f212cc5e90e4a096428584cb2156294427a8651149909660b18c7084af0814128c6bb11b5093e00088a710f6292c8d18a3c847f0b6c17782f1130a28bc5038059226d02e652a80010bd21b4c05c4219810e12dc10c83530c9a2932043c00114a60e7c043423794aa) (ReplayFast.packedGroup 6 0x394558807500de10d437d8d230a0a1eca072c0d300e60b640138ae10c162a7447e869d10221fa455f80e515a63f54535867715b60d1c562839907c50396129807301a62b8416c81a5036a0c443d940d38a1614045098057830a01cc47e80ed00ae009c069835315d21c8c55f80ad0bee0edc00186b51b5213d456d40d39596015c01380d315d204b42258abe81a72afc0018073030a02b402b88fd01da00040f884b30a6e2b6c1fd816b092243b405b8775158a1d6c21180e5156217040298271092d015e0c2807311fa03b400081f103ba034c5d78abf1596000c09681930eea1d6c0858ab100ae2672085c07311fa14dc8d183fb20c22b1202bc12700ad034e0c2807311fa03b400081f110ca3fe40fa83b71ae101ce08680d3142601cc574899d07f6024457084eb1872204c3a591b3157d034e0398ae9133a0c2c55386bf01a60fec0488ae103c6405c55f407380e60c445094073933a04941868aa702162a5c1258072821b07b443980fc80e700040f6887300e632e46da410b90e60642084c1e7039a02fc060812f035903762c2836a819b0cc43c280d1028d022e301802880cf07b4033408983c63f343a7879880c306f47c640578132016c070400380060c4402b81630251015e265850b0006132c030817903d2015c09881fa80af3b340d640038006058c0e7400380ae000c0b181f309de2b248348733201e113a02bc00302c62842001c4cb09d2081c27080890d9225fc00181e3142610548da881510920d84013810b0c8a0ba47ad8705052d000e2ef897f03c6284c20a800300ae0d9406e808b0cba033433d880300d20422066c7110b022292045c8171072284c09d80010c3d015e3648a0500ae28342208885098a44e438c82310115015e5028a130bbe078c0a18057141200041d24057884a03442ef8001065a06bc19487a5071e1c141ec40039426105439685df12fe078c29288d1021a2814000837918da25b45048a030c1e033408a8a0d0286053c1f787051026205c46b87e70eb620e41a380e50c3e420c1fc805706a204641cb80030ab608f41eb411588820f7c1aa90e506b90436468897f0a4a0d9402d843500ea3482085c7330ded040e0638cb881f710c433b843481f308a41bb401f803e0b0207ac4750269038e00a82a0814315b408e409188520662046c2df009d021607a83b280d7027405088e6804f009c048808d15c5009e560809115c603e454c8ae7004e2bac2f4806b11fe07c439c809d083217dc0428a15066a267c56681e101b62b1c066860f0846043449d8c4715aa0e5478d4085804e024457180f9153217dc03588ff15ce106404e8aeb0bd206140ee80ad01b6367c2118ac6804f024457181f1096602445718ac101f22a64573806b11fe106428180ad0bd628540508353159a00040f8873915ba009c5638085084604340718d98804f106430080b7004e1be40bb406b83e201aa07cc09115c61ce407c8fe711fd03e6573809115c603e45758503061a28545608aa90832207207cc0cf00021b4c56081c908322854429830b1551038e21c8ad48123024457340c5867e30e40dd88af102502460628aeb0122285400085c3158103161868aa915ce024450a836315810246560830b06222aa457587270bda139c8778863087a02444cf81e3011d027e273859a81232b9c20a8ac0811f1c9c3b5408d9b160234000809e811b01a4046809100de023c099859d11de031404e82d4818b00046e48f6b1ad5027e18e80690b8201d467f8e8b00de023c0958133024a0f342ce84b9066a0c440ab40918b820004745408f933e16744c8408d80d201d40008cfe80df267447e805b156100ce06280d106aa0fcc37e838d006603e2027c08d13b2013c4ef89db000217a403788bf013e26a4081808f012231b40b389d0811f040c04689d9009e277c4ed806f117e409400e81e90bd2038c4e086bf1f520c4c84c89d306de132c0bc81a3013e26a418a85f7035a042c09881a7011e04bc0a4804d13720a1c361408f811a276403788bf13b6013c4ef80e3138242644e985e90d7e3ea42659025003a027c4d4810b02060c4c0478397075603ec4e84103811a276402789df13b601bc45f9025003a17a407189c10d7e3ea4265831302f2027c4d481e91f3a4034389870b0e2a075c0b88cb90359038e04689d9009e277c4ed806f117e4094185801c813f02344ec804f13be276c03788bf204a007418a80e280df013c4ef89db011a27640f6810321b6027c03c801d061627040378853041626a2081c04f13be276c2f485f70002264c081801d022a075406188731cca03fc65541d583aa040c00e804f13be276c07189a883ab07b404f410383da013c4ef89db011a276404f807983be13ac2f480790e02085204fc08d13b2276c1fd841b013e040c4e3408d8a6e075400e808d138e013c4ef89db07f610a421188bf13a2180405b826c83ab013c4ef8739066a274c328808d138e14dc21189d1009e07540f588bf13b6277c39285e90002229c41a88410e720cd44e988ad13c6275a0f5c42901a507560f581d703aa26a20ebc04f0416433c185806e83ab013c4ef89db0a6e0fec071c85303a9023602789df011a274c0eb801d09e2038c4ed85e903e207bc41a88410ca21b820f7c9db1326168402789df0bd21c9400083dd0c3a0fec20f8603117e)) (q (ReplayFast.packedGroup 6 0x2b245b280670fee082c5d3820301360c3c02d841f12bd00e609282f100722b22024c03300ea010c017804500aa012418680590e5a123c000902501323f844bd84cb02b22eb4872806700de021202cca6d0426385a024c033084204dc0248a3900b229b435f809f002d0166210872d0cfa011439b800100ba2904033828b141606cc02c831b010e17ec2c9878d0c45017600084210e5a011486f903d01ce3264518831b0136082c5054049809200cc022842100c22d0c09282df0282375c131805c80c300cc3968169011901761788aa480930bbc43f402f80661a2c03a8045008601544b188df005e25a42af804912c2017403c81510202106c487893e809313ac022814322ce0a0418d881510261d94400874b1082056c0c986df18e200042f4801b0dfe1c04327817500921262017c30d0086018404d805d04160bbc47a831b005d0186021826b126604dc2af80010496002c6da405d808a248416f802f05e2025a021c1e9015e011403a805d00c200cc03d8311008601bc273801680df011402c800100661084396831b199a303c043859300de2ff433b80d6810f129c06b404380b21cb4021801680f707a418890cf00662b3c09c8e1680c301d43ce8ac90e6e02ec7a2405d83d201d403d82c900f600cc03a8311033e01140f490cf08420784567800100ba2ab42f480e700c20ad43d28701010d01ee022821f000201ea03ac045006607c4044808f00ea25a40f080b1219e2b3c000831b00b202dc5d685a104661e2441b807d10f502de05891a3002e278c5fe8265182d02c61fd861680eb02c4019808f011217dc03e8017008a07840f88001013a036c86780b700ea017468240b7a346278c5fb82691d360a32058c08f03e202be3ce873d012f035c47a408f81120114019808f0abe078404b8725015e02c452091a314b6005c30080b704dd02c60f890cf008a023c2af80af0066022404b81e11416005c2f3809d030502be0228125011d025e0928a6c811f362c09b80890066025c0478968812f0bc409b8089008a00cc01c8acf011f00040048dcf0bce005a01cc001007102266c58009002e140c0198001077217ac0e3403980b20322019c03914d200cc4b28099000204dc339808880c3079420e916f00c2101201cc03312ca005c04e8001062201f42fb8d711d9a0c440f490cf036e199474c40338066079c04b80d10072024407e40398066079c04b80d1002e00a460c831101fa308403e84250e4e139c5fd8605037e0c2c5c34033811e025c01c8a69002e306427489ed03b6025c01481c5015e302c0198bfb0682181405e852910221fa41f3834714d62d9c339921c815f27b453481db0052050c0578c1f21b60bbc001867316ce057462d8844815f27b40a18a69002e30642748673031900ce2128032812f0654047c9ed06360ba400190db183d02360b2801680cf16e417889188013019c2fb903700d20e8c21a800880cf2374066405f891a02c202ac37306fe0152017c1370abe375a00bc01700be0fec29b8302802f017c1fd8067172600bc04680171215023602f83fb00ce06245c9405f805e2f4c02f801d011e2f4403c8bd701722f4c02f801d011e2f4403c8bd7011a00bc00080ad0772003c6b2408f805e493402f802f011a023c007813c811f022c02fc097011e025c5ea802f0a062f5c1858b77028a082c02f409783d2433c017408f97a2013c5ea9179102a204c4248841011a0c445eb807d137502360478bd5012e02345aa409780ce2e4c417802e811f0ba4027406780ce0d9404781991295023e027808f01362f4c03381f1005e083c8678bd4811f019c0f88bd3005e082c8678b5517aa2234027406797a60d940008bd1083608ac5e8804f03c62f4c01780010052436c30187c917a9017e3b08b54805f21cc04b805f17ae0c44000802e80bf2ae4033808f00bd025e0338ab9009e01644a5808f8f1e035a045c31f0039019e04583fb011e0c0c0338340811f022c1fd8bd317aa2ae4439804f011e0434083408f815e252c20f8445023e2e4a045c04f10e6022c0008e81056e2ae4048894b020e016421185c11a05022e5e982b715722f445ea8001009e072c0f185350116252a02fc6d312962ae40008873009e01642fb807d1a0900be017813719c50176238808f00be0174461408f91ea016c4cb4073831616e41c9405780ae23ca037c0b70c0203a202bc327012d000e037899d00062b2c0398a9d02820b7c8b28ae10256194402b8a13011e13e456d876d01c9023e037899d00062b2c0398a9d02820b7c8b2850b15c101ce03981f10e7a01cc0378003159619444ce812b0da6199406f407395c22674037800315960d7c409874b00e623f4635808f154e0c2c509408f89e202649094089815a34ea037cae90622284c0018acb00ae2b84272899d024e01cc47e81e1061a2a9c00080ed02d202243a3841101c2266437c81a50ede035454e82ef0cfe06c2001c0d315c201bc574872700e623f40f28abf05b20edc001808f018a204c509884121de03961858aa6818b13ac062406f80de01cc47e8abf013a00040018311015a35b2037c06f0cba034c570807311fa132c28284fb157e0b645098adb02d6000418681650bb62a9c37c87c705520392037c06f133903960b08a9c80df009c0698ae100e623f455f82d900061a7440a876504a6) (ReplayFast.packedGroup 6 0x3a0200fce8b1cda33fc00f8e1080170bfc053800b04b60d3a017c65b040200d401b86f3005e00040e9402f8cba00ba016c565030d00a68e3800c802f013400e80990059003646e85f70de217dc37a849d000207d446e800d05fa45540e9400da386005c006804b1ad5005e46e85f70622004400b81f50789005e74080170bee0c44008801d1ad600fc27286f51d11005e0198017082a1064014405787220004001405586220042001c00308e500be001802e80a7000c07d404d800601aa025c0030771011e001842e807f000c226403d80060c1a01cc003119500c600188ce805b000c4a940298006258a013c00308610096001894c803305bc000847302de1f946c54015838a372415a8e8e80270c847be80228023000c056400f800602b400191591ed643dc46e80010356215c007808300ae0a6c00b400f84f6000e0b7800303da03f2006c0030c0d001e12d8200800b0aac133843e800707b4001806301de001446e816f000e3f2442d83e10e1645640189127034e0134006826b04ee020402f400d9d921524018821d005a028c16781a0800f03fc001c00503da2374048816f01ee067425a80bf0182000c1c8800722aa040a003cfc907c21c3488080350221000e0f6816f01ee02fc21b8d0d0b8e000c0ce8007000a016c46e800d07860ec41d780110026003c1f080eb09760ab2009c64120d61bcc826400f83da05bc07b80bf000610dc68685c7075e0674003805b11ba031c17b82f3041a00fc7c5400d83da02440b784b5000a23741c84003801e3f2438681ed02de004c21b8d0d0b8e0034002805b11ba033c00182470002013c00c8e65002a032c7e0803507950066003885b00ee013a00ace731a0a3a5473c803d02d9000e42d81ed02de004c21b8d0d0b8e00340488002801f07b40b7801301ee02cc21b8d0d0b8e0674006800701220fec18e8001009e003c0138abd00062a448bc830d06222044551807f0039003e0f6816f002610dc68685c7033a001c007817b018d004e07f80128007013c0008003157a0edc1618ab68027013c000806302de0d6a006c005045a087c0f688dd012205bc76684b5033a043a003c6bb00d207b486d873d000a23740b783911d7a001c006865d002500360b788dd00b6436c35d8069000a07b439e83911d7a08b465c8003001a111c029400d8d761cdc00386a103da05bc00680f704be237402d83c28027001411690db0d16016c46e816f019e00041db8054801b4564003c6bb21b600140f6816f11ba01a41c884250e6e1aac0038ecd1a190016002800d21b620b2006c0050d7601a421281ed00b605bc07b819d017e05fc0e04005800a00340f6816f00263434002819d078e10dc31986b680270014416400d85e60b840e240058c6615b402e88dd0122216c0068013002a006400281c280330014241401580ba3f24009800d0e16216c21281ed11ba05bc00a84371a1a210c26483b10c8201c4244401591ba018c0e280250911004e006885b002a004c0f688dd02de121403180f7006a112200ac16f10b607b446e80910026121403180f70212000401c401390b6016c0b78475000200a2006c0590aaa216c332816f00ba16cc212805b11ba0244023800d002a004c1d882a502fa0064283806701e2012c089811b0115011e02c855510b619947e4870b0e1a05bc02e83810b6610940f6809100c2019427b814d008e114c0798437014a1cfc2888e30808f1554385805b11ba024402382cf00ce210c1d891310981019e0e183ad060a012c00b40658aaa216c3328fc911ba05bc0328047054e0c2c09b815f012901960b781ed08a601940608ec901ed01967e4870b02de216c0f6805b0122054c42183b100ca343426380010a2206a40144065812203bc0cd8e3080c305bc2548ec9086d016602e805900ba0e0411c8060803307b400680150026087413580c3003209da030c85b0cca3f2438681ed02de03c421b80f709520184006820080c305bc42d805b11ba27a422a8035012a119403e863c80bb07b4048816f1d9212d202dc0090f0901660b7800502a9015674a8d051c2603e47394053a49e3722024c04f024a0072014ce8d06b601b200cc0190051010e1bd82b50562370a00cc01902e6045c232403f81d609241e14005871218cc01f85b9000900fe31981c5004b02841c2838907020d94319856b008600fc15f805300e600040248e771c2239b40128dc880a718cc0024025804a08243c387510fae290c698856500460b1c19c8cdd0776116c0cb81ff0152347a024c2d118ae0c448a6403f871218cc1c2838106ca15ac170807300863b248aa80011cee3a347088cff06b639b4184803f00c9010e11082268073143406c402f805e01d4022804300aa00cc024803900ba298c0a1889d102a1d9412a8a0b113a20443cd88150f6e1084396804505e2016451882df226e40f486e805300b6290202ec043008a04dc09281b880b7080c4ae40598416063c04d82030c060a444074039826e01140198a67024a00e46eb831b05be2b245b2820b01360c3c301813f026e299c02281250072375c18d8ac905be2d94105809b016a0c6433f8c0902861e7c3d18765024605a40b58b851822038c02c85b904224464872830d0a210166604814312462e9a024c043026e00bc03a804500aa00cc0248a67024a00e46eb831b05be))) (q (q (ReplayFast.packedGroup 4 0x2c1fe400586221b4c00e800d0006004400080091d1a3a3c2b18d3b07fa3e0c31988dd0016338c1c38dc7000a370c1e98a7103ee18ac3ea87d10fa620c47b08fab002600cc2f7864d0739004e0008dc71d1a158c2f080130b2a165c40587fe801b00040048e8d003a0b6c36986450c66373437980551a7600341308f8311ba41a415e8ce30042371c055821f046a1ea419b8db10f3600b475a8374803b0c4400cd155000604da006c8dd06d200242074003800200341a98003003200741788cb8803b0c9412281d080330d4c188801100320074001800d11ba32e48278f8300e2120c34f854d00ae1bbc375802706ae0d54176832e803300341888011003235ac00b80710f4d00660088d65002e01c43d8400d86a60034188801100023a3474780250086002c00c402591ba00041a983110022122400ec0091d1a00dc188803d004a11e41b48d6b003a3a22012c003006e0c4401a8495077a0f5400ec01d007e134c04c8024807b000c01b8475053a00d68a481d902960d540298034806f00a4399844e8033388c15a83ec800b3a3c00c8245000a00dc021400580320d941228037001615b4014880b0ff20d6c1b58585030216fc2bf8041000a0a240224005926a00142ee83e900a100de2b68365048603742df401986ca00644494035807a) (ReplayFast.packedGroup 3 0x160068365000235ac67f801b00523a341308e271d162374736830900160c840118e570f9e1f5c0fb80051d1e45548348dc9046a04140048e10800b07dc00088dd1cda0c84745855d0c560acc6e48f671c22001400f400d800235ac0148e8d11ba224c2438311008d00162be85e10efd000e8348121000600043198073048a3a341ad8005013a013a002c0310bd200e2001c029000a0c4400680030ce6000474685eb009100360028311000223748ac86f30de20da40244009805a00ec04940058622006401480090002456469d88dd1b8e00bc0028dd706223a341e9804f05d2005a004c00500023a3c02180550052)) (q (ReplayFast.packedGroup 2 0x143198001002900160008d6b00523a341308e27000a00ac7c19175000e100c0e24005800235ac0148e8d04c2389c7458cff001a0d9400281c5045e002446e87b11d1e39b4184824d004614fc3ea87d110623d8429c85e91e96116c17e846310160ac41da80f51ca900260e2800122aa372400582af1cad) (ReplayFast.packedGroup 0 0x78001000a001c8aa8d6b00063722003c00500e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26827 : (runProg 6 (evenMask 217) (s26827,get4 s26827 0) p26827).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h44 h76 h82 h86 h88 h90 h94 h96 h102 h108 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s26827 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R Z5056 u76 76),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨Z2033,(R Z5832 u120 120),Z2033,Z2033⟩,⟨(R u63 Z2814 63),Z7168,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4020,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5188,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2182,(R (R Z6332 u44 44) u108 108),Z2182,Z2182⟩,⟨(R u127 Z3056 127),(R (R (R Z7547 u44 44) u88 88) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z406,Z4783,Z406,Z406⟩,⟨(R u94 Z1479 94),(R Z5451 u120 120),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2387,(R Z6802 u88 88),Z2387,Z2387⟩,⟨(R u63 Z3238 63),Z7767,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4906 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1850,(R Z5679 u102 102),Z1850,Z1850⟩,⟨(R u113 Z2621 113),Z6980,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3767,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z975,Z5094,Z975,Z975⟩,⟨Z2050,(R Z5851 u120 120),Z2050,Z2050⟩,⟨Z2883,Z7397,Z2883,Z2883⟩⟩,⟨⟨(R u22 Z267 22),(R (R Z4611 u102 102) u120 120),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1273,Z5248,Z1273,Z1273⟩,⟨Z2235,(R (R Z6475 u44 44) u108 108),Z2235,Z2235⟩,⟨Z3101,Z7616,Z3101,Z3101⟩⟩,⟨⟨Z459,Z4831,Z459,Z459⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5481,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6864 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3264,Z7828,Z3264,Z3264⟩⟩,⟨⟨Z712,(R Z4936 u76 76),Z712,Z712⟩,⟨Z1891,Z5762,Z1891,Z1891⟩,⟨Z2666,(R (R Z7027 u44 44) u108 108),Z2666,Z2666⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3847,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u82 Z1010 82),Z5150,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2110,Z5980,Z2110,Z2110⟩,⟨(R u113 Z2958 113),(R (R Z7448 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4743 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1362,(R Z5283 u102 102),Z1362,Z1362⟩,⟨Z2342,Z6660,Z2342,Z2342⟩,⟨(R u63 Z3140 63),Z7671,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4864,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1760 u102 102),Z5588,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2518 49),Z6892,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3321⟩,⟨⟨(R u15 Z741 15),(R (R Z4993 u76 76) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1933,Z5788,Z1933,Z1933⟩,⟨(R Z2698 u120 120),Z7080,(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3591⟩⟩,⟨⟨⟨Z163,Z3877,Z163,Z163⟩,⟨(R u22 Z1086 22),Z5170,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2143,Z6108,Z2143,Z2143⟩,⟨Z3008,(R (R (R Z7507 u44 44) u88 88) u108 108),Z3008,Z3008⟩⟩,⟨⟨Z374,Z4763,Z374,Z374⟩,⟨(R u26 Z1398 26),(R Z5307 u120 120),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2359,Z6730,Z2359,Z2359⟩,⟨(R Z3202 u30 30),Z7746,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R Z590 u44 44),Z4883,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1815,(R Z5624 u102 102),Z1815,Z1815⟩,⟨(R u49 Z2544 49),Z6943,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3432⟩,⟨⟨(R u15 Z763 15),(R Z5029 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1990,(R Z5806 u102 102),Z1990,Z1990⟩,⟨(R u22 Z2757 22),Z7133,(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z941,Z5065,Z941,Z941⟩,⟨Z2038,Z5839,Z2038,Z2038⟩,⟨(R u127 Z2847 127),Z7172,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4044,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1183 22),Z5192,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R Z2186 u108 108),(R Z6352 u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3068,(R (R (R Z7557 u44 44) u88 88) u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z424 1),(R Z4804 u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1499 u95 95),Z5466,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2396 u102 102),Z6827,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3247 63),(R (R Z7788 u44 44) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z689,(R (R Z4918 u76 76) u120 120),Z689,Z689⟩,⟨Z1863,Z5691,Z1863,Z1863⟩,⟨(R u113 Z2632 113),(R (R Z6996 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z980,(R Z5099 u120 120),Z980,Z980⟩,⟨Z2074,Z5864,Z2074,Z2074⟩,⟨(R u49 Z2920 49),(R Z7408 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4661 u120 120),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5256,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R Z2240 u108 108),(R (R Z6552 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3115,Z7632,Z3115,Z3115⟩⟩,⟨⟨(R u26 Z473 26),Z4836,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5491 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2476 u44 44),(R (R Z6869 u44 44) u108 108),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3269 63),Z7839,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4957 u76 76) u102 102),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1911,(R Z5771 u120 120),Z1911,Z1911⟩,⟨Z2671,Z7032,Z2671,Z2671⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1023,Z5155,Z1023,Z1023⟩,⟨Z2116,Z6024,Z2116,Z2116⟩,⟨(R u26 Z2978 26),(R (R Z7481 u44 44) u108 108),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4747 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1369,Z5294,Z1369,Z1369⟩,⟨Z2347,(R (R Z6684 u44 44) u108 108),Z2347,Z2347⟩,⟨(R u127 Z3153 127),(R (R Z7679 u44 44) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4868 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1770,Z5609,Z1770,Z1770⟩,⟨(R u113 Z2525 113),Z6898,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3333⟩,⟨⟨(R u79 Z746 79),(R Z5014 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1937,(R (R Z5793 u102 102) u120 120),Z1937,Z1937⟩,⟨(R u49 Z2717 49),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3596⟩⟩,⟨⟨⟨Z173,Z3881,Z173,Z173⟩,⟨(R (R u22 (R Z1102 u18 18) 22) u30 30),(R Z5175 u120 120),(R (R u22 (R Z1102 u18 18) 22) u30 30),(R (R u22 (R Z1102 u18 18) 22) u30 30)⟩,⟨Z2153,Z6136,Z2153,Z2153⟩,⟨(R Z3016 u90 90),(R Z7523 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z378,Z4767,Z378,Z378⟩,⟨(R u26 Z1410 26),(R Z5311 u120 120),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2363,(R (R Z6743 u44 44) u108 108),Z2363,Z2363⟩,⟨(R u94 Z3212 94),Z7752,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u15 Z621 15),Z4888,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1821,Z5636,Z1821,Z1821⟩,⟨(R u113 Z2568 113),(R Z6952 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3437⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z5037 u76 76),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z2004,(R Z5810 u102 102),Z2004,Z2004⟩,⟨(R u22 Z2768 22),Z7150,(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z951,Z5069,Z951,Z951⟩,⟨Z2042,Z5843,Z2042,Z2042⟩,⟨(R Z2855 u120 120),(R (R (R Z7315 u44 44) u88 88) u108 108),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z247,(R (R Z4111 u76 76) u120 120),Z247,Z247⟩,⟨Z1192,(R Z5213 u102 102),Z1192,Z1192⟩,⟨Z2203,(R (R (R Z6384 u44 44) u88 88) u108 108),Z2203,Z2203⟩,⟨Z3086,(R Z7562 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z440 65),Z4809,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z5471,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R Z2400 u102 102),(R (R Z6843 u44 44) u108 108),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3251 127),(R (R Z7808 u44 44) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4927 u76 76),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1868 u108 108),(R Z5706 u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2636 113),Z7007,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3823,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z991 u18 18),Z5120,(R Z991 u18 18),(R Z991 u18 18)⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5869 u120 120),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u113 Z2940 113),Z7420,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4724 u120 120),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u26 Z1292 26),(R Z5274 u120 120),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2301,Z6596,Z2301,Z2301⟩,⟨(R Z3121 u108 108),Z7650,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z503,Z4841,Z503,Z503⟩,⟨Z1712,Z5501,Z1712,Z1712⟩,⟨(R Z2502 u108 108),(R (R Z6876 u44 44) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3293 127),(R (R Z7846 u44 44) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4962 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1920 u102 102),Z5775,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2682,(R Z7054 u88 88),Z2682,Z2682⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1063,(R Z5160 u102 102),Z1063,Z1063⟩,⟨Z2130,Z6076,Z2130,Z2130⟩,⟨(R u26 Z2984 26),(R Z7489 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z356,Z4751,Z356,Z356⟩,⟨(R Z1388 u95 95),Z5299,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2351,Z6711,Z2351,Z2351⟩,⟨Z3175,Z7686,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4873 u102 102) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1788,Z5616,Z1788,Z1788⟩,⟨(R u113 Z2530 113),Z6920,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3357⟩,⟨⟨(R u79 Z751 79),(R (R Z5021 u76 76) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1942,(R Z5798 u102 102),Z1942,Z1942⟩,⟨(R u113 Z2733 113),(R Z7094 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3633⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3885,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1150,Z5179,Z1150,Z1150⟩,⟨(R Z2162 u44 44),Z6156,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3025 63),(R Z7528 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z390,(R Z4775 u102 102),Z390,Z390⟩,⟨(R u96 Z1438 96),Z5436,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2367,(R Z6779 u88 88),Z2367,Z2367⟩,⟨(R u94 Z3221 94),Z7758,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z634 15),Z4896,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1828,(R Z5650 u120 120),Z1828,Z1828⟩,⟨(R u113 Z2573 113),(R Z6957 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3452⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z5041 u76 76),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2016,(R (R Z5814 u102 102) u120 120),Z2016,Z2016⟩,⟨(R (R Z2800 u102 102) u120 120),Z7159,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3762,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z966 u81 81),Z5089,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2046,(R Z5847 u120 120),Z2046,Z2046⟩,⟨Z2878,Z7341,Z2878,Z2878⟩⟩,⟨⟨(R u22 Z261 22),Z4184,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1201,Z5220,Z1201,Z1201⟩,⟨(R Z2214 u44 44),Z6428,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3095 u44 44),(R Z7566 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z449 65),Z4826,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5477 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6849,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),Z7817,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4931 u76 76),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1873,(R Z5757 u102 102),Z1873,Z1873⟩,⟨Z2658,Z7016,Z2658,Z2658⟩,Z3534⟩⟩,⟨⟨⟨Z88,Z3829,Z88,Z88⟩,⟨(R u82 Z1000 82),Z5131,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2084,(R (R Z5934 u44 44) u108 108),Z2084,Z2084⟩,⟨(R u113 Z2952 113),(R (R Z7429 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4738 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R u26 (R Z1310 u18 18) 26) u30 30),(R Z5278 u102 102),(R (R u26 (R Z1310 u18 18) 26) u30 30),(R (R u26 (R Z1310 u18 18) 26) u30 30)⟩,⟨Z2319,Z6628,Z2319,Z2319⟩,⟨(R u63 Z3125 63),(R (R Z7662 u44 44) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4847,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1736,Z5505,Z1736,Z1736⟩,⟨(R u49 Z2509 49),Z6885,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z7852,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4982 u76 76) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1929,(R Z5783 u120 120),Z1929,Z1929⟩,⟨Z2693,Z7072,Z2693,Z2693⟩,Z3577⟩⟩,⟨⟨⟨Z158,Z3873,Z158,Z158⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5164 u102 102),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2135,Z6093,Z2135,Z2135⟩,⟨Z2997,(R Z7497 u88 88),Z2997,Z2997⟩⟩,⟨⟨Z365,Z4758,Z365,Z365⟩,⟨(R Z1393 u95 95),Z5303,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2355,(R Z6717 u88 88),Z2355,Z2355⟩,⟨Z3198,Z7738,Z3198,Z3198⟩⟩,⟨⟨Z586,Z4877,Z586,Z586⟩,⟨Z1799,(R Z5620 u102 102),Z1799,Z1799⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6934,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3394⟩,⟨⟨Z758,(R (R Z5025 u76 76) u102 102),Z758,Z758⟩,⟨Z1977,(R Z5802 u102 102),Z1977,Z1977⟩,⟨(R u113 Z2744 113),Z7116,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3641⟩⟩,⟨⟨⟨Z194,Z3983,Z194,Z194⟩,⟨Z1167,(R Z5184 u120 120),Z1167,Z1167⟩,⟨Z2171,Z6280,Z2171,Z2171⟩,⟨(R u127 Z3045 127),(R Z7537 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z401,Z4779,Z401,Z401⟩,⟨(R Z1469 u30 30),Z5442,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2378,(R Z6793 u88 88),Z2378,Z2378⟩,⟨(R u63 Z3232 63),(R (R Z7762 u44 44) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4901 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1837,(R Z5675 u102 102),Z1837,Z1837⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6973,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3458⟩,⟨⟨(R u82 Z906 82),(R (R Z5051 u76 76) u120 120),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z2029,Z5819,Z2029,Z2029⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R Z7164 u44 44) u108 108),(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3721,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,Z5058,Z917,Z917⟩,⟨Z2034,Z5833,Z2034,Z2034⟩,⟨(R u63 Z2815 63),Z7169,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4040 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5189,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R Z2183 u108 108),Z6343,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3057 127),(R Z7548 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4800,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 Z1480 94),Z5452,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2390,(R Z6803 u88 88),Z2390,Z2390⟩,⟨(R u63 Z3239 63),Z7768,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4911 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1851,(R Z5684 u120 120),Z1851,Z1851⟩,⟨(R u113 Z2622 113),Z6981,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3769,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z976,Z5095,Z976,Z976⟩,⟨Z2061,Z5852,Z2061,Z2061⟩,⟨Z2884,(R Z7399 u88 88),Z2884,Z2884⟩⟩,⟨⟨Z275,(R Z4617 u102 102),Z275,Z275⟩,⟨Z1274,(R Z5249 u102 102),Z1274,Z1274⟩,⟨(R Z2236 u108 108),(R (R Z6476 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3106,(R (R Z7624 u44 44) u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u26 Z465 26),Z4832,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5488,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6865,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3265 63),(R (R Z7833 u44 44) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4953 u76 76),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1892,Z5764,Z1892,Z1892⟩,⟨Z2667,(R (R Z7028 u44 44) u108 108),Z2667,Z2667⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u82 Z1011 82),Z5151,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2112,Z5992,Z2112,Z2112⟩,⟨Z2961,Z7451,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z334 79),(R Z4744 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1363,(R Z5284 u102 102),Z1363,Z1363⟩,⟨Z2343,Z6668,Z2343,Z2343⟩,⟨Z3149,(R (R Z7673 u44 44) u108 108),Z3149,Z3149⟩⟩,⟨⟨(R u15 Z519 15),(R Z4865 u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1761 u102 102),Z5591,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2521 49),Z6893,(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3322⟩,⟨⟨(R u79 Z742 79),(R Z4995 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1934,(R Z5789 u102 102),Z1934,Z1934⟩,⟨(R Z2699 u120 120),(R Z7082 u88 88),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3593⟩⟩,⟨⟨⟨Z164,Z3878,Z164,Z164⟩,⟨(R u22 Z1092 22),Z5172,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2144,(R Z6116 u88 88),Z2144,Z2144⟩,⟨(R Z3013 u90 90),(R Z7508 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z375,Z4764,Z375,Z375⟩,⟨Z1404,Z5308,Z1404,Z1404⟩,⟨Z2360,(R Z6734 u88 88),Z2360,Z2360⟩,⟨(R Z3203 u30 30),(R (R Z7749 u44 44) u108 108),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R Z591 u44 44),Z4885,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1817,(R Z5629 u120 120),Z1817,Z1817⟩,⟨(R u49 Z2546 49),(R Z6946 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3433⟩,⟨⟨(R u15 Z765 15),(R Z5032 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1999,(R Z5807 u102 102),Z1999,Z1999⟩,⟨(R u22 Z2763 22),Z7134,(R u22 Z2763 22),(R u22 Z2763 22)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z948,Z5066,Z948,Z948⟩,⟨Z2039,(R Z5840 u120 120),Z2039,Z2039⟩,⟨(R u127 Z2849 127),Z7305,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4095 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u22 Z1185 22),Z5209,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2187,(R Z6372 u88 88),Z2187,Z2187⟩,⟨Z3071,(R (R (R Z7558 u44 44) u88 88) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z426 1),Z4805,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z5468,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨Z2397,Z6839,Z2397,Z2397⟩,⟨(R u127 Z3248 127),(R (R Z7789 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4919 u76 76),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1865 u108 108),(R Z5702 u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2633 113),Z6997,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3512⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3799,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z987,Z5100,Z987,Z987⟩,⟨(R (R Z2077 u102 102) u120 120),Z5865,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u49 Z2921 49),(R Z7410 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4663 u120 120),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5268 u102 102),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2241,Z6556,Z2241,Z2241⟩,⟨(R Z3118 u108 108),Z7644,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u26 Z475 26),Z4837,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5492,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2477 u44 44),Z6873,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3270 63),Z7841,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u94 Z717 94),(R Z4958 u76 76),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1912,Z5772,Z1912,Z1912⟩,⟨Z2672,Z7034,Z2672,Z2672⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1025 22),(R Z5157 u102 102),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2121,Z6028,Z2121,Z2121⟩,⟨(R u26 Z2980 26),(R (R Z7482 u44 44) u108 108),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4748 u76 76) u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1375,(R Z5295 u120 120),Z1375,Z1375⟩,⟨Z2348,(R (R Z6688 u44 44) u108 108),Z2348,Z2348⟩,⟨(R u127 Z3162 127),(R (R Z7680 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4869 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1771,Z5613,Z1771,Z1771⟩,⟨(R u113 Z2526 113),Z6899,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3341⟩,⟨⟨(R u79 Z747 79),(R Z5017 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1938,(R Z5795 u102 102),Z1938,Z1938⟩,⟨(R u113 Z2727 113),(R Z7091 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3613⟩⟩,⟨⟨⟨Z179,Z3882,Z179,Z179⟩,⟨Z1129,Z5176,Z1129,Z1129⟩,⟨Z2154,Z6140,Z2154,Z2154⟩,⟨(R Z3017 u90 90),(R Z7524 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z379,Z4769,Z379,Z379⟩,⟨Z1414,Z5312,Z1414,Z1414⟩,⟨Z2364,Z6746,Z2364,Z2364⟩,⟨(R u94 Z3213 94),(R (R Z7754 u44 44) u108 108),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4891 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1822,(R Z5640 u120 120),Z1822,Z1822⟩,⟨(R u113 Z2569 113),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3439⟩,⟨⟨(R u79 Z788 79),(R Z5038 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2006,(R (R Z5811 u102 102) u120 120),Z2006,Z2006⟩,⟨(R u22 Z2769 22),Z7155,(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z952,(R Z5070 u120 120),Z952,Z952⟩,⟨Z2043,(R Z5844 u120 120),Z2043,Z2043⟩,⟨Z2871,(R Z7318 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u22 Z250 22),(R (R Z4112 u76 76) u120 120),(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u22 Z1194 22),Z5215,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2204,(R Z6388 u88 88),Z2204,Z2204⟩,⟨(R Z3092 u44 44),(R Z7563 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4810 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z5472,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨Z2401,Z6845,Z2401,Z2401⟩,⟨(R u127 Z3253 127),(R (R Z7810 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4928 u76 76) u102 102),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1869 u108 108),(R Z5754 u102 102),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2647,(R (R Z7011 u44 44) u108 108),Z2647,Z2647⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z996 u18 18),(R Z5124 u120 120),(R Z996 u18 18),(R Z996 u18 18)⟩,⟨(R Z2081 u120 120),(R Z5870 u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u113 Z2943 113),Z7421,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z300,(R Z4733 u76 76),Z300,Z300⟩,⟨(R u26 Z1298 26),Z5275,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2303,Z6604,Z2303,Z2303⟩,⟨(R Z3122 u108 108),Z7651,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4842,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1723,Z5502,Z1723,Z1723⟩,⟨(R Z2503 u108 108),(R (R Z6877 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R Z7847 u44 44) u108 108),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4963 u76 76) u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1922 u102 102),(R Z5776 u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2683,Z7066,Z2683,Z2683⟩,Z3572⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨Z1064,(R Z5161 u102 102),Z1064,Z1064⟩,⟨Z2131,Z6080,Z2131,Z2131⟩,⟨Z2986,(R Z7491 u88 88),Z2986,Z2986⟩⟩,⟨⟨Z359,Z4753,Z359,Z359⟩,⟨(R Z1389 u95 95),(R Z5300 u120 120),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2352,Z6712,Z2352,Z2352⟩,⟨Z3177,Z7687,Z3177,Z3177⟩⟩,⟨⟨(R Z562 u76 76),(R Z4874 u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1789,(R Z5617 u102 102),Z1789,Z1789⟩,⟨(R u113 Z2531 113),(R (R Z6927 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3359⟩,⟨⟨(R u79 Z753 79),(R (R Z5022 u76 76) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1943,(R (R Z5799 u102 102) u120 120),Z1943,Z1943⟩,⟨(R u113 Z2738 113),Z7108,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3635⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3886,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1151,(R Z5180 u120 120),Z1151,Z1151⟩,⟨Z2168,Z6164,Z2168,Z2168⟩,⟨(R u63 Z3031 63),(R Z7529 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z392,Z4776,Z392,Z392⟩,⟨(R (R Z1444 u76 76) u90 90),Z5439,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2368,Z6780,Z2368,Z2368⟩,⟨(R u94 Z3222 94),(R (R Z7759 u44 44) u108 108),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z643,(R Z4898 u120 120),Z643,Z643⟩,⟨Z1830,(R Z5651 u120 120),Z1830,Z1830⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z6958 u88 88),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3454⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5044 u76 76) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2025,(R (R Z5815 u102 102) u120 120),Z2025,Z2025⟩,⟨(R (R Z2801 u86 86) u120 120),Z7161,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3763,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z967 u81 81),Z5090,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2047,Z5848,Z2047,Z2047⟩,⟨Z2880,(R (R Z7389 u44 44) u108 108),Z2880,Z2880⟩⟩,⟨⟨Z262,(R Z4244 u120 120),Z262,Z262⟩,⟨(R Z1207 u32 32),Z5221,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2229,(R (R Z6432 u44 44) u108 108),Z2229,Z2229⟩,⟨(R Z3096 u44 44),(R (R Z7573 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z450 65),Z4828,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R (R Z5478 u102 102) u120 120),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6851 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3258 127),Z7821,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4933 u76 76),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1875,(R (R Z5758 u102 102) u120 120),Z1875,Z1875⟩,⟨Z2661,Z7018,Z2661,Z2661⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1004,(R Z5135 u120 120),Z1004,Z1004⟩,⟨Z2104,Z5946,Z2104,Z2104⟩,⟨(R u113 Z2953 113),Z7431,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4739 u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R u26 Z1311 26) u30 30),(R Z5280 u102 102),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨Z2326,(R (R Z6636 u44 44) u108 108),Z2326,Z2326⟩,⟨(R u63 Z3126 63),Z7665,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z510 u90 90),Z4848,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1737,(R Z5506 u120 120),Z1737,Z1737⟩,⟨(R u49 Z2511 49),(R Z6887 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3317⟩,⟨⟨(R u15 Z732 15),(R Z4984 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1930,Z5784,Z1930,Z1930⟩,⟨(R Z2694 u120 120),Z7074,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3578⟩⟩,⟨⟨⟨Z159,Z3874,Z159,Z159⟩,⟨(R (R Z1074 u81 81) u86 86),Z5165,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2136,Z6095,Z2136,Z2136⟩,⟨Z3002,(R Z7498 u88 88),Z3002,Z3002⟩⟩,⟨⟨Z366,(R Z4759 u102 102),Z366,Z366⟩,⟨Z1394,(R Z5304 u120 120),Z1394,Z1394⟩,⟨Z2356,Z6719,Z2356,Z2356⟩,⟨(R Z3199 u30 30),Z7739,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z587 u44 44),Z4879,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1812,(R Z5621 u102 102),Z1812,Z1812⟩,⟨Z2541,Z6936,Z2541,Z2541⟩,Z3395⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5026 u76 76) u102 102) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1978,(R Z5803 u102 102),Z1978,Z1978⟩,⟨(R u113 Z2745 113),Z7117,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3984,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1168,Z5185,Z1168,Z1168⟩,⟨Z2179,Z6288,Z2179,Z2179⟩,⟨(R u127 Z3049 127),(R (R (R Z7541 u44 44) u88 88) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z403 u88 88),Z4780,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1470 u30 30),Z5444,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2380,(R Z6796 u88 88),Z2380,Z2380⟩,⟨(R u63 Z3233 63),Z7764,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4902 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1843 u44 44),(R Z5676 u102 102),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2597 49),Z6974,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3460⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R Z5052 u76 76),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨Z2030,(R Z5820 u120 120),Z2030,Z2030⟩,⟨Z2806,(R (R Z7165 u44 44) u108 108),Z2806,Z2806⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3722,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z922,Z5063,Z922,Z922⟩,⟨Z2035,(R Z5835 u120 120),Z2035,Z2035⟩,⟨(R u63 Z2826 63),Z7170,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4041,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5190 u120 120),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R Z2184 u108 108),Z6347,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3062 127),(R Z7549 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4801,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1481 94),(R Z5464 u102 102),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2393,(R Z6804 u88 88),Z2393,Z2393⟩,⟨(R u63 Z3241 63),(R (R Z7777 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z671,(R (R Z4912 u76 76) u102 102),Z671,Z671⟩,⟨Z1856,Z5689,Z1856,Z1856⟩,⟨(R u113 Z2623 113),Z6993,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z977,Z5097,Z977,Z977⟩,⟨Z2063,Z5858,Z2063,Z2063⟩,⟨Z2885,(R Z7401 u88 88),Z2885,Z2885⟩⟩,⟨⟨Z284,(R Z4620 u102 102),Z284,Z284⟩,⟨Z1277,Z5251,Z1277,Z1277⟩,⟨(R Z2237 u108 108),Z6488,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3108,(R (R Z7626 u44 44) u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u26 Z471 26),Z4834,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5489,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2454,Z6866,Z2454,Z2454⟩,⟨(R u63 Z3266 63),(R (R Z7835 u44 44) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4954 u76 76),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1894,(R Z5765 u120 120),Z1894,Z1894⟩,⟨Z2668,(R (R Z7029 u44 44) u108 108),Z2668,Z2668⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3858,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z1012 82),Z5153,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2113,(R (R Z6012 u44 44) u108 108),Z2113,Z2113⟩,⟨Z2965,(R (R Z7469 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z335 79),(R Z4745 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1364,(R Z5289 u120 120),Z1364,Z1364⟩,⟨Z2344,(R (R Z6676 u44 44) u108 108),Z2344,Z2344⟩,⟨(R u127 Z3151 127),Z7677,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4866,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1763 u102 102),(R Z5595 u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2522 49),(R (R Z6896 u44 44) u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3325⟩,⟨⟨(R u79 Z743 79),(R (R Z4999 u76 76) u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1935,(R Z5791 u102 102),Z1935,Z1935⟩,⟨Z2700,(R Z7083 u88 88),Z2700,Z2700⟩,Z3594⟩⟩,⟨⟨⟨Z165,Z3879,Z165,Z165⟩,⟨(R (R u22 (R Z1098 u18 18) 22) u30 30),Z5173,(R (R u22 (R Z1098 u18 18) 22) u30 30),(R (R u22 (R Z1098 u18 18) 22) u30 30)⟩,⟨Z2145,Z6120,Z2145,Z2145⟩,⟨(R Z3014 u90 90),(R Z7510 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z376,(R Z4765 u120 120),Z376,Z376⟩,⟨(R u26 Z1408 26),Z5309,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2361,Z6738,Z2361,Z2361⟩,⟨Z3208,Z7750,Z3208,Z3208⟩⟩,⟨⟨Z618,(R Z4886 u120 120),Z618,Z618⟩,⟨Z1818,Z5634,Z1818,Z1818⟩,⟨(R u49 Z2547 49),(R Z6947 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3434⟩,⟨⟨(R u15 Z767 15),(R (R Z5033 u76 76) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2001,(R (R Z5808 u102 102) u120 120),Z2001,Z2001⟩,⟨(R u22 Z2766 22),Z7135,(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z949,Z5067,Z949,Z949⟩,⟨Z2040,Z5841,Z2040,Z2040⟩,⟨(R u127 Z2850 127),(R Z7307 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4096 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1186 22),Z5210,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R Z2188 u108 108),(R Z6380 u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3080,(R (R (R Z7559 u44 44) u88 88) u108 108),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z434 65),Z4806,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5469,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R Z2398 u102 102),Z6841,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3249 127),Z7794,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z693,(R Z4922 u76 76),Z693,Z693⟩,⟨(R Z1866 u108 108),Z5703,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2634 113),Z6999,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,Z5117,Z989,Z989⟩,⟨(R Z2078 u102 102),(R Z5866 u120 120),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u49 Z2929 49),Z7414,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4668,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5270,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2295,Z6568,Z2295,Z2295⟩,⟨Z3119,Z7646,Z3119,Z3119⟩⟩,⟨⟨(R u26 Z478 26),Z4839,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5493,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2478,(R (R Z6874 u44 44) u108 108),Z2478,Z2478⟩,⟨(R u63 Z3272 63),(R (R Z7844 u44 44) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z719,(R Z4959 u76 76),Z719,Z719⟩,⟨(R Z1918 u102 102),Z5773,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2673,Z7035,Z2673,Z2673⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3862,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1031 22),(R Z5158 u102 102),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2125,Z6032,Z2125,Z2125⟩,⟨(R u26 Z2981 26),Z7486,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4749 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1376,Z5296,Z1376,Z1376⟩,⟨Z2349,Z6696,Z2349,Z2349⟩,⟨(R u127 Z3164 127),(R (R Z7681 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4871 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1782,(R Z5614 u120 120),Z1782,Z1782⟩,⟨(R u113 Z2527 113),Z6900,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3351⟩,⟨⟨(R u79 Z748 79),(R (R Z5018 u76 76) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1939,(R Z5796 u102 102),Z1939,Z1939⟩,⟨(R u113 Z2731 113),(R Z7092 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3620⟩⟩,⟨⟨⟨Z183,Z3883,Z183,Z183⟩,⟨Z1130,Z5177,Z1130,Z1130⟩,⟨Z2155,Z6148,Z2155,Z2155⟩,⟨Z3018,(R (R (R Z7526 u44 44) u88 88) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z380,Z4771,Z380,Z380⟩,⟨(R u96 Z1425 96),Z5433,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2365,Z6747,Z2365,Z2365⟩,⟨(R u94 Z3218 94),Z7755,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u15 Z630 15),Z4892,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1824,(R Z5647 u120 120),Z1824,Z1824⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6955 u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3445⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z5039 u76 76) u120 120),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2007,(R Z5812 u102 102),Z2007,Z2007⟩,⟨(R u22 Z2773 22),Z7156,(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3760,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z960,Z5071,Z960,Z960⟩,⟨Z2044,Z5845,Z2044,Z2044⟩,⟨Z2872,(R Z7319 u88 88),Z2872,Z2872⟩⟩,⟨⟨Z256,(R Z4153 u102 102),Z256,Z256⟩,⟨(R u22 Z1195 22),Z5218,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R Z2211 u44 44),(R Z6396 u88 88),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3093,(R Z7564 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z446 65),Z4811,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5473 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6846,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3254 127),(R (R Z7811 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z697 u30 30),(R Z4929 u76 76),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1870 u108 108),(R Z5755 u102 102),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2652,Z7012,Z2652,Z2652⟩,Z3531⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3827,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z998 82),Z5125,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z2082 u102 102) u120 120),Z5871,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u113 Z2946 113),Z7424,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4734 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1304 26),Z5276,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2315,(R (R Z6612 u44 44) u108 108),Z2315,Z2315⟩,⟨(R Z3123 u108 108),(R (R Z7655 u44 44) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z507 u76 76),Z4845,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1733,(R Z5503 u120 120),Z1733,Z1733⟩,⟨Z2504,Z6881,Z2504,Z2504⟩,⟨(R u127 Z3296 127),(R (R Z7848 u44 44) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4964 u76 76),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1923,Z5777,Z1923,Z1923⟩,⟨Z2687,(R Z7068 u88 88),Z2687,Z2687⟩,Z3574⟩⟩,⟨⟨⟨Z146,Z3868,Z146,Z146⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z5162 u102 102) u120 120),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2133,(R (R Z6084 u44 44) u108 108),Z2133,Z2133⟩,⟨Z2992,(R Z7495 u88 88),Z2992,Z2992⟩⟩,⟨⟨Z360,Z4755,Z360,Z360⟩,⟨(R Z1390 u95 95),Z5301,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2353,Z6713,Z2353,Z2353⟩,⟨Z3185,Z7734,Z3185,Z3185⟩⟩,⟨⟨Z576,(R Z4875 u102 102),Z576,Z576⟩,⟨Z1796,(R Z5618 u102 102),Z1796,Z1796⟩,⟨(R u113 Z2534 113),Z6930,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3392⟩,⟨⟨(R u79 Z755 79),(R (R Z5023 u76 76) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1944,(R Z5800 u102 102),Z1944,Z1944⟩,⟨(R u113 Z2739 113),Z7112,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3637⟩⟩,⟨⟨⟨(R Z192 u76 76),(R Z3976 u76 76),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1153,Z5181,Z1153,Z1153⟩,⟨Z2169,Z6168,Z2169,Z2169⟩,⟨(R u63 Z3036 63),(R Z7530 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z394,Z4777,Z394,Z394⟩,⟨Z1466,(R Z5440 u120 120),Z1466,Z1466⟩,⟨Z2375,Z6781,Z2375,Z2375⟩,⟨(R u94 Z3223 94),(R (R Z7760 u44 44) u108 108),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u79 Z645 79),Z4899,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1831,(R Z5669 u120 120),Z1831,Z1831⟩,⟨(R u113 Z2575 113),Z6959,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3455⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5048 u76 76) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2027,(R Z5816 u102 102),Z2027,Z2027⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z7162,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3764,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z969 u81 81),Z5092,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2048,Z5849,Z2048,Z2048⟩,⟨Z2881,(R (R Z7390 u44 44) u108 108),Z2881,Z2881⟩⟩,⟨⟨(R u22 Z263 22),(R Z4460 u120 120),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1235,(R Z5244 u120 120),Z1235,Z1235⟩,⟨Z2230,Z6444,Z2230,Z2230⟩,⟨(R Z3097 u44 44),Z7595,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4829 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 (R u94 Z1645 94) 96),(R Z5479 u102 102),(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6853,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3260 127),(R (R Z7824 u44 44) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z710,(R (R Z4934 u76 76) u120 120),Z710,Z710⟩,⟨Z1881,(R Z5759 u102 102),Z1881,Z1881⟩,⟨Z2664,Z7019,Z2664,Z2664⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3831,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1005,(R Z5148 u102 102),Z1005,Z1005⟩,⟨Z2107,Z5960,Z2107,Z2107⟩,⟨(R u113 Z2955 113),Z7432,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4741 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R u26 (R Z1314 u18 18) 26) u30 30),(R Z5281 u102 102),(R (R u26 (R Z1314 u18 18) 26) u30 30),(R (R u26 (R Z1314 u18 18) 26) u30 30)⟩,⟨Z2327,Z6648,Z2327,Z2327⟩,⟨(R u63 Z3127 63),(R (R Z7668 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4859 u102 102),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1753,(R Z5507 u120 120),Z1753,Z1753⟩,⟨(R u49 Z2514 49),Z6889,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3318⟩,⟨⟨(R u15 Z735 15),(R (R Z4988 u76 76) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1931,(R Z5786 u120 120),Z1931,Z1931⟩,⟨(R Z2695 u120 120),(R (R Z7077 u44 44) u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3579⟩⟩,⟨⟨⟨Z160,Z3875,Z160,Z160⟩,⟨(R u22 Z1079 22),Z5168,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2141,Z6096,Z2141,Z2141⟩,⟨Z3003,(R Z7499 u88 88),Z3003,Z3003⟩⟩,⟨⟨Z369,Z4760,Z369,Z369⟩,⟨(R u26 Z1396 26),Z5305,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2357,(R (R Z6726 u44 44) u108 108),Z2357,Z2357⟩,⟨(R Z3200 u30 30),(R (R Z7743 u44 44) u108 108),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4880 u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1813,(R (R Z5622 u102 102) u120 120),Z1813,Z1813⟩,⟨(R u49 Z2542 49),Z6938,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3397⟩,⟨⟨(R u15 Z760 15),(R (R Z5027 u76 76) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1984,(R (R Z5804 u102 102) u120 120),Z1984,Z1984⟩,⟨Z2750,Z7131,Z2750,Z2750⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3992,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1174,Z5186,Z1174,Z1174⟩,⟨Z2180,Z6292,Z2180,Z2180⟩,⟨(R u127 Z3050 127),(R Z7542 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4781 u120 120),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1471 u30 30),Z5447,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2381,(R Z6799 u88 88),Z2381,Z2381⟩,⟨(R u63 Z3234 63),Z7765,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4903,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1845,(R (R Z5677 u102 102) u120 120),Z1845,Z1845⟩,⟨(R u49 Z2598 49),(R (R Z6977 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3462⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R Z5054 u76 76) u120 120),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨Z2031,Z5822,Z2031,Z2031⟩,⟨(R u63 Z2808 63),(R (R Z7166 u44 44) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3724,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,(R Z5064 u102 102),Z940,Z940⟩,⟨Z2036,(R Z5836 u120 120),Z2036,Z2036⟩,⟨(R u127 Z2846 127),Z7171,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4043,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1181 u95 95),(R Z5191 u120 120),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2185 u108 108),Z6348,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3063 127),(R (R (R Z7552 u44 44) u88 88) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4803,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1482 94),Z5465,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R Z2395 u102 102),(R (R Z6824 u44 44) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3242 63),Z7779,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z680,(R Z4914 u76 76),Z680,Z680⟩,⟨Z1857,(R Z5690 u120 120),Z1857,Z1857⟩,⟨(R u113 Z2624 113),Z6994,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z978,Z5098,Z978,Z978⟩,⟨Z2065,(R Z5860 u120 120),Z2065,Z2065⟩,⟨Z2912,(R (R (R Z7406 u44 44) u88 88) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R Z294 u86 86),(R Z4640 u120 120),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5255 u120 120),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2238 u108 108),Z6544,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3112,Z7628,Z3112,Z3112⟩⟩,⟨⟨Z472,(R Z4835 u120 120),Z472,Z472⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5490,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2475 u44 44),Z6867,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3267 63),(R (R Z7836 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z715,(R Z4956 u76 76),Z715,Z715⟩,⟨Z1896,Z5770,Z1896,Z1896⟩,⟨Z2670,(R (R Z7030 u44 44) u108 108),Z2670,Z2670⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3859,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1021 u88 88),(R Z5154 u120 120),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2115,Z6016,Z2115,Z2115⟩,⟨Z2977,(R (R Z7479 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z340 79),(R Z4746 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1366,Z5290,Z1366,Z1366⟩,⟨Z2345,(R (R Z6680 u44 44) u108 108),Z2345,Z2345⟩,⟨(R u127 Z3152 127),(R (R Z7678 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4867,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1765,(R Z5608 u102 102),Z1765,Z1765⟩,⟨(R u49 Z2524 49),Z6897,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3327⟩,⟨⟨(R u79 Z744 79),(R (R Z5012 u76 76) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1936,(R Z5792 u102 102),Z1936,Z1936⟩,⟨(R u49 Z2706 49),(R Z7085 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3595⟩⟩,⟨⟨⟨Z167,Z3880,Z167,Z167⟩,⟨(R (R u22 (R Z1101 u18 18) 22) u30 30),Z5174,(R (R u22 (R Z1101 u18 18) 22) u30 30),(R (R u22 (R Z1101 u18 18) 22) u30 30)⟩,⟨Z2146,Z6132,Z2146,Z2146⟩,⟨(R Z3015 u90 90),(R Z7511 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z377,Z4766,Z377,Z377⟩,⟨(R u26 Z1409 26),(R Z5310 u120 120),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2362,Z6742,Z2362,Z2362⟩,⟨(R u94 Z3210 94),Z7751,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z619 15),Z4887,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1819,(R Z5635 u120 120),Z1819,Z1819⟩,⟨(R u49 Z2549 49),(R Z6949 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3436⟩,⟨⟨(R u79 Z786 79),(R Z5036 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2002,(R Z5809 u102 102),Z2002,Z2002⟩,⟨Z2767,Z7136,Z2767,Z2767⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z950,Z5068,Z950,Z950⟩,⟨Z2041,Z5842,Z2041,Z2041⟩,⟨(R u127 Z2852 127),(R Z7311 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z244,(R (R Z4109 u76 76) u120 120),Z244,Z244⟩,⟨Z1189,Z5212,Z1189,Z1189⟩,⟨Z2189,(R (R (R Z6383 u44 44) u88 88) u108 108),Z2189,Z2189⟩,⟨Z3082,(R (R (R Z7560 u44 44) u88 88) u108 108),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z437 65),Z4808,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1536 94),(R Z5470 u120 120),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2399 u102 102),Z6842,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3250 127),Z7802,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4924 u76 76),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1867,(R Z5705 u120 120),Z1867,Z1867⟩,⟨(R u113 Z2635 113),Z7000,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3816,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z990,(R Z5118 u102 102),Z990,Z990⟩,⟨(R (R Z2079 u102 102) u120 120),(R Z5867 u120 120),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u49 Z2932 49),Z7419,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4716,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u26 Z1291 26),Z5273,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2300,(R (R Z6584 u44 44) u108 108),Z2300,Z2300⟩,⟨(R Z3120 u108 108),(R (R Z7647 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z492,(R Z4840 u102 102),Z492,Z492⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5497,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2479 u44 44),(R (R Z6875 u44 44) u108 108),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3291 127),(R (R Z7845 u44 44) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4961 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1919 u102 102),Z5774,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2681,Z7036,Z2681,Z2681⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3863,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 Z1032 22),(R Z5159 u102 102),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2128,Z6052,Z2128,Z2128⟩,⟨(R u26 Z2983 26),Z7488,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨Z353,(R Z4750 u76 76),Z353,Z353⟩,⟨Z1381,Z5297,Z1381,Z1381⟩,⟨Z2350,Z6700,Z2350,Z2350⟩,⟨(R u127 Z3166 127),Z7685,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4872 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1783,Z5615,Z1783,Z1783⟩,⟨(R u113 Z2528 113),Z6917,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3352⟩,⟨⟨(R u79 Z750 79),(R Z5019 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1941,(R Z5797 u102 102),Z1941,Z1941⟩,⟨(R u113 Z2732 113),(R Z7093 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3632⟩⟩,⟨⟨⟨Z186,Z3884,Z186,Z186⟩,⟨Z1135,Z5178,Z1135,Z1135⟩,⟨Z2156,(R (R Z6152 u44 44) u108 108),Z2156,Z2156⟩,⟨(R u63 Z3024 63),(R Z7527 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z383,Z4774,Z383,Z383⟩,⟨(R u96 Z1427 96),(R Z5434 u102 102),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2366,(R (R Z6774 u44 44) u108 108),Z2366,Z2366⟩,⟨(R u94 Z3219 94),Z7756,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4895 u120 120),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1825,Z5648,Z1825,Z1825⟩,⟨(R u113 Z2572 113),(R Z6956 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3451⟩,⟨⟨(R u79 Z793 79),(R Z5040 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2009,(R Z5813 u102 102),Z2009,Z2009⟩,⟨Z2774,(R (R Z7158 u44 44) u108 108),Z2774,Z2774⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3761,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z964 u81 81),Z5072,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2045,Z5846,Z2045,Z2045⟩,⟨Z2875,(R (R Z7338 u44 44) u108 108),Z2875,Z2875⟩⟩,⟨⟨(R u22 Z259 22),(R Z4155 u102 102),(R u22 Z259 22),(R u22 Z259 22)⟩,⟨(R u22 Z1198 22),(R Z5219 u120 120),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R Z2212 u44 44),(R Z6400 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3094 u44 44),(R Z7565 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z447 65),Z4812,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5474 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6847,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3255 127),Z7813,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4930 u76 76),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1871,(R Z5756 u102 102),Z1871,Z1871⟩,⟨Z2654,Z7014,Z2654,Z2654⟩,Z3533⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3828,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z999 82),(R Z5129 u102 102),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2083,(R Z5872 u120 120),Z2083,Z2083⟩,⟨(R u113 Z2947 113),Z7425,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4736 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R u26 (R Z1309 u18 18) 26) u30 30),(R Z5277 u102 102),(R (R u26 (R Z1309 u18 18) 26) u30 30),(R (R u26 (R Z1309 u18 18) 26) u30 30)⟩,⟨Z2318,Z6624,Z2318,Z2318⟩,⟨Z3124,Z7658,Z3124,Z3124⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4846 u120 120),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1735,Z5504,Z1735,Z1735⟩,⟨(R Z2505 u108 108),Z6883,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7851,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4965 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1926,(R Z5780 u120 120),Z1926,Z1926⟩,⟨Z2688,Z7070,Z2688,Z2688⟩,Z3575⟩⟩,⟨⟨⟨Z152,Z3869,Z152,Z152⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5163 u102 102),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2134,Z6088,Z2134,Z2134⟩,⟨Z2994,(R (R (R Z7496 u44 44) u88 88) u108 108),Z2994,Z2994⟩⟩,⟨⟨Z363,Z4756,Z363,Z363⟩,⟨(R Z1392 u95 95),Z5302,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2354,Z6716,Z2354,Z2354⟩,⟨Z3194,(R (R Z7736 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨Z579,Z4876,Z579,Z579⟩,⟨Z1798,(R Z5619 u102 102),Z1798,Z1798⟩,⟨(R u113 Z2537 113),Z6931,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3393⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z5024 u76 76) u102 102),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1947,(R Z5801 u102 102),Z1947,Z1947⟩,⟨(R u113 Z2743 113),(R (R Z7113 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3639⟩⟩,⟨⟨⟨(R Z193 u76 76),Z3981,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1154,Z5183,Z1154,Z1154⟩,⟨Z2170,(R (R Z6276 u44 44) u108 108),Z2170,Z2170⟩,⟨(R u63 Z3037 63),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z400 u88 88),Z4778,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1468 u30 30),Z5441,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2377,Z6791,Z2377,Z2377⟩,⟨Z3224,(R (R Z7761 u44 44) u108 108),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z646 79),Z4900,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1834,(R Z5673 u102 102),Z1834,Z1834⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6972,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3456⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5050 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2028,Z5818,Z2028,Z2028⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R Z7163 u44 44) u108 108),(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3765,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z970,(R Z5093 u102 102),Z970,Z970⟩,⟨Z2049,(R Z5850 u120 120),Z2049,Z2049⟩,⟨Z2882,(R (R Z7391 u44 44) u108 108),Z2882,Z2882⟩⟩,⟨⟨Z265,(R Z4601 u102 102),Z265,Z265⟩,⟨(R u26 Z1236 26),Z5245,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2231,(R (R Z6473 u44 44) u108 108),Z2231,Z2231⟩,⟨Z3099,Z7610,Z3099,Z3099⟩⟩,⟨⟨Z455,Z4830,Z455,Z455⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z5480 u102 102),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6858 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7825 u44 44) u108 108),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4935 u76 76),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1885,(R Z5760 u102 102),Z1885,Z1885⟩,⟨Z2665,Z7020,Z2665,Z2665⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3832,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1006,Z5149,Z1006,Z1006⟩,⟨Z2108,(R Z5976 u88 88),Z2108,Z2108⟩,⟨(R u113 Z2956 113),Z7433,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4742 u76 76) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1341,(R (R Z5282 u102 102) u120 120),Z1341,Z1341⟩,⟨Z2339,(R (R Z6656 u44 44) u108 108),Z2339,Z2339⟩,⟨(R u63 Z3128 63),Z7670,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z512,Z4861,Z512,Z512⟩,⟨(R Z1759 u102 102),Z5508,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2515 49),Z6891,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3320⟩,⟨⟨(R u15 Z738 15),(R Z4989 u76 76),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1932,(R Z5787 u120 120),Z1932,Z1932⟩,⟨(R Z2696 u120 120),Z7078,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3589⟩⟩,⟨⟨⟨Z161,Z3876,Z161,Z161⟩,⟨(R u22 Z1080 22),(R Z5169 u120 120),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2142,Z6100,Z2142,Z2142⟩,⟨Z3005,(R Z7502 u88 88),Z3005,Z3005⟩⟩,⟨⟨Z372,Z4761,Z372,Z372⟩,⟨(R u26 Z1397 26),Z5306,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2358,Z6729,Z2358,Z2358⟩,⟨(R Z3201 u30 30),Z7744,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z589 u44 44),Z4881,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1814,(R Z5623 u102 102),Z1814,Z1814⟩,⟨(R u49 Z2543 49),(R (R Z6941 u44 44) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3399⟩,⟨⟨(R u15 Z762 15),(R (R Z5028 u76 76) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1989,(R Z5805 u102 102),Z1989,Z1989⟩,⟨Z2753,(R (R Z7132 u44 44) u108 108),Z2753,Z2753⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4000,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5187 u120 120),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2181,Z6328,Z2181,Z2181⟩,⟨(R u127 Z3051 127),(R Z7544 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z405 u88 88),Z4782,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u94 Z1478 94),Z5450,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2386,(R (R (R Z6801 u44 44) u88 88) u108 108),Z2386,Z2386⟩,⟨(R u63 Z3237 63),Z7766,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4904 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1848,(R Z5678 u102 102),Z1848,Z1848⟩,⟨(R u49 Z2610 49),Z6979,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3463⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z5055 u76 76) u120 120),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2032,(R Z5829 u120 120),Z2032,Z2032⟩,⟨(R u63 Z2811 63),Z7167,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3718⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26827 ok26827)
