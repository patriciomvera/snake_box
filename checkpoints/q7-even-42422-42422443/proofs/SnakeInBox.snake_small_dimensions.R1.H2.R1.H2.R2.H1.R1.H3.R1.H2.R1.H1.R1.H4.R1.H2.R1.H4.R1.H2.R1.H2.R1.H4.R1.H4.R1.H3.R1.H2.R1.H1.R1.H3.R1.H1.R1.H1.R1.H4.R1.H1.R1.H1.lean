import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s37981 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2105567) (lf 108864268189756) (lf 90117)) (node (lf 221207) (lf 9664266256) (lf 221207) (lf 221207)) (node (lf 129207314800843) (lf 1080980466318344244) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781927) (lf 1004410480989077554) (lf 16577781927) (lf 16577781927))) (node (node (lf 92918464454789) (lf 3490077) (lf 1099008063799459948) (lf 92918464454789)) (node (lf 162734700568584) (lf 13825064984) (lf 162734700568584) (lf 162734700568584)) (node (lf 120410819158163) (lf 138552693194836) (lf 120410819158163) (lf 120410819158163)) (node (lf 138554371817700) (lf 1004418179583852624) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10035389081661512728584) (lf 3490127) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1396180759362289702) (lf 92362466754600) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1794139) (lf 1004413776705437704) (lf 1794139) (lf 1794139)) (node (lf 68727597867109) (lf 8560172030501967134728) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14429905047) (lf 3187075) (lf 14429905047) (lf 14429905047)) (node (lf 16912982172) (lf 13825065004) (lf 16912982172) (lf 16912982172)) (node (lf 53332555735073) (lf 1062972117538930708) (lf 53332555735073) (lf 53332555735073)) (node (lf 8389615731) (lf 7674728321559367811092) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 873778601320824964) (lf 8658034801) (lf 114362497499206) (lf 873778601320824964)) (node (lf 1237135) (lf 8265096187314162008080) (lf 1237135) (lf 1237135)) (node (lf 131405666967751) (lf 12482838586) (lf 131405666967751) (lf 131405666967751)) (node (lf 108807751456828358694338600) (lf 122609640865874) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10403029131) (lf 3408175) (lf 8560181070686570725444) (lf 10403029131)) (node (lf 102816082649227) (lf 1008926169741606936) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995510293) (lf 8043735292514105196622) (lf 51132995510293) (lf 51132995510293)) (node (lf 16040911055) (lf 1062977062656868447) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812111379) (lf 3490139) (lf 1812111379) (lf 1812111379)) (node (lf 136901614297257) (lf 11274879016) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956933029675210) (lf 860280996711710732) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664461525) (lf 97865930522636) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10537361555) (lf 4832264227) (lf 10537361555) (lf 10537361555)) (node (lf 1728707) (lf 1117015860944044076) (lf 1728707) (lf 1728707)) (node (lf 827427) (lf 1004423674323501094) (lf 827427) (lf 827427)) (node (lf 68727732084845) (lf 12349390886) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 127558113624156) (lf 13221666949)) (node (lf 15100813469) (lf 92362466721816) (lf 15100813469) (lf 15100813469)) (node (lf 53331750412305) (lf 16643981384) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449976939) (lf 945863680263340100) (lf 7449976939) (lf 7449976939))) (node (node (lf 86321394720907) (lf 3359035) (lf 8707908146763358076998) (lf 86321394720907)) (node (lf 1360147563759878158) (lf 1008892084880769052) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 14295802005) (lf 8855446081551400173658) (lf 14295802005) (lf 14295802005)) (node (lf 141303419347177) (lf 9002677715489687502856) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1220629) (lf 3195235) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 1116988373152940076) (lf 102816351084699) (lf 102816351084699)) (node (lf 12839492374438441861204) (lf 945832893937762316) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16577880279) (lf 945857086213472268) (lf 16577880279) (lf 16577880279))) (node (node (lf 51131384569877) (lf 954842291477086224) (lf 51131384569877) (lf 51131384569877)) (node (lf 98531217821735768226848834) (lf 7822347324439237607470) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990851) (lf 1098983323848310826) (lf 1990851) (lf 1990851)) (node (lf 139105067245757) (lf 12349423658) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 13355901063) (lf 3440913) (lf 936856486981271620) (lf 13355901063)) (node (lf 88859811120685952352403462) (lf 426008) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 123159329751184) (lf 1117015860944044104) (lf 123159329751184) (lf 123159329751184)) (node (lf 9224444023324234301610) (lf 990900776048754758) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731956871) (lf 3293509) (lf 9731956871) (lf 9731956871)) (node (lf 133603213631667) (lf 10469572636) (lf 133603213631667) (lf 133603213631667)) (node (lf 16577650887) (lf 1004379691844468744) (lf 16577650887) (lf 16577650887)) (node (lf 8255332435) (lf 129751499767816) (lf 8255332435) (lf 8255332435))) (node (node (lf 954848892909928580) (lf 3375473) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094074925) (lf 1135007169977434156) (lf 4094074925) (lf 4094074925)) (node (lf 1135030266232520916) (lf 122607895740436) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 136905775554745) (lf 111060607123476) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 121506840682637) (lf 79169669398544) (lf 121506840682637) (lf 121506840682637)) (node (lf 57729796874311) (lf 117653516124212) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547845) (lf 14093639762) (lf 16443547845) (lf 16443547845)) (node (lf 9445872513900345000124) (lf 108863597101106) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 155655) (lf 2056415) (lf 120958896275516) (lf 155655)) (node (lf 778263) (lf 1116971880478736400) (lf 778263) (lf 778263)) (node (lf 1053955576127045770) (lf 1135039055815114804) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 66528037642343) (lf 1044932977064927282) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 92368641532038) (lf 3490079) (lf 8560172059089269456956) (lf 92368641532038)) (node (lf 101716168335497) (lf 15033171992) (lf 101716168335497) (lf 101716168335497)) (node (lf 8043744303020015894674) (lf 136353804124246) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584211047) (lf 1062972121565462608) (lf 7584211047) (lf 7584211047))) (node (node (lf 88520417976457) (lf 3260753) (lf 88520417976457) (lf 88520417976457)) (node (lf 101717107957911) (lf 954855485616783400) (lf 101717107957911) (lf 101717107957911)) (node (lf 50033349713947) (lf 1004418174752014344) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727329169461) (lf 8560181037701221892104) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10330320810210796666888) (lf 3416479) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 21475328032) (lf 15033172012) (lf 21475328032) (lf 21475328032)) (node (lf 12987084341976450596896) (lf 12819152934) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8255135803) (lf 8707745989688981749780) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 4630585349) (lf 1056881) (lf 127556905664586) (lf 4630585349)) (node (lf 1318945) (lf 9298122862643030704144) (lf 1318945) (lf 1318945)) (node (lf 131405532717199) (lf 1135009369000837178) (lf 131405532717199) (lf 131405532717199)) (node (lf 132506789404841) (lf 134153237889140) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624270987) (lf 3162419) (lf 8560226106682844512324) (lf 13624270987)) (node (lf 128655344099466) (lf 1135039055815114776) (lf 128655344099466) (lf 128655344099466)) (node (lf 14832804051) (lf 9150593980134220103758) (lf 14832804051) (lf 14832804051)) (node (lf 1974385) (lf 76974940848136) (lf 1974385) (lf 1974385))) (node (node (lf 5570256915) (lf 3277149) (lf 5570256915) (lf 5570256915)) (node (lf 136351858475176) (lf 116559507521576) (lf 136351858475176) (lf 136351858475176)) (node (lf 9224371956382669815962) (lf 1004400582834143244) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1117027414004498644) (lf 108861046964236) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12550627475) (lf 589891) (lf 12550627475) (lf 12550627475)) (node (lf 11953940559313576148996) (lf 11677368366) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 843811) (lf 12819185706) (lf 843811) (lf 843811)) (node (lf 70926889558125) (lf 114360350015526) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1543577607) (lf 3318163) (lf 134155988795496) (lf 1543577607)) (node (lf 352291) (lf 3490021400) (lf 352291) (lf 352291)) (node (lf 62127843385361) (lf 981901273039798344) (lf 62127843385361) (lf 62127843385361)) (node (lf 7449960523) (lf 1044942872669577284) (lf 7449960523) (lf 7449960523))) (node (node (lf 79174300680324) (lf 3350935) (lf 9003002015344788996178) (lf 79174300680324)) (node (lf 131403384971407) (lf 85766739230748) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704470204565) (lf 9150666047623862812768) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445818464107210014928) (lf 7305676339897124077576) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 29139004497941) (lf 3342691) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227824150620029098) (lf 116553870114860) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12839492372788973043740) (lf 1044940126306500620) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16577650871) (lf 8560172032700990390284) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736280076) (lf 702640710196887568) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217821735768159698950) (lf 9150593962542034059310) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852597349) (lf 1827000) (lf 7852597349) (lf 7852597349)) (node (lf 141304224719085) (lf 114360618450986) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 22541129293831) (lf 3178773) (lf 1062957276547874884) (lf 22541129293831)) (node (lf 100616656707719) (lf 100060390408216) (lf 100616656707719) (lf 100616656707719)) (node (lf 131956429430928) (lf 116562057658446) (lf 131956429430928) (lf 131956429430928)) (node (lf 68727060930605) (lf 1062972120894373958) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13892706443) (lf 3227975) (lf 13892706443) (lf 13892706443)) (node (lf 133053122240658) (lf 113260167282716) (lf 133053122240658) (lf 133053122240658)) (node (lf 135804116066455) (lf 1004396184519131144) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662547) (lf 891813890416492552) (lf 16443662547) (lf 16443662547))) (node (node (lf 116558702747780) (lf 3482023) (lf 116558702747780) (lf 116558702747780)) (node (lf 8389107757) (lf 954865381221548076) (lf 8389107757) (lf 8389107757)) (node (lf 1135030266232471708) (lf 891794096455729172) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141303956283625) (lf 127553281785876) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121508719730837) (lf 1008885487811002384) (lf 121508719730837) (lf 121508719730837)) (node (lf 44535120437257) (lf 138546787188788) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 14967079004) (lf 7449944167) (lf 7449944167)) (node (lf 1056887) (lf 134152364916786) (lf 1056887) (lf 1056887))))) (node (node (node (node (lf 1106053) (lf 2023615) (lf 108864805060676) (lf 1106053)) (node (lf 1319063) (lf 117657408552976) (lf 1319063) (lf 1319063)) (node (lf 44535523139655) (lf 1008906378532159542) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129454227497) (lf 122608164470844) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1812045835) (lf 3309863) (lf 8560181066288524214332) (lf 1812045835)) (node (lf 15637881001) (lf 954876376337989656) (lf 15637881001) (lf 15637881001)) (node (lf 1744981) (lf 136354072559706) (lf 1744981) (lf 1744981)) (node (lf 7449731119) (lf 1062964968028889170) (lf 7449731119) (lf 7449731119))) (node (node (lf 720655664502898824) (lf 3227987) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135802102669463) (lf 95668786282536) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733439179) (lf 1062972116733624328) (lf 121510733439179) (lf 121510733439179)) (node (lf 112434676543674628493180980) (lf 9002956938666584981512) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1261025489527685128) (lf 3359103) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 21475885088) (lf 1008919572671741996) (lf 21475885088) (lf 21475885088)) (node (lf 141302345474257) (lf 1004406082137194534) (lf 141302345474257) (lf 141302345474257)) (node (lf 16980598971) (lf 8117513229723985657876) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 9463472261) (lf 17249050849) (lf 120960238452816) (lf 9463472261)) (node (lf 6509830173) (lf 9298275985030361579536) (lf 6509830173) (lf 6509830173)) (node (lf 8781650092566125297806) (lf 9150512904345811009594) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136904835899561) (lf 1004423675799896124) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7453250302387237781643) (lf 3375413) (lf 8707809066472044118084) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 783712100156801052) (lf 59926403964941) (lf 59926403964941)) (node (lf 134705007206611) (lf 8855401042256591503444) (lf 134705007206611) (lf 134705007206611)) (node (lf 62129722695761) (lf 81372987424776) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013707411) (lf 3375457) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487979) (lf 131952670539816) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555816989) (lf 882782499154460684) (lf 53332555816989) (lf 53332555816989)) (node (lf 8121147479) (lf 120955675049996) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698373275) (lf 1008922871206674467) (lf 14698373275) (lf 14698373275)) (node (lf 116561454579844) (lf 1008901980485648430) (lf 116561454579844) (lf 116561454579844)) (node (lf 1892581) (lf 1004410480452206634) (lf 1892581) (lf 1892581)) (node (lf 68727329235005) (lf 129753513033766) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 4765048839) (lf 3211529) (lf 882808893406216252) (lf 4765048839)) (node (lf 15302197380) (lf 113254932512792) (lf 15302197380) (lf 15302197380)) (node (lf 12396716465226540187664) (lf 1135023662652096584) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16846266603) (lf 1098986074036666436) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171471) (lf 3473729) (lf 9003074078436385194076) (lf 1171471)) (node (lf 1071961176664227982) (lf 1080949679992504348) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 47834326425623) (lf 105013293342740) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153054011731804368) (lf 103363220307976) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 83418980732527781374738436) (lf 3178861) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1548349) (lf 131948911951916) (lf 1548349) (lf 1548349)) (node (lf 123709890977949) (lf 1062972117002059788) (lf 123709890977949) (lf 123709890977949)) (node (lf 70926621122665) (lf 7748380189865518874644) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 121506572230805) (lf 8043483056850111528976) (lf 121506572230805) (lf 121506572230805)) (node (lf 1035945575865442498) (lf 102259413696564) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852564549) (lf 13154115652) (lf 7852564549) (lf 7852564549)) (node (lf 141304224653501) (lf 134151828045866) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 40133852274697) (lf 3375385) (lf 945870283305795664) (lf 40133852274697)) (node (lf 819750800968704134) (lf 589848) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 102158438020456222141603906) (lf 131955220676686) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13429788191944845590572) (lf 945866978798223434) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7600842263877932630150) (lf 3162443) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325524299827) (lf 123155772080156) (lf 64325524299827) (lf 64325524299827)) (node (lf 16711950551) (lf 1004400582565707784) (lf 16711950551) (lf 16711950551)) (node (lf 16846315731) (lf 7305757404690416893960) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838675991) (lf 3277173) (lf 5838675991) (lf 5838675991)) (node (lf 68723570810909) (lf 113254932742188) (lf 68723570810909) (lf 68723570810909)) (node (lf 778327) (lf 936830092729516052) (lf 778327) (lf 778327)) (node (lf 136905641238713) (lf 846777894948012052) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8117414157133615939732) (lf 9664102416) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 58829979639883) (lf 14630469684) (lf 58829979639883) (lf 58829979639883)) (node (lf 6912794663) (lf 15839256684) (lf 6912794663) (lf 6912794663)) (node (lf 1007727) (lf 13557497930) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 1138823) (lf 8658067577) (lf 120959433146436) (lf 1138823)) (node (lf 1269911) (lf 136349106503696) (lf 1269911) (lf 1269911)) (node (lf 100949364644900102929432590) (lf 131953610063926) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129453998121) (lf 108863999959110) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2885902347) (lf 3244331) (lf 8707908141265799938108) (lf 2885902347)) (node (lf 1400875) (lf 1080980466318344216) (lf 1400875) (lf 1400875)) (node (lf 64327135158341) (lf 138553498501216) (lf 64327135158341) (lf 64327135158341)) (node (lf 16175194319) (lf 1044956066809110620) (lf 16175194319) (lf 16175194319))) (node (node (lf 936836693155233928) (lf 3424599) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9076653869361651925158) (lf 954855485616848936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733373595) (lf 666609717040283660) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664576213) (lf 828743704692031500) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3959660571) (lf 3506559) (lf 3959660571) (lf 3959660571)) (node (lf 680003) (lf 1008922871206674476) (lf 680003) (lf 680003)) (node (lf 9445746397716005126304) (lf 1004413778718703654) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 16846250171) (lf 8707908119275567382548) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10000375941) (lf 1157563659344281824) (lf 120960372670546) (lf 10000375941)) (node (lf 270353) (lf 954848888546885656) (lf 270353) (lf 270353)) (node (lf 53331750412361) (lf 14362001480) (lf 53331750412361) (lf 53331750412361)) (node (lf 1117020816129425576) (lf 1004411581708681284) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 9887652990688889487364) (lf 3424567) (lf 8707908145663846449220) (lf 9887652990688889487364)) (node (lf 1351139265865949196) (lf 85766739165212) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 14832804037) (lf 8855446078252865290324) (lf 14832804037) (lf 14832804037)) (node (lf 13577380161132323209296) (lf 7748299118475156291592) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12013756563) (lf 3490145) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648923) (lf 837765192095219756) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057749) (lf 909804096918732812) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712130803) (lf 846777894411141132) (lf 16712130803) (lf 16712130803))) (node (node (lf 18143888187405) (lf 702640708586242064) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 123156980039726) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 1004418177033715754) (lf 1925351) (lf 1925351)) (node (lf 114852675792889672121417788) (lf 7748515307749944885286) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13355786375) (lf 3244301) (lf 1044938479991849020) (lf 13355786375)) (node (lf 30239724216359) (lf 11677319192) (lf 30239724216359) (lf 30239724216359)) (node (lf 123709085573265) (lf 1135024762163740744) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040943787) (lf 936857580520210502) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301723147) (lf 3178821) (lf 5301723147) (lf 5301723147)) (node (lf 63225610018867) (lf 102265050841116) (lf 63225610018867) (lf 63225610018867)) (node (lf 12618104422856248573974) (lf 120959097626716) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255348851) (lf 114358336749576) (lf 8255348851) (lf 8255348851))) (node (node (lf 83418980840616371656237060) (lf 3309933) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8389107771) (lf 12214255660) (lf 8389107771) (lf 8389107771)) (node (lf 139103322218709) (lf 1004393986301149204) (lf 139103322218709) (lf 139103322218709)) (node (lf 1693423836756623464) (lf 12349243412) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 88521223348365) (lf 7822176171160722800656) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486466157489704943750) (lf 1135009369000722484) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908965) (lf 13556768842) (lf 1908965) (lf 1908965)) (node (lf 139104664395965) (lf 8560181056392919564330) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 79791760605864921497911300) (lf 3522841) (lf 990907379091210322) (lf 79791760605864921497911300)) (node (lf 1035927981531652230) (lf 123151745351704) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 102158438020456222074355730) (lf 119860995244116) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135039063399416036) (lf 1062960569982378058) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 18143082815497) (lf 3293515) (lf 18143082815497) (lf 18143082815497)) (node (lf 11363716799950764785684) (lf 7896134290838605381660) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 136354475983060) (lf 1004410478170505224) (lf 136354475983060) (lf 136354475983060)) (node (lf 2007157) (lf 7305793433487435923464) (lf 2007157) (lf 2007157))) (node (node (lf 12282159251) (lf 3424633) (lf 12282159251) (lf 12282159251)) (node (lf 16912982202) (lf 123151745351724) (lf 16912982202) (lf 16912982202)) (node (lf 1827031) (lf 990873288258060308) (lf 1827031) (lf 1827031)) (node (lf 17249018041) (lf 990893083024130068) (lf 17249018041) (lf 17249018041))) (node (node (lf 270363) (lf 819734301850910736) (lf 270363) (lf 270363)) (node (lf 12175256455500754599946) (lf 16912449588) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15638257831) (lf 16375513183) (lf 15638257831) (lf 15638257831)) (node (lf 14093889000144529899614) (lf 15570763880) (lf 14093889000144529899614) (lf 14093889000144529899614)))))) (node (node (node (node (node (lf 155653) (lf 2105535) (lf 111063291478076) (lf 155653)) (node (lf 221199) (lf 954842291477479440) (lf 221199) (lf 221199)) (node (lf 120410416439435) (lf 1135023662652096564) (lf 120410416439435) (lf 120410416439435)) (node (lf 15503777959) (lf 1004411580500721714) (lf 15503777959) (lf 15503777959))) (node (node (lf 756683911430455428) (lf 3522845) (lf 7305793462074738245692) (lf 756683911430455428)) (node (lf 12416524455) (lf 14227767320) (lf 12416524455) (lf 12416524455)) (node (lf 133605361377491) (lf 119861129461846) (lf 133605361377491) (lf 133605361377491)) (node (lf 138554573168868) (lf 990906273606893648) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 79724190736521) (lf 3178833) (lf 79724190736521) (lf 79724190736521)) (node (lf 1396180759362289686) (lf 819747494782402600) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 51133398278219) (lf 936823495659749384) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727597867093) (lf 8707745983091911983112) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 963870385950048390) (lf 3219847) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564859) (lf 14227767340) (lf 1564859) (lf 1564859)) (node (lf 70925010313249) (lf 1098983322371915796) (lf 70925010313249) (lf 70925010313249)) (node (lf 8389615723) (lf 7748515297854340235284) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1089541) (lf 8658034785) (lf 127556637229126) (lf 1089541)) (node (lf 1564815) (lf 9298113855443775946768) (lf 1564815) (lf 1564815)) (node (lf 114912858267791) (lf 954865381221662778) (lf 114912858267791) (lf 114912858267791)) (node (lf 108807751488355205487591464) (lf 120958627864668) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 11476770955) (lf 3440943) (lf 8707755023276515573828) (lf 11476770955)) (node (lf 102266259726474) (lf 1080983764853276696) (lf 102266259726474) (lf 102266259726474)) (node (lf 64327672045589) (lf 8265096221399022469198) (lf 64327672045589) (lf 64327672045589)) (node (lf 16040911023) (lf 1099005865245966440) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422724115) (lf 3539291) (lf 3422724115) (lf 3422724115)) (node (lf 12416630952) (lf 954855485617012776) (lf 12416630952) (lf 12416630952)) (node (lf 8191345281055680184474) (lf 12818939916) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9298276040563618513108) (lf 12349177868) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10537361547) (lf 113254932578339) (lf 10537361547) (lf 10537361547)) (node (lf 1613893) (lf 1135030259721961516) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 1044957720237375526) (lf 876647) (lf 876647)) (node (lf 68727732084829) (lf 103365233573926) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 1613957) (lf 3227907) (lf 129757136912476) (lf 1613957)) (node (lf 15100813457) (lf 11274616856) (lf 15100813457) (lf 15100813457)) (node (lf 62127843434513) (lf 16912449608) (lf 62127843434513) (lf 62127843434513)) (node (lf 8255283307) (lf 1004418178778546244) (lf 8255283307) (lf 8255283307))) (node (node (lf 86321394720901) (lf 3391803) (lf 9003074068540780544074) (lf 86321394720901)) (node (lf 1360147563759845390) (lf 1116978477548273692) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 16443416725) (lf 9150593986731289870426) (lf 16443416725) (lf 16443416725)) (node (lf 132507057856721) (lf 91268592222216) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 15944596496403) (lf 3228003) (lf 15944596496403) (lf 15944596496403)) (node (lf 138001260109979) (lf 102258474123308) (lf 138001260109979) (lf 138001260109979)) (node (lf 12839366271999406669852) (lf 1004418175020449804) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16577880247) (lf 990893082487259148) (lf 16577880247) (lf 16577880247))) (node (node (lf 51131384569869) (lf 963849490866044944) (lf 51131384569869) (lf 51131384569869)) (node (lf 98530627489893313900199942) (lf 8265069182209072152622) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1089999768121016514) (lf 1099000916034355242) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 139105067180253) (lf 103365502009386) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13356032135) (lf 3457297) (lf 945863686236028996) (lf 13356032135)) (node (lf 100617059377319) (lf 116553870114840) (lf 100617059377319) (lf 100617059377319)) (node (lf 131955422773392) (lf 1135030259721961544) (lf 131955422773392) (lf 131955422773392)) (node (lf 1941613) (lf 1004423676470984774) (lf 1941613) (lf 1941613))) (node (node (lf 11745239183) (lf 3342661) (lf 11745239183) (lf 11745239183)) (node (lf 133602945163411) (lf 954848888547246108) (lf 133602945163411) (lf 133602945163411)) (node (lf 14430036119) (lf 666607518017028104) (lf 14430036119) (lf 14430036119)) (node (lf 7718199347) (lf 134149546344456) (lf 7718199347) (lf 7718199347))) (node (node (lf 116558702747794) (lf 3408241) (lf 116558702747794) (lf 116558702747794)) (node (lf 4094074909) (lf 102259413696556) (lf 4094074909) (lf 4094074909)) (node (lf 1008927827197329564) (lf 1004406080929234964) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16712130793) (lf 114359142055956) (lf 16712130793) (lf 16712130793))) (node (node (lf 121508719763613) (lf 9664036880) (lf 121508719763613) (lf 121508719763613)) (node (lf 44535120453641) (lf 119852807815220) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007269) (lf 14966997074) (lf 2007269) (lf 2007269)) (node (lf 9445872513899808129212) (lf 114361155321906) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 155659) (lf 2056383) (lf 127555966140476) (lf 155659)) (node (lf 778255) (lf 1134986279256653840) (lf 778255) (lf 778255)) (node (lf 1053962173196812426) (lf 12214403126) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129454243881) (lf 1062972119552196658) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 92368641532036) (lf 3522847) (lf 8707746011679214305340) (lf 92368641532036)) (node (lf 128105521160359) (lf 16107044888) (lf 128105521160359) (lf 128105521160359)) (node (lf 8929188018558074372242) (lf 138552827412566) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584211023) (lf 990907373118521426) (lf 7584211023) (lf 7584211023))) (node (node (lf 114908697043081) (lf 3293521) (lf 114908697043081) (lf 114908697043081)) (node (lf 135802102669491) (lf 1008898681950535720) (lf 135802102669491) (lf 135802102669491)) (node (lf 67626072694811) (lf 990866691188293640) (lf 67626072694811) (lf 67626072694811)) (node (lf 112434676557187077582389332) (lf 8707754990291166740488) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10330320810210796666888) (lf 3441021) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 21475885116) (lf 16107044908) (lf 21475885116) (lf 21475885116)) (node (lf 15101305041) (lf 14966636582) (lf 15101305041) (lf 15101305041)) (node (lf 16980599027) (lf 9002893894868871446548) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1409392645) (lf 1056865) (lf 129755928952906) (lf 1409392645)) (node (lf 2214830105) (lf 8265123208911926280208) (lf 2214830105) (lf 2214830105)) (node (lf 131405532684431) (lf 116560715481146) (lf 131405532684431) (lf 131405532684431)) (node (lf 136904835915945) (lf 134155385372788) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476885643) (lf 3195187) (lf 9002947964452679057476) (lf 11476885643)) (node (lf 1053944579064422538) (lf 1135043453861691416) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14295916741) (lf 9298167932724164952142) (lf 14295916741) (lf 14295916741)) (node (lf 62129856946281) (lf 7231754255613330292744) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5570453523) (lf 3293533) (lf 5570453523) (lf 5570453523)) (node (lf 136351858475176) (lf 117659019165736) (lf 136351858475176) (lf 136351858475176)) (node (lf 1810525) (lf 105015709630476) (lf 1810525) (lf 1810525)) (node (lf 1135041812513980628) (lf 111060070252556) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14698111123) (lf 14631329882) (lf 14698111123) (lf 14698111123)) (node (lf 97926681115941660810297348) (lf 11677532206) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942187) (lf 14966669354) (lf 942187) (lf 942187)) (node (lf 70926889558109) (lf 115459861659686) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 2617319431) (lf 3326211) (lf 134156257230956) (lf 2617319431)) (node (lf 417827) (lf 102258474057752) (lf 417827) (lf 417827)) (node (lf 62128917192721) (lf 1008922871206674504) (lf 62128917192721) (lf 62128917192721)) (node (lf 8255266891) (lf 1062957277017636932) (lf 8255266891) (lf 8255266891))) (node (node (lf 85771571798154) (lf 3375425) (lf 9003056058540317540434) (lf 85771571798154)) (node (lf 855780147877691534) (lf 10469408796) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002017000365523092) (lf 9298276037806919712880) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153054011731837160) (lf 8560054936911655288840) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 46731190542357) (lf 3178857) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150620029082) (lf 117653515960364) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492374438441811996) (lf 1044912086343999500) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9150697582724241866934) (lf 8560181039900245147660) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127663781805736230924) (lf 702640711539064848) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127008023109831) (lf 12214255668) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047258181) (lf 12819333180) (lf 7047258181) (lf 7047258181)) (node (lf 141304224719069) (lf 120957688315946) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 22541666164743) (lf 3277077) (lf 1098986073566904388) (lf 22541666164743)) (node (lf 127005875314855) (lf 12214255640) (lf 127005875314855) (lf 127005875314855)) (node (lf 1728595) (lf 117661569302606) (lf 1728595) (lf 1728595)) (node (lf 13429788193594314408036) (lf 1099000917913403462) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11745222791) (lf 3260743) (lf 11745222791) (lf 11745222791)) (node (lf 133053390676114) (lf 116558702215196) (lf 133053390676114) (lf 133053390676114)) (node (lf 9076798001593970114710) (lf 12818907144) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662515) (lf 936849886690279432) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 3506545) (lf 1237015) (lf 1237015)) (node (lf 8389107741) (lf 1008908577555300396) (lf 8389107741) (lf 8389107741)) (node (lf 1826911) (lf 1004411578487455764) (lf 1826911) (lf 1826911)) (node (lf 17249018101) (lf 129752305074196) (lf 17249018101) (lf 17249018101))) (node (node (lf 121508719730829) (lf 1080943082922672144) (lf 121508719730829) (lf 121508719730829)) (node (lf 57729259970569) (lf 13825065012) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986815079) (lf 15570821224) (lf 7986815079) (lf 7986815079)) (node (lf 1056879) (lf 12617973820) (lf 1056879) (lf 1056879))))) (node (node (node (node (lf 1138821) (lf 1958111) (lf 111063828348996) (lf 1138821)) (node (lf 1319055) (lf 119856431841296) (lf 1319055) (lf 1319055)) (node (lf 61028197556295) (lf 1135007169977581622) (lf 61028197556295) (lf 61028197556295)) (node (lf 66527500738633) (lf 107764488331332) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 2885787659) (lf 3326247) (lf 8560226102284798001212) (lf 2885787659)) (node (lf 15637749897) (lf 1135020364117164056) (lf 15637749897) (lf 15637749897)) (node (lf 51132995625029) (lf 138553095848026) (lf 51132995625029) (lf 51132995625029)) (node (lf 110620845065368920025317422) (lf 1062972121699680338) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7674566190327676371080) (lf 3277139) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 100617327796375) (lf 819747494782468136) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139091) (lf 1098983321566609416) (lf 138003542139091) (lf 138003542139091)) (node (lf 112434676557187076642734132) (lf 9003001974662858768392) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1261025489527668744) (lf 3383707) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 565315) (lf 1080977167783411756) (lf 565315) (lf 565315)) (node (lf 17248821457) (lf 882796792805621798) (lf 17248821457) (lf 17248821457)) (node (lf 16846315739) (lf 8560235087493820203028) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 10000343173) (lf 17249018097) (lf 127557308317776) (lf 10000343173)) (node (lf 2214797329) (lf 85764859985944) (lf 2214797329) (lf 2214797329)) (node (lf 8781650092566125265038) (lf 9150593969139103825978) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136905372803241) (lf 1062972120223285308) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1155085) (lf 3391797) (lf 9002956971651933814852) (lf 1155085)) (node (lf 59927477723149) (lf 85765396987932) (lf 59927477723149) (lf 59927477723149)) (node (lf 121510330785941) (lf 8265123246295321624660) (lf 121510330785941) (lf 121510330785941)) (node (lf 70926084186193) (lf 828743704423596040) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 14161191059) (lf 3408225) (lf 14161191059) (lf 14161191059)) (node (lf 11585104750433446281242) (lf 136350717116456) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 68725718605909) (lf 1004410478438940684) (lf 68725718605909) (lf 68725718605909)) (node (lf 8121147447) (lf 127552744914956) (lf 8121147447) (lf 8121147447))) (node (node (lf 1286173) (lf 1008922871206674499) (lf 1286173) (lf 1286173)) (node (lf 125357547602052) (lf 1116988373153153070) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925349) (lf 1004411579963850794) (lf 1925349) (lf 1925349)) (node (lf 68726792364093) (lf 134151559610406) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 9597689991) (lf 3293449) (lf 891816092660973628) (lf 9597689991)) (node (lf 15302197380) (lf 116553870049304) (lf 15302197380) (lf 15302197380)) (node (lf 12396716473473078771728) (lf 981902372551442504) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 15906726091) (lf 1099000917779185732) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140973579) (lf 3506497) (lf 9003074085033454960744) (lf 1140973579)) (node (lf 8781505959233624260750) (lf 1134992876326256668) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104422856248672326) (lf 12819300447) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1153054011597586640) (lf 107761266884616) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 83418980840616371656237074) (lf 3195245) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 4094124085) (lf 138546787024940) (lf 4094124085) (lf 4094124085)) (node (lf 139103053766869) (lf 1098983321835044876) (lf 139103053766869) (lf 139103053766869)) (node (lf 13872528070710259515496) (lf 9002758786880050085908) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 103914386186381) (lf 756683905188560912) (lf 103914386186381) (lf 103914386186381)) (node (lf 963883583311200390) (lf 12482723892) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906709733) (lf 14966882372) (lf 15906709733) (lf 15906709733)) (node (lf 141304224522429) (lf 846777896424407082) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 40134926016521) (lf 3408153) (lf 1044949475108126800) (lf 40134926016521)) (node (lf 1035927981531660455) (lf 116553870278680) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 102157552558725185994768402) (lf 136353267253326) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13429788193594314358828) (lf 1004418179181199434) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1187857) (lf 3195211) (lf 1187857) (lf 1187857)) (node (lf 64324987412501) (lf 131951865233436) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711950549) (lf 122607895642120) (lf 16711950549) (lf 16711950549)) (node (lf 16846315699) (lf 7674692286165279014920) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691175955) (lf 3309941) (lf 3691175955) (lf 3691175955)) (node (lf 68723570745373) (lf 116553870278700) (lf 68723570745373) (lf 68723570745373)) (node (lf 778319) (lf 1004417076045676564) (lf 778319) (lf 778319)) (node (lf 16712114361) (lf 882806691967041556) (lf 16712114361) (lf 16712114361))) (node (node (lf 8117414157133615939724) (lf 954842291477315600) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 50033081278475) (lf 15033172020) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040927463) (lf 15838576735) (lf 16040927463) (lf 16040927463)) (node (lf 1007711) (lf 13960151120) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 1204359) (lf 8658067569) (lf 127556503011396) (lf 1204359)) (node (lf 1269903) (lf 138548129792016) (lf 1269903) (lf 1269903)) (node (lf 114912858300615) (lf 8265096208204882935862) (lf 114912858300615) (lf 114912858300615)) (node (lf 66527500509225) (lf 122608835559494) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5033385995) (lf 3309867) (lf 7674737355146901635140) (lf 5033385995)) (node (lf 32438747504683) (lf 1135023662652096536) (lf 32438747504683) (lf 32438747504683)) (node (lf 46734814781461) (lf 136355548954736) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194287) (lf 1062970465587028060) (lf 16175194287) (lf 16175194287))) (node (node (lf 936836693155217544) (lf 3490135) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 9076653869361651925142) (lf 981877083783725096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407855819) (lf 1004384090159480844) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104933028069) (lf 8117234002149041668108) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 6107144219) (lf 3539327) (lf 6107144219) (lf 6107144219)) (node (lf 1614019) (lf 1080980466318344236) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 1004417077253636134) (lf 843877) (lf 843877)) (node (lf 16846119099) (lf 9003056024455457079316) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1155205) (lf 3162371) (lf 127557442535506) (lf 1155205)) (node (lf 6509830161) (lf 1008892084880637976) (lf 6509830161) (lf 6509830161)) (node (lf 62127843434569) (lf 14630469704) (lf 62127843434569) (lf 62127843434569)) (node (lf 1117024664621465768) (lf 909834883244310596) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 9887652997286160605194) (lf 3473719) (lf 9003056050843736145988) (lf 9887652997286160605194)) (node (lf 1433647) (lf 10469343260) (lf 1433647) (lf 1433647)) (node (lf 16443482325) (lf 9298239993616737894484) (lf 16443482325) (lf 16443482325)) (node (lf 132507192107241) (lf 8117233999950018412552) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161240211) (lf 3514795) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393267) (lf 95662343831596) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555767837) (lf 1004413776973873164) (lf 53332555767837) (lf 53332555767837)) (node (lf 16712130791) (lf 882806691430170636) (lf 16712130791) (lf 16712130791))) (node (node (lf 51129505521677) (lf 79167790186512) (lf 51129505521677) (lf 51129505521677)) (node (lf 47834058006599) (lf 131953073193006) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990887) (lf 1004423674591936554) (lf 1990887) (lf 1990887)) (node (lf 114852675792886373586534460) (lf 9002893904764476096550) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 11208351879) (lf 3293453) (lf 1062952878501363772) (lf 11208351879)) (node (lf 56628540137479) (lf 954858784151683096) (lf 56628540137479) (lf 56628540137479)) (node (lf 132505178595473) (lf 1008926169741606984) (lf 132505178595473) (lf 132505178595473)) (node (lf 16846250187) (lf 1004417079401119814) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301723143) (lf 3195205) (lf 5301723143) (lf 5301723143)) (node (lf 92487031301390908245950482) (lf 8264979100320919928860) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430134471) (lf 127556167467103) (lf 14430134471) (lf 14430134471)) (node (lf 7852679251) (lf 115457848393736) (lf 7852679251) (lf 7852679251))) (node (node (lf 117108525670547) (lf 3342701) (lf 117108525670547) (lf 117108525670547)) (node (lf 33539064504349) (lf 927841584031383596) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890928797) (lf 9932890132) (lf 123709890928797) (lf 123709890928797)) (node (lf 1693423836756607080) (lf 103364025614356) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 103914654638229) (lf 9297915697060171284496) (lf 103914654638229) (lf 103914654638229)) (node (lf 44535120453701) (lf 589876) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 14966931530) (lf 16443613413) (lf 16443613413)) (node (lf 139104127525053) (lf 12349489202) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 79791760605869319544422404) (lf 3375389) (lf 1098993770148298834) (lf 79791760605869319544422404)) (node (lf 1384489) (lf 131948912115736) (lf 1384489) (lf 1384489)) (node (lf 120410953392339) (lf 123159530176596) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135039063399416036) (lf 1062972121162809418) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 44531361882121) (lf 3359055) (lf 44531361882121) (lf 44531361882121)) (node (lf 1387172460931489812) (lf 8265096193911231774748) (lf 1387172460931489812) (lf 1387172460931489812)) (node (lf 16644751572) (lf 891787499385962504) (lf 16644751572) (lf 16644751572)) (node (lf 68727597867123) (lf 7674728314962298044424) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14429642899) (lf 3449251) (lf 14429642899) (lf 14429642899)) (node (lf 138551150198940) (lf 131948912115756) (lf 138551150198940) (lf 138551150198940)) (node (lf 1827023) (lf 1004423673115541524) (lf 1827023) (lf 1827023)) (node (lf 16712016057) (lf 1098979474081218580) (lf 16712016057) (lf 16712016057))) (node (node (lf 270359) (lf 9297978747454954586128) (lf 270359) (lf 270359)) (node (lf 12175328513094792527882) (lf 1008919572671742004) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911047) (lf 16376389748) (lf 16040911047) (lf 16040911047)) (node (lf 2105595) (lf 15839199340) (lf 2105595) (lf 2105595)))))) (node (node (node (node (node (lf 286725) (lf 2056439) (lf 114361826410556) (lf 286725)) (node (lf 778267) (lf 963849490866438160) (lf 778267) (lf 778267)) (node (lf 1053962173398212802) (lf 1008926169741606964) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9076870068535266164902) (lf 936846585403932722) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 79174032212100) (lf 3359007) (lf 7674728343549600366652) (lf 79174032212100)) (node (lf 11342766217) (lf 14362001432) (lf 11342766217) (lf 11342766217)) (node (lf 120410953375891) (lf 123159664394326) (lf 120410953375891) (lf 120410953375891)) (node (lf 1957999) (lf 1044949469739343952) (lf 1957999) (lf 1957999))) (node (node (lf 114908697059469) (lf 3211601) (lf 114908697059469) (lf 114908697059469)) (node (lf 1396180759362191382) (lf 92363808931880) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 51133398278171) (lf 1004417075240370184) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727597867061) (lf 9002893888271801679880) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13745439023113) (lf 3375485) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564855) (lf 14362001452) (lf 1564855) (lf 1564855)) (node (lf 12987084341976450695200) (lf 1099000914557960212) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8389615707) (lf 8117450179329202356244) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 872488965) (lf 1056889) (lf 129755660517446) (lf 872488965)) (node (lf 1826959) (lf 8043744265628499492880) (lf 1826959) (lf 1826959)) (node (lf 131405532717255) (lf 1008908577555415098) (lf 131405532717255) (lf 131405532717255)) (node (lf 108807751488355205353373736) (lf 127555697705055) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 13624254603) (lf 3506479) (lf 9002902928456405270596) (lf 13624254603)) (node (lf 128655344124075) (lf 1117015860944044056) (lf 128655344124075) (lf 128655344124075)) (node (lf 64327135043605) (lf 8265105228598277226574) (lf 64327135043605) (lf 64327135043605)) (node (lf 16040714415) (lf 1099008064269221996) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570207763) (lf 3178845) (lf 5570207763) (lf 5570207763)) (node (lf 136351858475176) (lf 1008898681950765096) (lf 136351858475176) (lf 136351858475176)) (node (lf 9224371956933029675162) (lf 9396019212) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1135043461982863588) (lf 103363488743436) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12550643867) (lf 117653515960355) (lf 12550643867) (lf 12550643867)) (node (lf 11953940565910847266882) (lf 1135043453861691436) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 942183) (lf 1062972118746890278) (lf 942183) (lf 942183)) (node (lf 68727732019293) (lf 107763280150566) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1105927) (lf 3285391) (lf 134155183489116) (lf 1105927)) (node (lf 123156108116112) (lf 954855485616750616) (lf 123156108116112) (lf 123156108116112)) (node (lf 62128917192777) (lf 954876376337989704) (lf 62128917192777) (lf 62128917192777)) (node (lf 7315742795) (lf 990899676537126980) (lf 7315742795) (lf 7315742795))) (node (node (lf 702640716170477700) (lf 3440955) (lf 8707809073069113884752) (lf 702640716170477700)) (node (lf 96218744414351) (lf 1134992876326191132) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206597) (lf 9150666044325327929434) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419347153) (lf 93467615510536) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 29138736029715) (lf 3260771) (lf 29138736029715) (lf 29138736029715)) (node (lf 138001260044443) (lf 4832264236) (lf 138001260044443) (lf 138001260044443)) (node (lf 105181121531399715726983196) (lf 990868890211549196) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16577781975) (lf 1098979473544347660) (lf 16577781975) (lf 16577781975))) (node (node (lf 85835946946058649289785356) (lf 1008885487810838544) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 98531217785703672605851654) (lf 9150512897748741242926) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 12819251250) (lf 1876069) (lf 1876069)) (node (lf 139105067180221) (lf 107763548586026) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 7305658333200028598407) (lf 3490065) (lf 990899682509815876) (lf 7305658333200028598407)) (node (lf 96218610196615) (lf 131948911951896) (lf 96218610196615) (lf 96218610196615)) (node (lf 1080987069898670224) (lf 1117024657037197384) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 68727060930667) (lf 1044943972181205062) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13892722831) (lf 3162439) (lf 13892722831) (lf 13892722831)) (node (lf 102266796662930) (lf 1008892084880998428) (lf 102266796662930) (lf 102266796662930)) (node (lf 16577650839) (lf 1004384089891045384) (lf 16577650839) (lf 16577650839)) (node (lf 16577896691) (lf 846777894142705672) (lf 16577896691) (lf 16577896691))) (node (node (lf 116558232961156) (lf 3441009) (lf 116558232961156) (lf 116558232961156)) (node (lf 8389107765) (lf 12482723884) (lf 8389107765) (lf 8389107765)) (node (lf 9298167940976811344028) (lf 882786897200971796) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 136905775456441) (lf 115458653700116) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 103914386137229) (lf 927820693310373904) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729259986953) (lf 123151745351732) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876165) (lf 14765514844) (lf 1876165) (lf 1876165)) (node (lf 9335178535360133824700) (lf 127555295051826) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 286739) (lf 2023663) (lf 129754989428796) (lf 286739)) (node (lf 10551960966120767406094) (lf 113259361976336) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 8634058124478159274122) (lf 954863182198407222) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66527500755017) (lf 1099000916571226162) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1138699) (lf 3162407) (lf 9002893916859104002108) (lf 1138699)) (node (lf 128104447402121) (lf 16643981336) (lf 128104447402121) (lf 128104447402121)) (node (lf 8929206032956583854226) (lf 123159932829786) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7584210991) (lf 1004423677276291154) (lf 7584210991) (lf 7584210991))) (node (node (lf 114909770817677) (lf 3162451) (lf 114909770817677) (lf 114909770817677)) (node (lf 101717107859607) (lf 1116985074618040360) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 1044909887320743944) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 112434676557187077582258228) (lf 8560226073697495678984) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1261025489527685140) (lf 3506557) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 175930450870304) (lf 16643981356) (lf 175930450870304) (lf 175930450870304)) (node (lf 17248821469) (lf 1004400584578973734) (lf 17248821469) (lf 17248821469)) (node (lf 16980599019) (lf 8117504222524730900500) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630618117) (lf 17249050873) (lf 134153975529546) (lf 4630618117)) (node (lf 2214830097) (lf 9150593946049359642640) (lf 2214830097) (lf 2214830097)) (node (lf 8781650092566125297862) (lf 123157785346106) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905372803301) (lf 1004411581171810364) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624369291) (lf 3309875) (lf 8117513256112264724548) (lf 13624369291)) (node (lf 33538124898317) (lf 756690502258327580) (lf 33538124898317) (lf 33538124898317)) (node (lf 16443416787) (lf 8043744303011894837332) (lf 16443416787) (lf 16443416787)) (node (lf 62129856946257) (lf 7305541231908302716936) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10134659219) (lf 3342685) (lf 10134659219) (lf 10134659219)) (node (lf 16644513960) (lf 119858042454056) (lf 16644513960) (lf 16644513960)) (node (lf 53332555817045) (lf 122607895674892) (lf 53332555817045) (lf 53332555817045)) (node (lf 1135043461982748884) (lf 114358605185036) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 12550627467) (lf 16912449571) (lf 12550627467) (lf 12550627467)) (node (lf 11953940565910645915652) (lf 927837185985019950) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 876579) (lf 122607895920682) (lf 876579) (lf 876579)) (node (lf 68727329366109) (lf 120957419880486) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 846777896961278002) (lf 4764803079)) (node (lf 1376388) (lf 4832198680) (lf 1376388) (lf 1376388)) (node (lf 12396716473473078771784) (lf 1080980466318344264) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7181262891) (lf 1062957271447494724) (lf 7181262891) (lf 7181262891))) (node (node (lf 85771370446980) (lf 3408193) (lf 9003074072938827055186) (lf 85771370446980)) (node (lf 1071961176664260774) (lf 954848888547082268) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 105012488036360) (lf 1761367) (lf 1761367)) (node (lf 1085498367919587536) (lf 97865662087176) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 46732801155093) (lf 3211625) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227824150619963546) (lf 119852807651372) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890978005) (lf 1044957718492545036) (lf 123709890978005) (lf 123709890978005)) (node (lf 2039929) (lf 91269397528596) (lf 2039929) (lf 2039929))) (node (node (lf 86322065875085) (lf 85771570872336) (lf 86322065875085) (lf 86322065875085)) (node (lf 118211393151111) (lf 954863182198259764) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852630117) (lf 14966816828) (lf 7852630117) (lf 7852630117)) (node (lf 141304224719037) (lf 127554758180906) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 40133852209157) (lf 3293461) (lf 936857586492899398) (lf 40133852209157)) (node (lf 127004935774343) (lf 1135007169977434136) (lf 127004935774343) (lf 127004935774343)) (node (lf 50033618231379) (lf 119860592590926) (lf 50033618231379) (lf 50033618231379)) (node (lf 13429734148749317144620) (lf 936859779543466058) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13892706439) (lf 3293511) (lf 13892706439) (lf 13892706439)) (node (lf 1089973376620322962) (lf 117658213859356) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 15101255893) (lf 9127583752) (lf 15101255893) (lf 15101255893)) (node (lf 16577880275) (lf 1044936277747367944) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677910023) (lf 3539313) (lf 1677910023) (lf 1677910023)) (node (lf 33538661785629) (lf 1116994970222805036) (lf 33538661785629) (lf 33538661785629)) (node (lf 794719) (lf 909808494965243924) (lf 794719) (lf 794719)) (node (lf 141303956283577) (lf 134150351650836) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6936696433977169445004) (lf 95667175669776) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57729796874249) (lf 14227767348) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274567) (lf 15570108511) (lf 7047274567) (lf 7047274567)) (node (lf 1056863) (lf 13154844740) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 1204357) (lf 1958079) (lf 114362363281476) (lf 1204357)) (node (lf 1564833) (lf 123154966773776) (lf 1564833) (lf 1564833)) (node (lf 43435743043599) (lf 117659958689846) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528037642313) (lf 122608701341764) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5033271307) (lf 3424553) (lf 9002947960054632546364) (lf 5033271307)) (node (lf 128105521160329) (lf 981901273039798296) (lf 128105521160329) (lf 128105521160329)) (node (lf 64327672045651) (lf 131956428636256) (lf 64327672045651) (lf 64327672045651)) (node (lf 16175194347) (lf 1098993770618060882) (lf 16175194347) (lf 16175194347))) (node (node (lf 936828446616682632) (lf 3490133) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 135801968418983) (lf 92363808997416) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733439131) (lf 1099000913752653832) (lf 121510733439131) (lf 121510733439131)) (node (lf 139104933028083) (lf 8707908112678497615880) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269787) (lf 3408255) (lf 1269787) (lf 1269787)) (node (lf 581699) (lf 1117005965339246636) (lf 581699) (lf 581699)) (node (lf 15101206689) (lf 1004410480183771174) (lf 15101206689) (lf 15101206689)) (node (lf 16846315707) (lf 9002956945263654748180) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1122437) (lf 17249018081) (lf 129756331606096) (lf 1122437)) (node (lf 270361) (lf 85766739034136) (lf 270361) (lf 270361)) (node (lf 8781650092016033906830) (lf 13825065032) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1117024664621465828) (lf 1099000917242314812) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 24740957921293) (lf 3424565) (lf 8560280149878373056580) (lf 24740957921293)) (node (lf 1351112876580225036) (lf 819740897712635932) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 117112149942421) (lf 8855419056655101018196) (lf 117112149942421) (lf 117112149942421)) (node (lf 13577380161132323242088) (lf 7231790284410349322248) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12013723795) (lf 3440993) (lf 12013723795) (lf 12013723795)) (node (lf 11585104750433446215706) (lf 138549740404776) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 51133398294557) (lf 891789698409218060) (lf 51133398294557) (lf 51133398294557)) (node (lf 7986798647) (lf 129751768203276) (lf 7986798647) (lf 7986798647))) (node (node (lf 15944730714125) (lf 1080983764853276707) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276495052932) (lf 113261375242286) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990885) (lf 1004413778987139114) (lf 1990885) (lf 1990885)) (node (lf 114852675792889672658419772) (lf 846777896155971622) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 10134560903) (lf 3326217) (lf 936852088934760508) (lf 10134560903)) (node (lf 1867908) (lf 123151745122328) (lf 1867908) (lf 1867908)) (node (lf 12396716473473078722576) (lf 1008923970718318664) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 15906726059) (lf 909835982755938374) (lf 15906726059) (lf 15906726059))) (node (node (lf 3154255887) (lf 3522881) (lf 3154255887) (lf 3154255887)) (node (lf 1466419) (lf 100066027552796) (lf 1466419) (lf 1466419)) (node (lf 12617996332616565440534) (lf 107764958093380) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1990771) (lf 108860778528776) (lf 1990771) (lf 1990771))) (node (node (lf 83418980840614172431630340) (lf 3244397) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4094124077) (lf 837769590141796396) (lf 4094124077) (lf 4094124077)) (node (lf 121510733455517) (lf 1099000914021089292) (lf 121510733455517) (lf 121510733455517)) (node (lf 1693423836756623476) (lf 93468420816916) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 121506572230797) (lf 756683905725431824) (lf 121506572230797) (lf 121506572230797)) (node (lf 1035941177349128326) (lf 954865381221548084) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16443580645) (lf 13288333382) (lf 16443580645) (lf 16443580645)) (node (lf 139104664527069) (lf 7305793452179133595690) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 40134926082057) (lf 3424537) (lf 1062963873617641552) (lf 40134926082057)) (node (lf 1035923583082487942) (lf 117653516124184) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 102158438002440724053245970) (lf 138552290541646) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104396091627) (lf 990902975072010314) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9346855575561) (lf 3244363) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325524299797) (lf 136349911810076) (lf 64325524299797) (lf 64325524299797)) (node (lf 136354475983060) (lf 1004406080123928584) (lf 136354475983060) (lf 136354475983060)) (node (lf 16309182643) (lf 8560136001704948105224) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838659603) (lf 3252619) (lf 5838659603) (lf 5838659603)) (node (lf 139100906021021) (lf 117653516124204) (lf 139100906021021) (lf 139100906021021)) (node (lf 1843423) (lf 945837291984273428) (lf 1843423) (lf 1843423)) (node (lf 17249018089) (lf 936849887495585812) (lf 17249018089) (lf 17249018089))) (node (node (lf 8117414155484147122316) (lf 1080943082922737680) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 58829979607051) (lf 16107044916) (lf 58829979607051) (lf 58829979607051)) (node (lf 16577798375) (lf 15839518828) (lf 16577798375) (lf 16577798375)) (node (lf 974959) (lf 14094368850) (lf 974959) (lf 974959))))) (node (node (node (node (lf 1204363) (lf 8658067553) (lf 129755526299716) (lf 1204363)) (node (lf 1564827) (lf 7896161305839299887120) (lf 1564827) (lf 1564827)) (node (lf 131405666967755) (lf 8265123229802647207990) (lf 131405666967755) (lf 131405666967755)) (node (lf 108807751488355205487820872) (lf 114362028589136) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 5033517067) (lf 3391789) (lf 7748524331441874059332) (lf 5033517067)) (node (lf 90068884478223274941366282) (lf 981902372551442456) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327135158293) (lf 138554572243056) (lf 64327135158293) (lf 64327135158293)) (node (lf 16040943823) (lf 1062972122370768988) (lf 16040943823) (lf 16040943823))) (node (node (lf 1204243) (lf 3539287) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 100066832859176) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 747674510333100044) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104933028053) (lf 91268860657676) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 6107127819) (lf 3490021411) (lf 6107127819) (lf 6107127819)) (node (lf 1630403) (lf 1008923970718318636) (lf 1630403) (lf 1630403)) (node (lf 876645) (lf 1004418176765280294) (lf 876645) (lf 876645)) (node (lf 9298289549712696230074) (lf 93469628776486) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 129756465823826) (lf 13221601413)) (node (lf 794657) (lf 1080949679992307736) (lf 794657) (lf 794657)) (node (lf 44535523123217) (lf 15033172040) (lf 44535523123217) (lf 44535523123217)) (node (lf 1117024664621449384) (lf 1004413780731969604) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 9887652997285959254020) (lf 3506487) (lf 9003074065242245660740) (lf 9887652997285959254020)) (node (lf 61026049777679) (lf 927827290380140572) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832803989) (lf 8265123247394833252438) (lf 14832803989) (lf 14832803989)) (node (lf 132507192107217) (lf 8559955857719852957704) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14161436819) (lf 3539297) (lf 14161436819) (lf 14161436819)) (node (lf 103916399583387) (lf 11677319212) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057693) (lf 936825694683004940) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712130775) (lf 891813890684928012) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537050976269) (lf 79168327057424) (lf 33537050976269) (lf 33537050976269)) (node (lf 56630687948871) (lf 136351119769646) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892547) (lf 1044928579018416170) (lf 1892547) (lf 1892547)) (node (lf 139105067245805) (lf 9002956955159259398182) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13355835527) (lf 3326221) (lf 1098981675520393276) (lf 13355835527)) (node (lf 88859811084653856798556166) (lf 1135002771930857496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 132506252353681) (lf 1117012562409111624) (lf 132506252353681) (lf 132506252353681)) (node (lf 16846250155) (lf 945864779774967878) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301985295) (lf 3227973) (lf 5301985295) (lf 5301985295)) (node (lf 92487031319405306755432466) (lf 8855274910680699322396) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16577650899) (lf 860264503768612872) (lf 16577650899) (lf 16577650899)) (node (lf 7852679219) (lf 120955406614536) (lf 7852679219) (lf 7852679219))) (node (node (lf 117108525670533) (lf 3211631) (lf 117108525670533) (lf 117108525670533)) (node (lf 68723570860085) (lf 963870381587218476) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218653) (lf 14966489108) (lf 139103322218653) (lf 139103322218653)) (node (lf 136905775554793) (lf 107762072190996) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 121506840682645) (lf 79168327221264) (lf 121506840682645) (lf 121506840682645)) (node (lf 57729259987013) (lf 113254932742196) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 13959422032) (lf 15906676933) (lf 15906676933)) (node (lf 9445872513900345131228) (lf 103366038880306) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 79791760605869320014209028) (lf 3391773) (lf 1062970470687408220) (lf 79791760605869320014209028)) (node (lf 57727112241161) (lf 136347495497752) (lf 57727112241161) (lf 57727112241161)) (node (lf 118211795902611) (lf 131955623329876) (lf 118211795902611) (lf 118211795902611)) (node (lf 131957302051044) (lf 1099000918181838922) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 44532435656713) (lf 3440975) (lf 44532435656713) (lf 44532435656713)) (node (lf 1499191) (lf 8855392004271011168284) (lf 1499191) (lf 1499191)) (node (lf 16644833494) (lf 1004411577682149384) (lf 16644833494) (lf 16644833494)) (node (lf 66528306159669) (lf 7748515291257270468616) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 12282159239) (lf 3506553) (lf 12282159239) (lf 12282159239)) (node (lf 138551150198940) (lf 136347495497772) (lf 138551150198940) (lf 138551150198940)) (node (lf 1843297) (lf 1044916484390510612) (lf 1843297) (lf 1843297)) (node (lf 9445854497302812360888) (lf 7674692292762348781588) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 270351) (lf 837748700360425488) (lf 270351) (lf 270351)) (node (lf 12175328519691862294538) (lf 1080977167783411764) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911015) (lf 882810542271004722) (lf 16040911015) (lf 16040911015)) (node (lf 2105591) (lf 16376070260) (lf 2105591) (lf 2105591)))))) (node (node (node (node (node (lf 90119) (lf 2056431) (lf 115461338054716) (lf 90119)) (node (lf 188431) (lf 1008885487811231760) (lf 188431) (lf 188431)) (node (lf 981897982089117834) (lf 1080987063388209204) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1908841) (lf 1004418177570586674) (lf 1908841) (lf 1908841))) (node (node (lf 92368171745412) (lf 3440927) (lf 7748515319844572790844) (lf 92368171745412)) (node (lf 15637749927) (lf 14630469656) (lf 15637749927) (lf 15637749927)) (node (lf 8929206034056162730178) (lf 131955757547606) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7584211051) (lf 1062963868517261392) (lf 7584211051) (lf 7584211051))) (node (node (lf 114908697059465) (lf 3244369) (lf 114908697059465) (lf 114908697059465)) (node (lf 101717107957927) (lf 11274649640) (lf 101717107957927) (lf 101717107957927)) (node (lf 67626206978123) (lf 945830694914506760) (lf 67626206978123) (lf 67626206978123)) (node (lf 66528305913909) (lf 7674737322161552801800) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 18143619751945) (lf 3391869) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564847) (lf 14630469676) (lf 1564847) (lf 1564847)) (node (lf 106390194929471084095471648) (lf 1004396186532397094) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8389615675) (lf 8560172037099036901396) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1409359877) (lf 8657969249) (lf 114362765934666) (lf 1409359877)) (node (lf 8191210140627507527822) (lf 9150548910053085855760) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 113813078204559) (lf 1116994970222919738) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905372803303) (lf 129757338861676) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476787339) (lf 3522863) (lf 7748569367438147846212) (lf 11476787339)) (node (lf 128654538793098) (lf 1117024657037197336) (lf 128654538793098) (lf 128654538793098)) (node (lf 12544308438262509879364) (lf 8265123242996786741326) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8855513644349823500462) (lf 1099008066416705644) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3422773267) (lf 3244381) (lf 3422773267) (lf 3422773267)) (node (lf 16644513974) (lf 113260972589096) (lf 16644513974) (lf 16644513974)) (node (lf 9224371956933029609626) (lf 14966423564) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1135043461982863572) (lf 107761535320076) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14698127515) (lf 589859) (lf 14698127515) (lf 14698127515)) (node (lf 11953868501719538221060) (lf 95662343880750) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 843843) (lf 1099000915765919782) (lf 843843) (lf 843843)) (node (lf 68727732019261) (lf 108862791794726) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1006706695) (lf 3293443) (lf 129757942218856) (lf 1006706695)) (node (lf 319523) (lf 1134999473395925016) (lf 319523) (lf 319523)) (node (lf 53331750363153) (lf 963886874261880904) (lf 53331750363153) (lf 53331750363153)) (node (lf 7315742763) (lf 1004423676336767044) (lf 7315742763) (lf 7315742763))) (node (node (lf 702640716170477700) (lf 3506491) (lf 8560280157574954451026) (lf 702640716170477700)) (node (lf 131403384971431) (lf 95667980976156) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510330671253) (lf 9298239996915272777818) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419314385) (lf 7231889363602151653384) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 29139004465171) (lf 3309923) (lf 29139004465171) (lf 29139004465171)) (node (lf 7010609527555859234970) (lf 426028) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12839492374438441861148) (lf 1004423672578670604) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16577781943) (lf 7305793435686459179020) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663781805736280084) (lf 1134986279256260624) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821732469624815622) (lf 8855392014166615818286) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315726437) (lf 1564856) (lf 7315726437) (lf 7315726437)) (node (lf 139105067049149) (lf 111062083518506) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1122313) (lf 3522833) (lf 1044942878038360132) (lf 1122313)) (node (lf 127005338443943) (lf 138546787024920) (lf 127005338443943) (lf 127005338443943)) (node (lf 1080987069898670224) (lf 1135043453861691464) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129722712109) (lf 1062958370959122502) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 11745222795) (lf 3211591) (lf 11745222795) (lf 11745222795)) (node (lf 133053390700723) (lf 1116978477548503068) (lf 133053390700723) (lf 133053390700723)) (node (lf 135804116164807) (lf 1004393985495842824) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846332147) (lf 882806691161735176) (lf 16846332147) (lf 16846332147))) (node (node (lf 954848892909928580) (lf 3457393) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094009373) (lf 927843783054671916) (lf 4094009373) (lf 4094009373)) (node (lf 1135030266232520860) (lf 1004410478975811604) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16712130745) (lf 120956211920916) (lf 16712130745) (lf 16712130745))) (node (node (lf 121506572181645) (lf 981863889644126224) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729796874309) (lf 131948912115764) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 14764728412) (lf 1892455) (lf 1892455)) (node (lf 9445872510601273245884) (lf 129754318340146) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2023647) (lf 134153036005436) (lf 77978150488493595035746308)) (node (lf 1319067) (lf 116557896908816) (lf 1319067) (lf 1319067)) (node (lf 1695823) (lf 963870381587365942) (lf 1695823) (lf 1695823)) (node (lf 66527500754985) (lf 105015978426428) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1006739467) (lf 3211559) (lf 7674737350748855124028) (lf 1006739467)) (node (lf 12416524425) (lf 16912449560) (lf 12416524425) (lf 12416524425)) (node (lf 8929206034056095482002) (lf 131956025983066) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7449960527) (lf 1044950569250971730) (lf 7449960527) (lf 7449960527))) (node (node (lf 114909770817673) (lf 3195219) (lf 114909770817673) (lf 114909770817673)) (node (lf 135802102669479) (lf 1134999473395957800) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 1062924286098661384) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 112434528969722038816768052) (lf 8117513223126915891208) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1261021641035644936) (lf 3539325) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 175930450870304) (lf 16912449580) (lf 175930450870304) (lf 175930450870304)) (node (lf 15101304993) (lf 122607895887910) (lf 15101304993) (lf 15101304993)) (node (lf 16980599003) (lf 8560226080294565445652) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 4630683653) (lf 17249050865) (lf 115462680232016) (lf 4630683653)) (node (lf 270365) (lf 9298239956233342550032) (lf 270365) (lf 270365)) (node (lf 8191291231262545068174) (lf 138550948364346) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132506789388457) (lf 936852082962071612) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13624500363) (lf 3326259) (lf 8560235113882099269700) (lf 13624500363)) (node (lf 59927477723179) (lf 92369446043676) (lf 59927477723179) (lf 59927477723179)) (node (lf 14295916693) (lf 8265105231896812109908) (lf 14295916693) (lf 14295916693)) (node (lf 70926084186217) (lf 8559919828922833928200) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10403094675) (lf 3318163) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 123156577386536) (lf 1531963) (lf 1531963)) (node (lf 68725987057755) (lf 882810539720867852) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023543) (lf 115458116829196) (lf 2023543) (lf 2023543))) (node (node (lf 14698111115) (lf 1080977167783411747) (lf 14698111115) (lf 14698111115)) (node (lf 125358554259650) (lf 954858784151896110) (lf 125358554259650) (lf 125358554259650)) (node (lf 106994141370981130044981282) (lf 882798991828877354) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 68727329366077) (lf 127554489745446) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4764917767) (lf 3178761) (lf 1098979476094484530) (lf 4764917767)) (node (lf 1867944) (lf 360472) (lf 1867944) (lf 1867944)) (node (lf 12396644407632502259728) (lf 1117009263874179144) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16040960235) (lf 1062972120760156228) (lf 16040960235) (lf 16040960235))) (node (node (lf 85771571798148) (lf 3440961) (lf 9003056064037875679324) (lf 85771571798148)) (node (lf 1071961176664260750) (lf 1008892084880834588) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426781003847) (lf 105012756471820) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153054011731837136) (lf 12349145096) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 46732801187861) (lf 3309929) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227823600260169882) (lf 123151745187884) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103322218715) (lf 1062926485121916940) (lf 139103322218715) (lf 139103322218715)) (node (lf 66528440393833) (lf 7231871355800711905300) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 103914386186389) (lf 7822122127965194256400) (lf 103914386186389) (lf 103914386186389)) (node (lf 127007486173319) (lf 1135007169977434164) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315693637) (lf 13154902084) (lf 7315693637) (lf 7315693637)) (node (lf 141304224653533) (lf 129753781469226) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 22541666230281) (lf 3326229) (lf 1044943977549987910) (lf 22541666230281)) (node (lf 100617059360903) (lf 12482723864) (lf 100617059360903) (lf 100617059360903)) (node (lf 50033618214931) (lf 123159127523406) (lf 50033618214931) (lf 50033618214931)) (node (lf 13429788193594314407980) (lf 1004417079669555274) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 13892968591) (lf 3342663) (lf 13892968591) (lf 13892968591)) (node (lf 33538661834773) (lf 119857237147676) (lf 33538661834773) (lf 33538661834773)) (node (lf 16711868629) (lf 14966390792) (lf 16711868629) (lf 16711868629)) (node (lf 16577880243) (lf 7231970428395444469768) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691192343) (lf 3178869) (lf 3691192343) (lf 3691192343)) (node (lf 68723570810925) (lf 589868) (lf 68723570810925) (lf 68723570810925)) (node (lf 778331) (lf 1004413777510744084) (lf 778331) (lf 778331)) (node (lf 16712114409) (lf 828760197903564820) (lf 16712114409) (lf 16712114409))) (node (node (lf 8117288054694580748428) (lf 79169669464080) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663051) (lf 14362001460) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 15571083368) (lf 7047274535) (lf 7047274535)) (node (lf 1007735) (lf 13289062470) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 1597573) (lf 9445859000902036996286) (lf 115461874925636) (lf 1597573)) (node (lf 1826977) (lf 131951059927056) (lf 1826977) (lf 1826977)) (node (lf 100949364644900102929465358) (lf 123157516910646) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528037642281) (lf 108864470450246) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2885804043) (lf 3162411) (lf 9002956967253887303740) (lf 2885804043)) (node (lf 1044936279962468488) (lf 1008922871206674456) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 51132995624981) (lf 136354475212896) (lf 51132995624981) (lf 51132995624981)) (node (lf 16175194343) (lf 1099000918718709842) (lf 16175194343) (lf 16175194343))) (node (node (lf 936836693155233932) (lf 3359063) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 7010591510958326464662) (lf 11274715176) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139083) (lf 860268902083624972) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905641320661) (lf 81373255860236) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1946378251) (lf 3441023) (lf 1946378251) (lf 1946378251)) (node (lf 614467) (lf 981901273039798316) (lf 614467) (lf 614467)) (node (lf 141302345375905) (lf 1004411579695415334) (lf 141302345375905) (lf 141302345375905)) (node (lf 16846250203) (lf 9003001981259928535060) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 13221568645) (lf 17248952545) (lf 134154378182736) (lf 13221568645)) (node (lf 6509830169) (lf 10469212184) (lf 6509830169) (lf 6509830169)) (node (lf 1712209) (lf 14227767368) (lf 1712209) (lf 1712209)) (node (lf 1080992019110461608) (lf 891820484734795844) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9887580933094851559428) (lf 3359031) (lf 9003002007648207601732) (lf 9887580933094851559428)) (node (lf 11068532865973856059404) (lf 837755296490553372) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 134704470319253) (lf 9150566961834990714964) (lf 134704470319253) (lf 134704470319253)) (node (lf 13577380161132323242064) (lf 7674512142180183867400) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 14161207443) (lf 3473761) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648939) (lf 819750793317302316) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605853) (lf 1004411577950584844) (lf 68725718605853) (lf 68725718605853)) (node (lf 7986667575) (lf 134149814779916) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537051025429) (lf 1080983764853276739) (lf 33537051025429) (lf 33537051025429)) (node (lf 1026937276495052932) (lf 116559910174766) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876163) (lf 936842187357421610) (lf 1876163) (lf 1876163)) (node (lf 114852675792889672658288700) (lf 891813892429758502) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11208302727) (lf 3178765) (lf 990895284463304764) (lf 11208302727)) (node (lf 1368103) (lf 138546786959384) (lf 1368103) (lf 1368103)) (node (lf 132506252353743) (lf 1080981565829988424) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040943819) (lf 1004413780866187334) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301739535) (lf 3547567) (lf 5301739535) (lf 5301739535)) (node (lf 32439284441139) (lf 837755297430192156) (lf 32439284441139) (lf 32439284441139)) (node (lf 12618104422856248672278) (lf 115461539487826) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986913395) (lf 111059801817096) (lf 7986913395) (lf 7986913395))) (node (node (lf 83418980840616371454885892) (lf 3260781) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4094124061) (lf 100060390408236) (lf 4094124061) (lf 4094124061)) (node (lf 139103053766813) (lf 747678908379611156) (lf 139103053766813) (lf 139103053766813)) (node (lf 1693419988264583272) (lf 97866467393556) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 121508719730843) (lf 92368640737296) (lf 121508719730843) (lf 121508719730843)) (node (lf 1035945575395639430) (lf 1080966172666970164) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241477) (lf 14966898758) (lf 15638241477) (lf 15638241477)) (node (lf 139104664527037) (lf 8560172049193664806954) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 79791760533807327459983364) (lf 3490073) (lf 1098992670636671056) (lf 79791760533807327459983364)) (node (lf 1035927981128999046) (lf 119852807815192) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 102158438020455122562727954) (lf 117661971955796) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104396091621) (lf 1044946171204460618) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 44531361898505) (lf 3260747) (lf 44531361898505) (lf 44531361898505)) (node (lf 1387141674136125460) (lf 138548935098396) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 15034138836) (lf 882780300131205128) (lf 15034138836) (lf 15034138836)) (node (lf 9224480056519836713138) (lf 8707709954294892953608) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838921751) (lf 3375481) (lf 5838921751) (lf 5838921751)) (node (lf 12685099164) (lf 119852807815212) (lf 12685099164) (lf 12685099164)) (node (lf 1827035) (lf 1004418175557320724) (lf 1827035) (lf 1827035)) (node (lf 141303956185273) (lf 945857086750343188) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8117414157133615890572) (lf 1134986279256490000) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12175328519692063694914) (lf 16643981364) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15638257863) (lf 16376127604) (lf 15638257863) (lf 15638257863)) (node (lf 974943) (lf 14765457500) (lf 974943) (lf 974943))))) (node (node (node (node (lf 1597579) (lf 1056893) (lf 134153572876356) (lf 1597579)) (node (lf 1826971) (lf 8043735258429244735504) (lf 1826971) (lf 1826971)) (node (lf 114912858300559) (lf 8855419040162426601526) (lf 114912858300559) (lf 114912858300559)) (node (lf 108807456308923179341512744) (lf 114361558098000) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9597722763) (lf 3359023) (lf 8117459212916736180292) (lf 9597722763)) (node (lf 90068884532266470469812234) (lf 1135024762163740696) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327672045637) (lf 138555109113976) (lf 64327672045637) (lf 64327672045637)) (node (lf 16040943791) (lf 1099000919389798492) (lf 16040943791) (lf 16040943791))) (node (node (lf 1543675923) (lf 3359067) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 102265856147496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855771) (lf 1004393985764278284) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905641205973) (lf 93467883945996) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 6107389979) (lf 4496719916) (lf 6107389979) (lf 6107389979)) (node (lf 1663171) (lf 1080987063388209196) (lf 1663171) (lf 1663171)) (node (lf 942181) (lf 990883183862710310) (lf 942181) (lf 942181)) (node (lf 2072701) (lf 97867675353126) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1220741) (lf 3195139) (lf 134154512400466) (lf 1220741)) (node (lf 10805813393) (lf 92361929850904) (lf 10805813393) (lf 10805813393)) (node (lf 62128917192783) (lf 16107044936) (lf 62128917192783) (lf 62128917192783)) (node (lf 1925227) (lf 936856481008582724) (lf 1925227) (lf 1925227))) (node (node (lf 9887652997286160605188) (lf 3522871) (lf 8560226107782356140102) (lf 9887652997286160605188)) (node (lf 1360112928808026126) (lf 954848888547016732) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 16443416773) (lf 9150566962934502342742) (lf 16443416773) (lf 16443416773)) (node (lf 132507192074449) (lf 8707529810309797806088) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7748434236364146507923) (lf 3162467) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001394393259) (lf 1008901980485435436) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718556701) (lf 1004417075508805644) (lf 68725718556701) (lf 68725718556701)) (node (lf 16712130743) (lf 936849886958714892) (lf 16712130743) (lf 16712130743))) (node (node (lf 51129237020685) (lf 9663873040) (lf 51129237020685) (lf 51129237020685)) (node (lf 47834057990151) (lf 138550143057966) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990891) (lf 1062942977796333610) (lf 1990891) (lf 1990891)) (node (lf 139105067245789) (lf 97867943788586) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 11208417415) (lf 3375377) (lf 891820490707484740) (lf 11208417415)) (node (lf 88859811120682653817520134) (lf 4832264216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131956429430990) (lf 1080987063388209224) (lf 131956429430990) (lf 131956429430990)) (node (lf 15772246187) (lf 1004418178912763974) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956875) (lf 3260741) (lf 9731956875) (lf 9731956875)) (node (lf 102816619585683) (lf 9150422815860589019164) (lf 102816619585683) (lf 102816619585683)) (node (lf 14430134423) (lf 630578720997998600) (lf 14430134423) (lf 14430134423)) (node (lf 7986896979) (lf 127552476479496) (lf 7986896979) (lf 7986896979))) (node (node (lf 85771907383428) (lf 3285391) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723570860061) (lf 1008906378532012076) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053717661) (lf 1004400583371014164) (lf 139103053717661) (lf 139103053717661)) (node (lf 16712130805) (lf 108861583835156) (lf 16712130805) (lf 16712130805))) (node (node (lf 103914654638221) (lf 837748699420786704) (lf 103914654638221) (lf 103914654638221)) (node (lf 40136939708425) (lf 116553870278708) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941733) (lf 14966980688) (lf 1941733) (lf 1941733)) (node (lf 9445872513900345131196) (lf 107764085456946) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 92918464454791) (lf 3440925) (lf 1098999267706437724) (lf 92918464454791)) (node (lf 1333122667058085896) (lf 138546787188760) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 133605361361107) (lf 136353669906516) (lf 133605361361107) (lf 133605361361107)) (node (lf 138554573168874) (lf 945870277333106768) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 10035389081661512728588) (lf 3457359) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1396146124410372118) (lf 8855419025868775440412) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 16644833492) (lf 909801897895477256) (lf 16644833492) (lf 16644833492)) (node (lf 68727329415221) (lf 8117450172732132589576) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14429642887) (lf 3539321) (lf 14429642887) (lf 14429642887)) (node (lf 138551150198940) (lf 138546787188780) (lf 138551150198940) (lf 138551150198940)) (node (lf 70925010313297) (lf 1062930883168428052) (lf 70925010313297) (lf 70925010313297)) (node (lf 2056315) (lf 9002857866071852417044) (lf 2056315) (lf 2056315))) (node (node (lf 778273) (lf 7896044212248988041232) (lf 778273) (lf 778273)) (node (lf 99740291233317385788735498) (lf 1008922871206674484) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781959) (lf 882803389875388466) (lf 16577781959) (lf 16577781959)) (node (lf 2105583) (lf 107764756545596) (lf 2105583) (lf 2105583)))))))
set_option maxRecDepth 524288 in
private def p37981 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x122a7a7cf4f1ea212947dc4f4f893a12647a7523786ce14ec9105235870e038c8985217806a485c919c5b104a148c62fc91a1002209da856c49d215948be252849d215d48b62e986389107235c4415221847a4882915c19f0f1211b428652298f220d222c4c56d0b110ed601b83b4a44f17e431c52258d2e1a542e1521d926a25e64bd8978a19315b4118853b0b09425e7cb90b7093643227dec7fd100a1f727ddc393005e055478983aa89171bd42454adfa43a2b7c1aa8ac29ea73d4c7de849b1f7542366c28e970936394a7bfcf7f212e126c8465223a03e3db424d903e891704f424552218ada20ac2c2917d071d487e1cf865f0b8548761b3835716d90d2e1c1834a810700d402b8082a43704cc24652198af215d427c521780ae09da90ac5770af2121a909c6010bfa205a16dc24b05b548461d081330915483e3c8834aa41b191c12482af22a945ce4179172a4170e842455209929e214e4978852a40f00cc0435205863a05f40435203873a17dc1ea511d8bf209ca44fc6b9223a227a900c0d505850d361c1834ca3ff0e0c3c8834ca3fb06940f951fb8cbe02bc15451f98aba11a28fbc8190e0a1eda168c38705a147d62f18254a3e73c7c79282af1e6947c62e58620a3df0b348f6c6a30d3e170a1d3c393074d47ae1248093053d47a65008ae1016a2dba44bc2b1112d479e1f585cb07554796141831b04f1478e76780fb1e45478601f815ea3bf323c64e852f192947767d2827d2035476e1c186e70dd60d3a8ecc02d23af173c1d648978b9e191c1c98249012600b414f88970759238649788e09e1f179478751d58bc61c92436c92f10d9474e01d824ca3a300ec12a51cf8ee60cb28e6c5db0fae1c928e5c7d9239312ec39351c7872606fc89f916b1e27238c437c8c910dd3c3e02182509dff3c3c78984991dfd47162dc85bb0f39470e2d985b50f3947060a781c6886315d422c80e5086146fe34680d50581258e4c3898912c546f60718116a3770da41c751b9903e0e328dbc3930b9e0ea28dac0fb142946ce2e687af0ce146c68c7882d102d46be1ce857b0af20f628d6c24323191dde3b28777102d22a64c088a882372e243348c98822b046c1098114a35700fc12951a981ca044a8d3c13d091d469601483a900ee468e42888daa3431764128519f80520ea287cc30721f10b8e010910105c60c6a8cec5d9233700ec1285199814a101a8cbc1a70346101a8cac5790d0600840d08226a327232c8c8c993113d21f64c4887ca31f1e343c585c2a31b038c08c40cf8cae1a9a065c0cb0026033a8c5c0a50811462610180fea30f1e3c2ab87e2a30b1a3435c51238af603bc8915183814a102a23fc79308fe14928c0c5d30ca619f28bfc56d047a45ec2c3917d91a624e649d8938a2f708f41c851798072449c01051778f12067c199517587061e648b9c695102d45c62bb83830f36205a8b7c71d0fc145b637a813d05d107de37285c30e761ca20fac1f5041e07da8aac5af22aa19c28b5c2f3094a048c0ab51698be201441e345bd815616f42dc82ab03520082428c98310a1459e34d86cea2cb1e4440b5163905e1f728b0c917132621c28afc7ad0ce1457641e88d8a2b71f6c33f51598b6e16c41ea51578b5e45564a88981127d454e322866ca2a3191c158866ca29f0cf4113514d8752452e338914991ba25564ba8954a28706cc0b04897a286225a422c84512e21c428a3c74903020c6a8a2c33705d523c64789143930223628a0c1bf017944fe2e8802f094a0eb289ec6c10d76205a435c49d024a055a3b4c95f10d51d763ae8769102d44ee0b88731227306443ac913790ee24ec4be51358986022a899c6990d9d44c634d82d0a25f05bc39983050eb222dc4c9897682d31e3c29241638bb2093a045c169002a058a044c08b00220222896c63522531d8c339c775102d19be1cf91288b3b19cc2ce866e8da7449c0af46cd8d9a1ffc369512b8c8a19c2894c65f015e1022890c7990691001600280032241449e097812d044d4496141824ca2471a9421842cf870e0b3a3f3c57b0d4a10d23f2c7e50ff61f9a890c6dd05b5224e2bd8430909b213444948ed925e23b288fc7f90d72264488ec99312c123964c088f0907b20f4472511b91ca26044a544c98736132288cc981112d445e47388f292272114489494d8bda0f12420c8411299445631085a50e15239e42088e6a2270e6c26083b087670e6c2f283b2915723d44ba8910911f223c4c188aaa22319c4887c8f113022542264c5e1099123e61cd85d70765132626483b485970e1c1654849909223e2886c39b076922364c0888ca2170e6c1d9489992ea2262884c5ef0c41441e09984af02cd441649b886392d2218a881c23f018607ba341c17b02fe008233fc6830b6619fa880c17d02f2008287fc78f034e149287ec0d5020143ee36785d30da143e60318276930b23044c98984a1ef04c4174472d80fe020401047278e5a16d439350f58dd60ba2879c211043207ca878c1a3034e102a877c213043607ca876c49f092641ea875c307064d43a62dd82e104f1439e80686b1201543967f386b11fc9416682c86b120b5437e86f90e121c730f42258a00a1c3111421d8c6ea1bf325450b8447187d4376401880121b7016c02f8226876f00f41db50d98072059a86bc2b3055e3c7a86ac23d0719) (ReplayFast.packedGroup 6 0x25c446652eb851a44c2974c29b06694b9e4a392e592321362971c07102014b8611d807125bf162492d8190a5bb00f41d852bd90524af296dc2cb05a21a7c15452d980ce046296bc87510c14b561c692d3a4f20642968d10106394b3e06e8418a59b1e6c29452cb87764b2639b817709b14b1e06b841907ca1ae2962c01505d14b0e1c7929301fd4b060708118a57f1a3495ed29b257749fc35b487f90fe21d40c652b9923e21ea4c7c7b91107220c4c752b78486039408c52b5833e1e2419a52b380ae09d28c4d18903914ac62fc8274a55f17741d752ad82e20642955c2410aba1662938c69901ca1b4487d927108654aa62ef824ea54f069c29352a580e60402951c49d214d4a8630183d68227086c089529f833614dc287c7850a1d2326464898ca53b06c43cd8526924721e4491529b845e4a5294cd28f252f234c49c8588a52b20a41c7529390ca234a948c0e3059d4a3e415838ea51b00d4129527581c649d22c3c82b071e45f42c3528b8baa18e2944c9670d71435641590d4a50f00c4942c0a501994a0e3c78526a5031a2c1dd8418a4ff23544b6527d806a4682439c87d10e549ee0a081eea4ef49dc2c4527990ee234a93bc93912d5219e4338100a4eb1a6c16752738d4a0b3a161c691058549c62fb8638a4df175c1d7526d8202219c35c523f9226237a286c7850a1948c64698939246148ae4708888a40b00fc8d051ef82e206328f3cffb1f823fb444b8f229097212c49851e580a601541134847908e22228ebc20d1291219e433896ca38f1a6421951a58ba249222d7c95f0b5d467e34c86c8a2e7035c080516f8d321b428b5c0350499457e24c8f5ca29b3aa477082b11d894456799904705623f3287ec8c10665266e09e86f505d526668f2827485c70e141714997872645324cac5c92229264e1c2920493230e1c8f74989872646924c3c5cd22bd260e2b7922a930300a48f3497b8f1a45ca4bac39323ad25a61c9919e929b00bc8e3493b872a2532497c02f22d52486416916e853f092414f429d84920a721ffc39707fd235e11c90fc8b0f15b42c343c1872a0f021e3c395078d097e123825e84bb091c12e4261848e09821fdc39707f50b7612582dc87530e4c1d443a587260e921d6c393075911d61cc847487870e541e143c5872a0f121e4c395079111c61cc847088f30e6423c4473873211ca287c56f0a1d105e2b98416910f235c44348d591ae235245fc8d7117d229e46b88a690f3235c43c486791ae219a106c93b0419245649d8914910324ec440490192762402464c93b1241219649d886490ef24ec43b400f9192003a42ec8c910b921564648854915f23244574847925e211a495c92f1255242e497890a90b724bc42d496792d2259a47fc96911fd22d64bd88b4923325ec48c49719312261a461c989118522ce4c488b2913b262444e494593262512425c9931095247e4c9891e922f264c48b48fb932623ea460c993118122de4c988b692bf257c4b8492992be24a2493c975124d241e4ba890691eb25d447a485992ea2162349c9830d2524164c18904927f260449f483b930220ea486c98112191fe64cd87f892bb26543fc494993321fe24a3c9970ff125164c887f88d27257434945af928a16ba4a1c9430b5d25064a085ae927f24fc2d7488b929216ba444c9470b5d0836444820c910f222c1064885910e0832425c8850419003e425800e908f211c00748439086003a41fc83f001d20ee41d800e898f0104263910c8a1b15bc28644d38ae2134a26bc57109ad13562b884d489b315c426c44198ae610621fcc39707f10ff61cb83fc87ef0e5c1fb4477873211da2c2c56d0b0948e62bb923ea46308f491c5217850a485a914c28724610ed61c1922887370e6c1da41698aee05a2041c28501050ede1cd83b6a41f0e0c907521b8742486a87cc60321f145ee415917aa32f0e7c8cb5199873e46628d3c6f5234d460e1cf9182a27f0e4c89f526b80b245628c5c39f231545a61ca916888ff15dc23f5131870e44c2934c03d221544861c19120a1ff155c87f5125807e4492889c04122250b361c382cc85a70e1c16944358af610d2290c5770a410ec61cd83b0875f0e6c1d7440d873e1032203c39f080d10161cf8404885f15ec217442d8af610b2219c57b08650c661c28318863b0e1418e431f870a0c7a243c3a1090d0d3e1c1834e86930e0c1a4434787060d1a247c3a1091d12261d0848887af0e741eb44eb8af213aa18bc385062d0c6e1c2831a87b30e741ec43d5873a0f521e8c39d07a10f4e1ce83d288130e7c204440b873e102a246c3a1091914a62bb85288a4b15dc29245238aee148a293c5770a4d43c61cf90f08b3315d42cc523d873a48f2933c5df233548561d09214a4cb178c8d55147870a451a931c03d11f1132602084c8a4c31a6c368525f8232016c13a525d831a496e49a887592f621d292cc13302cd495e01783aaa4ab3c4c1d5525389861c9a928c5bb0e4922564bd8894a49f22f448dc93b123522e64bd88b8a49b1a6c365524b80de3b3a924c70f0756491e47089729ea7048c7dd4f4f9e9e3d4a922c4bd011521b64368972a48718042fc877ca48319d433b85c2a47f06bc0b4523d80c6180c1ec523b81d6039c01043ab87260eaa91cc56d105616127dccf67201206f47984f518f1e155c3f0448b8742)) (q (ReplayFast.packedGroup 6 0x519601483ab234601e26c4c6c30c6909c61388d88a8c712b4905546191da22229acc5b123a148ce36e935884e309c41418dc684e30e141c3827100220e141c3923304e5517e13c945d80220952a2dc5b90d015166014885511c60ea2a17c383070a0e1c152942f0545515e45c8884a8ab16e433c5453a26e0632a28c6a90c3d513e26684faa89b194c8c5544b8bb61f543914f53894a3d4aa24c5bf0e49511e3748133096e482a728c011003605926fec383070a3944a058dfca88b024c05c54438b1611a2a20c5e5286950fe9ac8620a87b191c49f543b8c9a0feaa1cc015221950de2dc8408a86b010c88554338ae6037410654318c06018c13c542f8b72006413c542d8ca6460aa15c08528530064063532fa65e071aa13c41b0cdd0f062f683c0a84b14448c1542389b6508602c83d6a83f17841d7541d8b1613da1bec1b30f3e0df2a0dc4c5075d50663748722a82f0e0c1c2813d0dea0bb2a0ac5d727c5504e2c584fe92c3258435c541188b60462a07c383070e4fdaa06c04307614bde1c1838725ed502e37582e6a813177c8e8540786622f62a02c03f23e9500e04980bca803162c2b453ff803a05929fec491075d4fee2ea8728a7f31f5439353f781460a8a9fac74d064d4fce1f285ed27e301341e353ef87ba17b48f853ed89b648429f5c5f707ad4fa6371812b08e94f9e0998164a7cb178425f839aa7c700dc88553e18dba1c3a9efc7d706f14f76374921aa7b700d49ecc5e304a54f5e1c1838505ce0b942da801504a54f5634686b6a38f116c8e353d38f0e25129e8c36506b22f429e7c8b711954f3641492c384724b0a9e5c8330c661b2a377c6f30ddd1ee63c387b8a79320dc121845d0b314f1e38c872123d94f163988752a7871a3422486b8a783195433c53bf8ffa203436553bd8e6205c426c48ff8476035c47f8588a777012c014807b23460e9a9dcc1b10f3614929dbc0df01c20082949d29307214ed63a3831ea76720ac11d84470b114ec639b817706094ebe0b8873109ad4eb645c88c4a757408c1ef901a83930d7c0e448bf8b124e9c45f893ca2f3028c8bc53a9814603329d3c16f0e660c1208dc11b19294e960c084eaa74708dc0c853a18e621d529cfc16f272d4e7609d8137044d4e6e23d84fc982b05bc0b88c14a733004c00c8086a72f208c96fc23725bd4e56008801901994e4e11a939186ca46e29c7c383034a089a9c6c5510b314e2e0d2834ca71301c4990531fa1d24c7a9b2c6a501de10ca00fc01f27114d4e923870aa63705dc9b252b586aa0a6c95a52eb83b6449a947c33518660e3a907c29b06aa1e240cf928f066a30ce46188cc9863028c5de4bc5a6a60ea25dec655054d007e21b882f271608fc00f857b0d32039436786d1022e046421988930cea18a4060807f073a0f5c8c190ff090a1cb200fd38b047e20bc21b92eb2556007c33a8bc5179230c464b8c73177a2e3411e869101ba0a6c1aa928f23260b025e2c2a7014e028c08b401fa71608fc417843725d64aac36686cf0c5218bc4038695178a30c41ba81a5241e2f243ef86eb054e007c2e14c31986630c421c8c2697930dd498d4bc5886e4aac9c5823f105e4bac5e293910d9e1a141aa938c978b2f245d9843917894e369c6938ea7232e845be843917294e3e14d82c12322232c86a8c96a71b0374639538b886e4aac64b8a19088e31029c4c4372556325c64d844518814e169c28a18a70f06949075385992e112c64d53838dd61ca28fec55d048247f29c0c19b0a6a470231ec789131d18ee31d85b10c7946261168865110246229bfc3d708694df67b381e51e6122f60bb8737041a22f4181531d845a0524038931d0325212e4258588a6f7176c39253798096097a9b3c6a526cd4dde0388190a6eb197415453738f0a1ee243fc19110ee22f20e5c87f039524de019808491ff105c47f8936a6e306840ad81eea6df0b5c8bb536d82620b929b5c48f09954da691d82d0a6cf03bc168498f853646fc4c78334a6cb1cdc1815363a24647ec93952e58036057a439c873038923f697288fca6c31fec3ff935f8a4e4d7610d8892931f230c45041c983321e1c4c781c8a6b7086c293535990822502939c0ef24e54d5e05c935590ba238a9a9c62126a3210446d534f80ce095c3038296a5f3090497c52d3903e4b4c1c8534da24e0592986c38326194d2e01991e500414d2610d8118a68f00dc1d8534590ea233c1c85343834e15440f94587847a161a9a0c13102c94cfe2d985bf0e514cf62f1824ea67709341278013267316cc1535337806a4cd62ef8254a667246449a5331871e0724997c88111a54aae41892aaa65b245c498858884df09bc16f8020a657176431c53298342068c39653278b163b72992c0c323294bee0cc92faa64706840d18020a5f70d7c97d532182de064298fc31305d149b630c807324d94c7696b8100a63706948ff53198342056c0f8525b8b12496c0c953178ffa20143f153158ce2256e42e895aa62720c43c887e2a62304cc2578164a61f1d0440b530d8f2a0d2c377c6ef102d4c2e34882c0a61300fc12a530790922222982c02d01794c0e02c8084a6030dac8dc52ff81aa03fa97ec80706994bee3c38334a5f320dc2cc52f78caa0a92975c69b01c61b449758118a5eb178488652f3847a20ac2c452f1903e4bbe1c787b925db) (q (ReplayFast.packedGroup 6 0x53143ee8e7b0f5a26b2727c5790af617bc2f68d99247a395a71ecdef0b9638f4016849328e623c41d64e3da976378a094c129297639cc32294c51d251eae01681bb01f202da094d547025239f46f4800d1bde16ac3d5487990f21fe2425c46f077e20ea3d5c02d0b96124c1d688df12be15d42bc94c90e161eb4a628e7a8253551c3228129298a3a9a094c5ab2a8e37a40068493005a37bc2e583ad11b224342818477025211c40ba811d11ca02541fc88df1252257c471885d0ad638f401994cb0e161eac0af81b3016e150c22080d70476212a71ed5471bd200346f785030c8a15dc71e83eb187538f6a628d10909301bc05b400d8aea15e471e94c900191e8e2bc857b0bde17b46ca923d1c71003672994bb1c8637bc04a85c9092a140c36d83970ad6554c2388477001a05d4727947311ee21244af88890e1617a42f585ed0f461eac9735553922223d41fe8e4f8c8a5314727555180ae021aaa7c5790af6369c91e8e6aaa9b15e42bb94d6aa9709ec1264e638af215ec2f785ed1b4248f47315547aa8e549aaa4c5750aee14d429d8c8caa8f130c6ae5545802a47d2aa1c5e12869550609882eaaa7f0a3c946553d8bc654ee01a8254aa730ac4a01935512e954d62819534aa6f15dc2bd9198aa6b15dc61d553380a217c41e255318db621b4435552f82161182a6ec813100215d42bd846129ba117aa96c489242a006c2dd91aeaa57124427b4843908623d4a4755298922549e2ba857909ed549690e8758aa4732642af8af0aa4315dc43587110366133aa8fc9191109547600883d2aa371914488891311ea237c1fe800112e952ee25794baaa3301648d75439895615dc2bc8489242a16d4a1c55178ee64862a8ac5790af652f2a89c5031875211642288dea8b716c4a2d55118bba49a2a87cbf3159614c45f8550589765412263c5dd098d54362ee950b89720ebaa84c5bb05d1261e1588986aa0f16fc2475483a906238aa82c5750aee1582a81c5770af65406057865f0819134637582ea899f1e7c2b3441389a2133c20a841323ad53fe25d87de81b715dc2bd8407080a004c2d9910c81b3036406d883aa9fb25e43ac52eda5da1ed2a7dc217043e53e6a6294f7a81207baa7ac5e323a153ce2bc8577299953c62bc85770af60f441e985b900321032a77c33706ed53b62988a86a9d70c7c19354e9a98a539ea0287dca9cb15d42bc84fc90db21b438854e38a5e2a3a985c0dd261553862bc8577190614bc64554dfa98a1f72a6ec6cb044a085c2ee93e324d20442944d289072126260258988a9b720a41c55289a5122342a6cc3d307a200442d8910aa9af04cc24754d58bbe46aa694c5790aee047409281231a8634a437a848ea9a71d3427c54bb8af215dca674d4da97635328f0c13123c153463749214a99f04cc24453d78dba048c1d588d911c6237c454886f27ad53361d091a6a98f177c94654bba97652fe13d92a8a97752fca6385cb0752236c42094bb299715d42bc94c98e9a13f269bcd37247a347aa63c02f1a3653162ef9308a98715dc2bd94c18ca61012a5fc5790af60fac1ee8ce11a6e52f602c83d2a977172c2bc857b27de34dc91e8d1f0bde18841f583d300b233823ddc81d0f7552e63988171104a0e444678875123225e40c884d907ca1d62a5bc79b03620d32977c81f0f0a4bba950c063254145964179164a96b4d4430f5463a73a518a089c20f022552ce028825ca8e70254a3954958b5611da8abd157292952c63c78520a95f140c63c54ad8caa1a02a55c6550cf952a63a285c2a94f194c20454a58cbe102aa51c58b08bd528604a80b88123024441d549f89fe525c4198816a93b15840d38568a93715842b49499834e14a2a4bc4ff0e7a13daa4ac6b10cd9524e3d68540a92317b41f2804d0789523e04a864507f547ae32382b123d552361838276a91717bc9bc548987da1ac430f5487899a13daa42c30705d1520e4378154a9031d3427d54778e924e92a3ac0190811444604a864522220fea8fec37523f9505e00e80cca7bf144490d53d792be4cc616e892f06be1c428e5c825071a22bc3aa4ea5928a25dc3ac4ea387064f7a74ac01d0191392e3b991ca9c5308bc9984dfd8bb61caa6f8c00b05b9370632986809b07191c3384d538ee61ca26a4c7730e4d34be4128755072222be46a897e911722bc4454d2b904a0e42691d2450fb934860ab876911be0eb268bc50308ed213642688e29a27238489f4cdd9aa6505c138824707060e141c3947528ee348c17282e727ae007436a85bf055633746fe8d831d2a37041c9849b0c8e38a414782911a2637c47514cdd87060e1417385b528ea33748e88d1699bb0e0c1c282e505ce16d42df8387003a0aac36a93d71a46354c66e91d11a5d337625291d1072609c41238d2b1a420a3c148864719ba35246f8c9810bde48aa691cdf12812348a6a9cd530ba2173469794091c95354e1c183851bfa173ca058d5328123a92a3fc019019150ae018942aa8fb005400e80c6a8f7162c08b5479870a1dec1954d898ba63622a3bc383070a502a6fec2d51bf951d61c1838526d9248e4918190930f191c4c354738a060ff2a38c5ed0d620f8430f546f80f2482430f49598bda187a42dc95910b6511288bd11707f5226e44d885b280551b6374920aa8d71b3c31a546983ca0332a33c76f0c69) (ReplayFast.packedGroup 6 0x17b40dd8ce70602179c6cb8285251a142c2da954f05ea0bcc73785051c79142e14293da8a13006c1744505902608946cb8e2d060e0ba4173801b066e0b3c13c41bb8c0e36cc2f685ef0a0a553c70187a307d600a418085eb0b3616942ba856b0aee129417983ab11b2238c46f890d10de21544af8e3d29e63a7c0dd812508ea054423b81b3033639cc307870b0f3e14dc2b38e62837717bc2f685052a9e0c041798e3d29e63a7c70187a307d600a42cd84a50756236448685a5028a11dc0c385ed0bde380c3d185052a9e0c0425281451a6e06142b585eb0b4a0fac014859b0756236448682f31c7a53cc74f847509b22474443891911b621042f485a70b520674284850b1076393c4a394c300d61d440dd86af0c4938f62bc857b25cd34de1f580290b360eac46c85ed0bde169c2d480471076034c04794651a6e359e13d91d28a0b48c42f685ef1c061e8c1f580290bd6166c2d285a70b5215e42b5857b1c8e38f474e8491097612b41d58e631d3e2364092890d08ea11dc28185051c9e540ca738187030a136448e8887008e20ec04b8d66a9cf17bc2f68e9d095a3a7c25d8e630b4a12449188e471c7a049470187a307d600a42cd83ab11b2243423b850508ea238c42a886f0ee617ac2ba856b02a214c4739860f15493a76a8b92309ce701f403d822d0092011ca8f84d89c0717b42f78e6f0bce39cc2f685ef1c050c062f785ed24620c043d185e71ce6380e6cb82831e1d0c062f685ef1d3a0c0424884a50936553ca688e9e860348c42f685ef0602553c58dc77329c90c062f685ef2462179c2bc857b06020fac1e88ce71b2e2c4e14780352aa10c0674e802f0bda17bc91885eb0bd2166c2d285e70af215ec92487510c1e0c041e88d96860300bc1d588df12be1c4492485790ad615ec91e82831636251c45c94af1c060c041838b12a95f00bc1d588d91152048c16d93a71f752c6e14185770f0a2c6aa1ec8dd12aa19aa973ce03247a3632918c5ef0bda39ba74fc5790af6367491e8e5e9d3b181c6d94e8d8bca49a2739c5790af60f42673c5790af633f491e8ce69cdf15e42bd8e1b247a363a69bc5790af634da734c5bf0b6a1a0272dc0a3054d391e3b98e469caf21544774e53892652ba723c5750af2130c27a4e31860e0b9a6d9c4c71ab934162ba8577097a158a263cd05098e079c2ba85770ac612f46824d4d902620042ba857b0d96117a263cd05001a346c25e9405098e35346b5c1e90115353640488010aea15dc3ef85609a6720f48b444c79a9a131c6994d478492171ca1e4d05901220046b58d5d29ce35746b5800d1a0a36cc6a38d510f5a50146aa4dbb8986549a6d9c03f23ea36cc6dd8ea71d3e1ecc71a4dbb9b761eb43d88d511b6638ca6ddcd471d3a1ebc7188db383ca0e026d8c2e9069d34166828d5c9af706346b7d2790719341698485b30b6a55346f485770af610142bb8ddb1a0a378a6b5c00d298a502468d4d058a06324a325c4ad29a1003600694c30c963572371c4b129a1192e682800d0c961b8a672d35123e11b8e6728def0b8e540ca6586e31b7636c41c994bb1b72124c8ec88df11b6257c4208d6b0db6357a6b5d5031bde370c932827b27de53c46d94d679b6648f46c34d5f8f5a1c2a6acc32f112d1b8e6728dd31bde3394a5d8d591ace171c6af89430daa501474b84930dc6225c706832f2a81359e6f785ef0bda5014aa74943805a0e4c32382b10492250c49f915510b22364a01853f23b1357ea028e9e9ab3191c12485c71abe0e4c6ac8e631d1a126436d922b23b1357e32382b10492171c72187a31c8e0e643d686db22a935661c9849f130e45248ec4d05801a36042bb857b080a16cc9844ce58982036a57cc01d02cd06ee2bc857b0bde17b40dd49ad91c62174a22487988be35ca3d5c13102bd00360068d5d0c9712f4a9346498fb6159a2d6c45f1cdd160e20895328a0f0eb4269d355017910560d9856287fb0fac4b443bf8bde012c13e825c82e7172c0b941bb9cd248f46d241758caa0aa20b9c3a907d60f741f38e5b2a2a3412094c23d105648c41c8404fa6aa0ea2006c0b31bde15e410b821f0ad615ecaa3800d1af635bc0f78d85072e02542e481291ace00b424f83ad11b2238c46d888d11ca215442e88411c7a013c1fe85ad0c92192c0ba8d6b247a54546ac8ce500960fac3d5827d107647c403d825f02e61d3c3a88879031905d66c28d7b1ace127c2e4802d075a236447280950166085c10f81ef009e0ff43228d810c9619242d683f9072e15e42bb83dd082a06ec62983dd093e172401683ad11b20efc0ba883a837736146bd8d67093e15dc23584cb18f105d60ba8e3d093e172401683ad11b6210446f89290af215ac2bb8d770742469c6af812703761cc4a5f91f08377135c48e8919110e251c0dd85830a85013e71e849f0b9200b41d688df12be236441e83970af215ac2bb85030a0e35dc1d091a71abe092c36e89ad0e9e1d4449f864907e2252448d8af909a6135c1ee804f07892be62ba85790af632942988af89c7b15e42bd85ef0bda356491e8d6a935b1b74385879f0f620e046b141298af215dc2bd94391aee140c0948d6b190631b41dd8c3a825315e42bd94d8801b00342609526801b37a4aa38def10122004a5d800d0726172c01681291c7a39cc73e84930db60eb446c8e4f127e)))) (q (q (ReplayFast.packedGroup 6 0x21d445c8979060606341798754ab8708fc22f8118ab83053438382faab7f090c22f55bd90321c143aa55bb8e6605bc8eb5299846a10e494c55b980ae015418f55b7904608dc2c455b5869e0ddaad9c84d1b2156c6480897c818b074c06255af8f0a2512ad6d14912e923b644888ed22d156ae2c587dcab5336941c055a789724b72ad2c0a103a60332ad1c245044d55a60099568a79f4e9c9e7838c878f236441e83c6ab430cf405592daab3f0cf415455879046561aacec38d29fb53f4467559b847a561aaccc0a30595497692e8588ab2f0eec26c55958e661d520e2c18d04020712ac9c23d253156461108110a1470f941f590a2a53320ac94c5209a41201e2ac7c5590fb95636026957aab171a942324d959b2a2d2a0e5c1490456072aac4d39d091d561ea928588957f053455f5585883a19baac1c4bb09fd56063b984fe817f1ccc3ac40bb817e000405d557b805255eaabfd22b227d55f602c9202972711045c9557ba8b201e2abcd21d0b1155de4bc8964aaeb038c165557391c20ff2ab8c70520b955be071956d847e0462ab5c0a3019155a600c8084aacf083c10d8110aabb5574ab2cb8f06ba2d92ab1c3092ac304d4174555f869a4e2c0d680ccaabb2d4c1ac8b42aab7042c01880c8aab308fc0f65557883a462aaaac17125bd554e02c83d4aa9f1b74aa6c12305b954d6a5a83a8aa6300fc126552f81c654b611f8110aa43048c16d42ed8b6a16c4183948d00360bb2731c4491cc5547e24e9530a8c7192ca3148bd8ae222f292dc23724b5545e32b840a85c7170417149978b9e265a780c2391e01357e2e68d5e860300bc18054898b8e522247fc44111fd4c7e02f931ea71308cc9c452bf90524afa970c44725c148f62f9923c9a2f125c68b4d918b9636428b2c38322c9545601683aca8e3171ca38512b8b9e44aa97fc23925fd4a0621d9280853b0ac414e53af851a4eba783c17d1e0d3a063a48e80a9170d9c94d53ed84fa522a9eec4af27d94e36120938ca68708bc98051d984824d0a8e3c39323b126061c98980898f050426344b7896e4f7287fc0e5238d368e2bb90fe81b7036c6d154f1841e086c08b54e786f253761c081a5069d534e00b922487fb172c1fe54d1807a4a12a64cb2708822cba14ec0930c8e0a72a4ac511081551ce96d82a282cf00fc0f48166a8a3449c0b35439806605929d7c5d50ede489a9d2c5f30bea205a963c555258d0c0e3998302a65b176414b52e78146027c16752c788f64a360d38524a4fb01d49d1524f80c20f4a924c219042207ba91ec64f0ba6170a918c295011142fe2fd83d4a13701741134f0d9e1a285421e8c6e9e1b111c21c8a0c9e133c242238445142d3c2650a844919293c1e134831c9e030e248c992009df708fc07082269df33be477d8f0d07ca3c2277dcef91e0e3bec1f08f009df3426c77c50a9851e022284dcf0d21363c2277ccf071df1426e78683ed21353c2678490a89e1b0fa478650a18bde0972786c3eb07be42fa784c3ed07c64282783cf091e1a0f747834f0987ce0f6c78451a7852649f28bfc6ef05d5455e2bd80e5044d450611a818c9d3f05dc39b82d709ae493c98d4e9d873a180c8c74e81895a4e9273ec22f047208d44dc4e73924e2442737c65f015e155c2054e638d16035c46988d110ca24044b392c70201393e8e982911c8f50243664e3d8d3a170a716c599041e084c29388071125380e415917e9b8719a440d86b69b4f028c1544da58ffe201c3ee4da18486117408b4d9d90464e826cdc93d11aa45ea6ccce7d2a06370a6cbc28325510b6e36e82da9b2b208c11b932d275d36461ee92569b1f15e42bb8531190536362bc8aec9a2f049468b4d8b8af215dc374848e9b0f15d42bd952e9aa7532c3104d37a742347e48b8976928f117c74049438bc60a0c12947a39636372206dc6071b66036c6d38d3724321dcc6c740db9a6e54a42b380db1b2a0f7430387a30b960eac46f895f128e36742ba85790db6250c3cf94d30e15250e0dd89471b3a036c6ca85cb1a6e1b6c2ba85770af615846d08e531b32540ca6191991b0e36944a18d1e9a6f54a42b380db1b2a0f7430387a30b960eac46d884111be257c471886f128e36740dd8d371b4212ec6d38d531b4a362c17a8d9125521f6c13d94510cfd362e36d85752a41354e4a38d9d2a52159c06d8d9507ba181c3d185cb0756236469b8da10976369c36d8d531b320e540dd8645134e24fa6a9c567072a06eca8194c31b0e351c6d24d37aa52159c06d8d9507ba181c3d185cb0756238c42e89471b3a15dc2bd95351b32540c20394c32332361c0468da51a3e0ac48a04ce78a065254a3940db8c0e53744a38d9d01b612fc6d386db0b9212e46d08567072a06ec2bb857b1b36339c6cc95032a6e361c68f8249080a530c31f8da50562455a673c5770af610442818c6c81b754a42b3857b19ce366c1f080db1b3210446224ce78c0e53724a3d5290ace181ca1c8d950b961e8c1ee94391b2a15e42bb83a1234e36342ba8947095a369c17986dd299249224a3d4391b2a15e42bb83a1234e36342ba84f529a248543a68da70daa0bcc924491d851e021a3d1c02f1b65183e2f18d528b531f6c1c045a78af215dca9645678af215ec6eb923d1b1514161ba87e08603126c1d641bb8c0e179c2f785ed0376339ca8c8db30bde) (q (ReplayFast.packedGroup 6 0x1f72acdc7332b355c0e7868a00abef0144afb570180620212acdc8252b355bfe2ad92f8adfb083c2cc41c5845605240e256fb86d65672b7cc7332b3950a60089428ad03201c3ff9680adef5a0c18f56f583e612f40f656b1ad6213eab2ac807101a59527bad0771eea0bd482a56f3845e5672b78c3512b255bbe09e947686732054409880d063e089cb018338addb176c33c5603902a204c09a9602abbb06b4aee56eb8486039422c8116add30c6c144831eadcf560c3f156e5851253aab71c1390e590bfe0b782feadc30394217559d904a5672b6fc0e100c9572e41295caadbb017cb5f56db993a14f457942ab8cb20aaab6cc5d52ced5b5e00e82eaadab17ec1e8559184225642b69c0e102fa0192353c5b10d4d413e177904ea09b41747b882f3209922ce45988cc981f05c40b78c0ead0f0844b4356d182e259a22e0c1310b815b3e2e996768d4f16cc35345c18b824edaab8c3df17af173cabd4add86ca55c22e0c5c105d12b4656e8ad106ae2f5a56ec36306a62b72b5fc815100e204c3ff96bead9b195c20456cb81ca117ab64c6eb23a95b1e050809f044d5326a6489d6ab43205440982c7059256828a7c81510265a9cb2e914ead8b004400980f080bb01741ea560d8e620eecb0684d8accb0284b3244d788d6135ab61c659054d5b060558226ad7f484c13c56bd8be617f414b56bb839a03329a4c20f26915ae632b918aad6f004c15356b5a34e0452b59c54f27915ac62ad93c8ad5f15749e456ad8ab24f22b41c2112d0526164c287b8ad570facabd56a98a5e2fc2b53c65905495a9648d88d292670d9c0a585351265514ea298758ad432064b5056a38cd22fe2b50c22b02961c0cb48569f887231c2ae2c16f0e665712b18c01723d95496b1887312a495a761b19380a9a7534c12a539391aa4e4aad5c8070ffe1af4ad5569b8faa1a02b4cc23b08821622b4bd53b052d5a562dd85bf0d4d5a4e0a48363126708ac499838c8a7f052c11a836b0a7e46e4499c8cf11a621d44408932ad2305bc3999638ad1f154c23f568da336094401a8114956f2adc559835716852ade1b18353156d5a2e18d831902fa09d2b44c35916a9578eb108ab4910b578c442568784420462b41c221022d4876403880d05c25a0c18f48bf846e58c490e8823117d220e29f88828b0b20641188584ad0b06641ad91c0ad0708641a756818e321f72b3fc14b2c7122b603c8853115959f601c815eacf7193c33d55e78cb2396a2c2c3710b0924ceaf3818c8b0b14f438289330b0959e67bc858b1ee959de2f98634aceb193c33e4e3d8d4238f2b1ec2332c7959ce40c87030ea959be0c0966f28ed59a611a9668ace305343839638acdf1bd418f566d8102095200bc01704a959ae13183212be559a60a483631af5599e1318321052d4e7e1d086f50b8522fe45f939f269e02fab32c1d501991fa601880868eb71ba439447578eb61fa43ab56638fb21c9ab30c7310eb147deb1a86cc926724d4499897912e21d543f791f6acbf0dd43ef565d814e0a9ab2dcc6718a21c1c5f456598e0e2fe2b2bcc43087231d2b2ac5292ca70864275527d82de49f247ec0dd02ee23f2441c7b71106071ab28c70917ed593e0088019047e0332b26c369237158a64bc89710e0a58a247ec3bb0e6e23f2b21c4fd2c8613fab22cb6f2c8a2e22b25d07320da0f748305649895613aab23c36b1581591621c8b80ac8711eca3b525fa566497ab20c5e50bc642f2ac7c7212b1d58fe2ab92a6ac7b01c4b0a563b829258e6a298754ac6f0cdc15256358d321182b19c0b5158d58c64118588ac5f060418f54c98afa532296dd59925b558b6b17962d15a158be0a4814b180158b60a68afc957f58b455f8ab2ac5b05240a58b4893cb112c21f89e4ac57209caaa4e57809a4fcc72b8078ac531ed43f787548f7725c43dd48fd91fa1062b13c7e92b2d58960b79604ac4708fc8ab561582e258548b0d1610321588629e836b244158560b8961490a305bc181483f80f2214441f561f8a4e14840d5920aac3b0d84ac9561b904622fab0cc46d1d3d21ce0a48872ac2f49e48a0561587761cc426c48bf846e22fab09c8270b1158460b7818c90e708ac439818cac1f153c293560d840e1062ad0d5a1044d582e21c9592ac1301349048958ac0f449c0c1560590564b7a6b7c23502920d8c6b7818eac0704e411355ff81ca57fab00c73302de44e2affc0a1014a455cae4842eabfb1ecc3d7907eabf720ac96a539ba73613faafcc363244157de2f883c8abeb06c40d4848ca26f064489b8754abe7060418e55f1897a35aaaf7c01b01094306381875a9e2b3c5485c83df218157b640387ff2bd70dd43f154b38be252caaf4c1eb1b4956fe09c833883270444adf8114831305240c4418f832607ec0c755e78402071aaf2c4f30115578e45c8302a6a30f5407582caa347468c03186a5217d47c68f893510749578626684fcabbf13fc27e84a909d557760d4872cabb707ac1c052d5846a4b52062c0a10189576605280c8abaf0a3c8b555d598fa19a464055d38cd2310aae8c1b1069d468e031827480fb468c03e55cf8cd22cd2ae6c04b2af556660739598a79f209411a93ceab9708d4ace558f900e1ffcac755a18436568416555c980c2138c1eb433986720baaadac1eb2b69571e11b873302de208c2c489352b8b) (ReplayFast.packedGroup 6 0x233c469891912724ef4b4c8959223624eabfcc5d30c695fde6e48dc722791ce639d87390b855fd61c88207119e5fce43a9376a71308e49a29388afe320cc92087390e2a1df2bf7c46926c54a4e11c9292afdb08842195293a5260402bf5c4570d3249e641b86d0a4ef01bc9d1927922f5461693b9184a6ef08cc9bb57e9a4f25ca22c4c8270b115f9e2018434afcb20b43ee57e38fea1ae22c4c23b08961622ab6c23f08b60394ab68116afc308fcaac97df8fb607baab6d56d08b6039487f8699112620bc36786d1285a17dca118da2aadb116c072956c9b83039487d86cf1b82224a2a4c4a3227e5d5c2a457dd8ba224bc36e886cafb7038c6d0526d8d1a035493657d987a25b54bebc5ff102d5f569d2863486a74f441a957d39fee3fec3d68ffca88f368c3c794470fb95f4695082d10d4a5b52865c493093e432abe7c0212476015c168557784725d8a9e2c239071d30a630a868d2aee4f121a9c35318513e464108f90ac1b1a2c41086150d7225944b589192c195f3694980feac1b2404b0657cb8b7618d2be4d77117ab2f545a4835316d12f561b0835517a95f1e30a87589f373e6c85d57c5af825f0e5a2836516fd5f061b0836917d15efe2dd805caee35dc480c9045094a3d9abdec4a1202d51562d89454aaef55dc35c57bba0320fac76e54fda9fa0e42bdcd0192072126c7b357b780820ec2bdac65b08095ece345843b0d715ec62af87e4af5f201c3fd86caaf5b201c3fd979f0d955eae8739004af532094bd3c23d1e955e9640387fb0d9d5e8e3168627231d4a3e1aa829b10521a34bd182c103fa080c94757a39142464446188cb066a07e494a57a192022292bcfc6290c5e463a95dc82925760e2a0acc63302a720cc368400382b2000c0a9579d8be6519ab99c1bf03863d6ab25d64b2e66419c1ed906ea63f04d498f520f847a483a92cc1e724b15d36418974cac1f1e3cb0756cf8d765b3ab35c73f2cd559be3a4966eac83177cb2052cf8d224b3ab1fc78f2c7d57ce3a495f2aaaf195caab538786ea4e1a209c5730825212e1ca884aa4db1124936579b9ff25e667f683dd1fdd5e469108c3ca34700c408597908bfb17f48d1579780625a0abcacb292e9630dabc9c421217d5e4695580ccaf1f090c2cc49ad805a26b41d4578d82161b32bc5c0150036021abc1c27f112a233ab4fc65708094386bc190e12d3d5e2602c90beaf0f174c33e578596ae096459d5783a1c23252a3dc24328f55e061ed83e721215dfe2ee93e2aefb0644bbdd27907115de62fd84252aa55dde02b975aaeeb1504babc92711b95ce6b9c8ae09a6734cc46c522386ce2baa7cdd0cb09363e6a8afd75722be488abb9c5df04a15dc6bb88f6d093e3d72bb8c4a30942407abb7c6bf02295db635e8114aed7090c22c91a8aed3038c08857678bfa09ca93fd27f2e511ade35b9728aecb3b3c7fc827d1f415c867018b2ea4ff49fcb9057638d6e4a52bb0cff91fda0fac7674eaf80ea0642756cead07ba3aba553c61b0c322a9aa5cc23529715c96b928c3e8d6f49fc35b543b813a50eabafd239294d3c4624f84931e215d7663e8c7b087e31a27bbcf731ef612647bb4fbb824a126c7dd575b8bfa09d283dd04b094a3daa760cec1094a126c83d4ec1a0d612748314eb9aeb63ad475c84991d815d6ebad84a509363c42badcf05093a3bf292cc03909664962babd75724455d667b08f671eba394c7b25757893a129480b5417802a505aba0c6db0e214046ba0901520223b4aba0d74120220f6c76a5741ae823b62808c3e307d24042622cc4d188a10fc6255755aeaa3b6481983eb20295d56baa83e707da3b4abaacedf07d2406aba9d687269204648ab805ca7574eac76f8ed507ba3b4a9d5d3ab07ca0fac8084933986e30ec6208ae116de29c44128932aea30d5cb7c574f8d3a460cb705073a0c23bac1f59072ae9b15642cc574b8c36186464d57499f0e0fa475e5747ae8e3bd477783e71de55d1eba383ed07d64212ba3d08907d2424aba2c2c72d8501f64b4802900f95d0e01784a523495c1e026804b1f4d4c5637a97068173191c1588093262a02e2ba0c3df20415cfe7f68fef07be3b3a94bd73f252e406c1ed9022ae7f405481083dd20655cf626d84f6ae773f0c158900ca1af0ab486b8fceae732bcc21d8ae8ae6f14c463c4ad795ae0d9c1ab8b6295af2ae41aa8ad6ae6b052c543564989fe592427e5733ac960f9c1f0905eae6331f429d8af2a18b11b4862572fa73a1222b96c7312b395cae14d930a9f23185435c4f859f2212647c2572990520e42b93c4eb09f95c9621f8c348d6f20a435b572386ce0e228afd15f1ec94a5e1f083e720213d2e94b917a96d70f7c7a54adb96d62b6c1aa8ac0ae4320a435a571f90521ad4b8ed27f25292dae1b3835716d5292e1b3835714952ee6616829b17715c6e293848e947708f411a822f14755c6627f847d09f9580e40381a92c060d3aabcc4b9281922be45793908667208cabc8d9c84030c0c1008332ab7b154c3ee48af915e56f2b8bc05104bd26164c292faae2b15643f057138aa24a9ab40c0d701aa2f0aac7c5592b1e5a0491240c78076031a9d0c8af274142de855858b216d4e4e3828757272625fab88c5590fc55c3e4bb95bcae1b580c010570b826259f2a92c8232a495c26a3e967cae0f04f424657058a9e))) (q (ReplayFast.packedGroup 6 0x15b421b8e450a821eb4720910f09b638ec22683ed19ee5de46458c85190e20c4364444d9bf2000448187ad0d6217242f285730ada11344848905121624a44a9894f292619ac25185a31aca187c01f827b04a10e6e6fc800112061ac42b9856d073651044748e368737241c6fc8001120617941f083ed1c6e398467d854130ba0e6a483cdf90002240c2f2890707c20fb471b8cfb09720e6a483cdf90002240c48395791c6d241e00086b10ae615b4474c3c111d2241c22649038d62198c2e48607086e0f9cc2b985b1206241441e88db1a7244fc1d291b712d2127c24c8023005a3504c3083a50932127c4b4856d24b24f74745983f1a0d4f76052839f074a127c4b4913f09b64f746bc8d0b0266016401053dd8ade15c42888c82a4b31264c208e5c98a715bc2b88c529a730f841e0491d9c7a10b421980a501da0082227c6530b85000600085e528690fe62f2950a800324746fc85c90ade15c4b598001089e00b41fb9849075239e474888d907f220f474d83c10a22399c26d8c82889f2474b5980011bf21724c218d4f1d220fe474d84a9186e129492c8d7e87f3172424f985507490fde016983711e20ea2000c5e51bf215cc2b684372e260004227844d01e61aa433e863f0b7e194c1fc80cb23d20fda1fcc56f0ada4aacb1f8c8c87ef17242b9856f1a720fdc47988e511ce2364c2940018b9215cc2b78903120a20f447288db07820ea44b4913f074a008c000802d093e12641fc93dd0cfa6184c278d41a8463502c27d285014a462cab680c8a847613c69a8cdf0b76508ac30cd391cea39c492c8d6ca7bb16fc3298e711caa4f746b657139bf217242f285730ade15b4340867f0c7e16fc32986a9089a240c482883d11ca236c1e083f7227e0e9472a8d6d09324f7473843ff8ae615bc04e864d07fd5ace726891d2d66502469856b38bca15b461e85730ade5acc328864f0ca630d461d84312e2647a2b59c56f086e19f434092ab18765acc8f454258b7219f248ec3e707c217941f694351c6e33dc02c8035123a384a2f2c5e52849617e26d8e64a21f1914c1c910f0cd560bec1c982f292561762558e5cb0b715cc2b69839089a616648288f2b09b20cc364583f987a30fcbbc858d0d915096a128dd0ae170794b8554259bf260fc2e2984d284a177cc2c802f30b6127c1d288d930aa2434238585b8b6a171474d8d7930ae240c482883d11b60f041d28e6109324f7474558598bbe60fc2e298490752615646c88db107a24141e098571d22615473358578ae615b4358844cb0ab136cc28c57118715096c268df9307e16d42e285730ada509401698490752236446d883d11ca24141e09837089a1ac42ef8e911cce39e428884db0952121aa12cdf9307e1714a129843893211c448988df074950962ef8df9307e6134c2a852b0ae615c42b6984307825094252913f11b6241422686b11d22399c26d84a918ed610e2d985c50ae615bc2b688e9107a241c47a88d9089a0ea4358800107f2610aa12c5b50ae615b4a12844d0d623a446bf93dd1ccd50962da85b30b8a15cc2b78903120a239446d83fd075200041fc9851284a39c49ee8e54a84b079c2d99424b0ab16d42e285730ada177c6a786b1089a240c482883d11b6614e1e0913f074a1264c275425a84a4a1c68358378ae615bcc1b58519ada50946ba584f9a8234649ee8d34b09b17646f6584b8966486a9efc4b327bd524e2b7856d2925612624c83ab247e11c2c21ce9b1a9e39e4a128e9088e315bc2b886db08e160fe2db85c50b6215bc2b585710bb237441f483e707b6343466d8e652aa6572402c942109b63a3c24c86db08e2244c46f984901ca0eb489f8023005a35f46a59843307d61260428023075939ce01a80848a8315bc2b886db092a15047398470b08f079c92245418ade15b43d684950a8161160528020b0875b1c0849700b07b15bc2b884990db660f44ba5841893e129473092591ad160fe0108109224d60f691f8470b077027c0528892b07315cc2b7864507ed0f062b98571078160de04a83f8876700dc1d95835837e11cc7398542b06706fc2a144738ade15c40928472b0630fe4c17c8e5124960b60128078a667584c99984d8910b048408f812311095c0eb818c3d088230d2c15c7150e3638f2c14c3850e7e205ac13c69b02b15f6e41b927508ba5f6c8b390fb235a4b9c8d194aca4db20a493654a5815e5292898c45b01c644c4c10c0633041609631686270b85436e39e877c9faf3f5c63d8447088a283c87f8c7c9faf10dc7eb8c7d0892283cbc780e50ffe10ca7ebc8370d32166410984329d2b005474a4fd5a1b609e2763d511222607ba520cfd51fae0f9476349d593aa01c4520582394be01bc4f758218c060f52c0fc07500e626f2c0ec70516f9606e19f9374b0131a6c8989809059960662dc85b30c71605e37782e6acb7596cb288bdf0e0a313ac0ac01901ce09dc89856518e065942c09c6f10dda205ac08c741102e1bc4275580f99022fb43828c7eb01b1774885580b81ce0b3ac04c0e70551601e90185f700ba018c89858058522058ac01ca71140201bc590445588aa600648388dcacc71b9c37288168ee31dc4b3157ff84724e8641293a107215ff62f1872aaff71e441a751bb847246ea952c239087a4a92b4cc83322cd27fe514835913fd0b0e06e82c2a237) (q (ReplayFast.packedGroup 6 0x37e42b889091c5a153c2a68c8919161c0c63b4e2d8ade26ae2b88c829213240c2b785711906114c21b890926c238b2484d49f120713c422985e51bf210dc9ee88311212240c4d58c4f8a9e5bf4b0749ab8ae615bc2b589ab18da10b444984e10796088c8c788169213313c2f284ed075e4f740008df90ade2424724854f093230ec74783db30bd240e2b9856f2cee5b3c34c8da5120631b29eecc4f09e237e47ebcfd72ca2327a8dac42d1126136c1e5821b0f2614a27ebc7032cb13366b2a842c8f271e4c3cb85c2989f313c27884ed000210dc89c854f0aa231fc3fb81ff19025bec5754c4f89e213b463f800109da13c462785e5075e3f5ca358a82923b1a64449445388a6520448e84ed09e23362627cc4f0fee07fc3f694fc99b333642f283af1bf23f5ca1191b5151a1c1c53051b583fe08243f6934503193f5e00085e50ae631a461b8c7f15063f5c1e58cd10c6a01c49e48a0e99b317941d780011bf224247248c3718fe514c541491d8bca50d42f2839f290215b422980011bf210dc6e8891d27ba15cc2b68c6f0ade3234201948108a60e7c2f28df90ad610dc26d84850a3a11ec2418c7b1c7a508c24f84331af233646a2821301ca46d49a58d0a923b15cc2b68c6f0ade3234a5484db090a11ec2418c7b123a508c24f80391af152a62b693dda7ba31ec24c849f1d154f762b684ef09962a2464b814127b952062b68571190a10dc000949f29024ade2b8985118ee13cc6448a8519a2019c03892b714215206a4f8453073e00042f28df90ade15ac2b8843709222424a408c83191230e420088350ec61664bc78215142211246438699304a1e4c40b548189225202a4fc5730ae231aaa35ce4928a70fa46685423894a128c72253dd8fee07fc10487ed28a544e6276856f0ce632dc54a8c4919a2019c03892b7143d443e73283db1c913c3607284329a6b136c6b449099d32127c2518e491afa010488645198ba26122229c4530ade15c44748519190523a62b8856d190914662298df90a9a153c2b88c7719161c245f74453800217942b7856b0ada10dc47484530a3234d4202840b002602a48858e4919aa3c34219890912093c362b7856b0ada1ffc40386992faa34e62788c8c9a6b114c4748cd6999b59dc31a85f70865146622988e9199a146466bc0ad081533463fb81ff04121fb489c4ccf901a10942754ccd88a615bc2b689098b1e323228cc45311d2101428c84db086e242411188150865242628c84df11d215ac11380a92929146622988e91bf215bc28c84bd080a242424c8c78921315bc2b58cd7120a39741ed8c3a920b138c21382268a3337e422988e90a3119ce2b9856f0ada329c2768ca08a3315bc2b69183081602a428c8d75094a32342768c788a33174424c84711226237ca8a85d10ad63464667802f044e612427183db1a69114e47480011bf2144428b85190ce6443c201845309da163c2c684f10aa22414747849908e2244c46f946b00023a3c66d839f0bca15ac4848683044e109c21484eb302252a2484cdf90ba2000401180333092241e1f48d0c920b0e7c2f28df90ad624144a98907004600cc48497d50d32205a484c5d119ae33341f49848920f254c341816109d604c42fb8908920b0e7c2f28df90ad62414252913f186e23641ed8953121a11c466b8e5d084a205a482c56b19a2241cbea4453a21e37e42f288e90ce614641cf85730ad615b421b93dd092212f42778555284611c44878913120a237c69c86a9293e568c668845312a63c32ad1c6731bf24f74248942308e2244c46f913ea93f37e49ee8491284611c448988df097a0004a3586729a7300042f28df9086e34e4a35d13f1af934e631a967712a634e2a11d3dd0aaa13bc25e8491221e37e433985d10a321444474839f0002179421b8e8f1aea00bc4a994230c6a59dc69cc5f71a71508e1cf895319ae15ac21b94231e1b03cc34c8f0d1a71508e35485730ada0eb4c008452a7bb37e43398511121612646f052599e1230f2887c9031bf1242637b85c28ce7145c28888e9073e00042f28df90ad62424248950b1c923354720849d1aca19cc2c684f10aa25f5457c8409120f1a644834af980262be2339cdf91206443c6fc85e500021444484950b1c8212746b28cd51c92124428b88e9073e15ac2b6840312a649640198cf7187a0f8c71b84250ce613fa92cc39f12a61a0c27585f7084a19cc31a510f9212124428b85e51bf20ebc4818cd50ad61a64a4f4f0d89c6109cad149099212242c2a984ef1e19254e2fa89529e1b15b464b8df919321c145f94d39afda577a483d3a5120d254e3a085c2921715b463d49098a2e23a41cf80010bca37e42b584ed0b1a13c41d78e4919aa5f549d289030d32241e98785c291d337e44748401120715cc2b68c6f09da153c2788c6918ea1c0c63948e98cae196c2dc85e511d2240c1d786a9000217946fc856f0ad6240c226858d09e218d466d8e49102e137463c84991d1d240e2b7856d09da3232474c56f0ada323447486570ca616e42f284370b1a13c4a3548e98cae194c32d80010bca37e42b7856b086e336c22684ed0b1a1b2440b8cb509ba3a3c1d784991c9111362b7856d19190fe678697028737136c2548511292a16fc2434001873637e400089031ba10e6e1fc9441073637e400089030d62198c2e486070ae2) (ReplayFast.packedGroup 6 0x17543648c4e884b2a8c4838e4882c304ac1098491000210dc0b084f10b320e862a7872682c3058421b812b073a0e842168401073e1d14111856b0002598c24880010ada507c2e185d508490e8640284e7084d0e760728223044215ac21b881707420e741e580010ada10dc3c985db0baa1b2492c43a189d6146c216416182560884000856d101a1a8434e842b09d60e84374816109e21dbc48284258f3a30f20b0c80d0256088421584eb00021ba41d084290d321a7435080e5043610dc0b0938d2c1e5b64482879d14e22b8429f8c4282c31a642b692588257058409584370c261244000856b0ada22ac26d84e1084a224c61e941f13a21dbc57f8cd51c92598c22786c91c9a1ac464a4aff8ad60f9c7478cdb0926205c28b8e9893a315b40008491283e30f464b87270ada45c4616856b03fe1e3c6d1881715e20e1466a8c1707ce5d42212c49102c213fc09588070922058445584db084a10dc5509499073a27440004aa387ce0fb467b49d1b05615a2455c0010ada10dc2178433187a507c455876f0f3905862788491000205843934877a26e0fb4ae5416182c20004248812b283e13c421b938d0df21fdc0ff82090fda153c4848599041e05a426d843311562b84b3f8a7082c30004248812b283e13c421b887702c2153c2cc820f02d2136c21988ab18810586278816090ef13c421b890902c312443938000825710dc30980010ade04ac0b08893085e1a7434c839d09b61134278890510ee3242482c5e10b8521de00084f12db224142b788770c2a323a43bc0010df21fdc2b781ff04121fb472487531d1e0fa44be849b10ee062c5434161873e04ac21b84910002507c0b084db086638f42ea879d120905860008491283e058448249b78baa1c8a482c56f1875184e35083cb086505863098437115610cc1e581609157000434c84252db21e7688783e707c238da0b0c8ab092204ac30980010ad610dc219879d070a24149fd8e491d1e0fa40b04905886e10cc270856b070a205c32d83cd11560f9c1f68e4119ee274466b89048f3b10dc21983cd1156184c4db83e707da390467b879d13a3163c1218e45010a125c0198d648f3b10dc21984e10ad60f9c66a88170cb6181c271812b092200042b7859928961efc3648e4d0f3a1ac49c78aa3198a2bfc60f96a1198d26de21b843309c204ac000856b136e335472489d1102d26de21b843309c222ac248812b0c2600042b583e9136e205c4e88e8f02c3343424d84931afa3a64019858f120a449c0e8816093a3196c1cf85d50b8526de10a8cdb0b32175431a944b226522ae24884ff0c2715bc2b68d38825700043fb856f0ad607fc10487ed0ada04ac30988ab0ee61dbc6698e252cc60f842128e18915722ac4dac56f192122ae3f6820903fe15bc3fb80010df222acb1c8a86915715b43f6820903fe15bc3fb86130b6a16fc24884ff150e0504248814b00021be43fb856f03fe08243f684370eaa25f443b819126ee019c1f683e9115627448c1976a915709042cc83af230643c47248e130ee207b2095c7f70ade07fc10487ed0ada10dc89188930d3204ac309cc5b09e229dc62e8479ace22f8a095c491000216d4bce88ab0daa15bc2b68479198226d44db84f1198a0f9c309860d025632a46538e3a995316d41d74ca78c8a4c1cc1c412b800216d4bce88ab07da0f9c0958caa9157000437486eb0daa329a095c0010dd21bac36a83e7025511e600086e90dd61b5465386b107ce0fb4655812b88f237fc654812a88f316d49fe412b8ade15c471d8e411a6204ac23c88ab306d32a62b785711952544471d8e411b5e04ac23c88ab07fd32ae72693e51a1d32a66188df2994f15bc2b88e771c123a3c0958479122223d4c1c83ff306e3a846de8c311a95113e1cf85db089d06ae0d58020884f086c2138528994708fc8d44c4f9876284c2248c8e921715bc4858c3b0ae615bc2248c6d01ca284a485c56f191d15369f18114800315b4000854d10f715bc64645e5885a10bc4068453844213aa000c90b08a61534000887b0742179462788e890f715c42b68437085a136c64240019216153422985e5086e23a466c839d236a114c4039499086e242c2a688e919b213841ce8aa11456201c29580010a9a17943f9820503fe15b45788c2d1c7a1bdc5f982d52d0a0d6c87e887a980b10b4217880726b52a862908523100e4d72515c1b12599242e2b9856d0a9a31ba481c5730ada31ba000c54d08a615cc2b8856d121600044818ca5194632ac23d85532961240e481854d0ada31ec27784370bca114c0008e2d000215349cd84ff1216114c2b688070a42154c64c40018a9a114c00085e50ae615bc2b585710ada10dc65e8ca7196613bc62d8aa1198628ac44987ff100e205434c97d51bd9242e2a68df90ade15b4481890b196613bc6618705180928ae2b6856f0ae6329c0728a2b00e23342485c54d120637e42b9856d1216328c2778ca90e0a2fea485c4370bca114c481890b1c5b10b41ce91b49217179422989030f3e00046fc856f0ad61ffc40388150d32242c277847b2faa148473b8e8f097211c4724967b2a363a82485c54d1215313e2418e3c920715c42b68c850a9b114c2b889030a9a13cc62793611c5a31da9b0c437121215c46454e2d9bf21c24481857117dd313e4818e2c921320c4627454d9206))))) (q (q (q (ReplayFast.packedGroup 6 0x47b42e18655059d28f6b168a3d029e29929fed323047e089c08b80c122014f96327865525212e4e2989220955b2c2c5569621161d27ae4f58b93173d4f8e2d99448a7bb1ba424653ad8e2a1c6c2e1536f8486045a9b0d3670cdd4d7615382a326b719741a55357874a17bca5a5355805a0ea29a2c28f27b54c3e419839ea51719549455307805e0ea297ac0e501be102216ec6dd05b94b3601692b98b9617bca9a41b7905e1b42090c1b70242055a95bc7fd1be32034368429f866237c414f528b82ea0a9405382d0a2c305c48b093bca4ab038c168518581ca1a6422d8892904f186441384452309258e417924c8d6b258c35a4003a4aa000a86bc35121ae47ca4ddd28b256e274c03a89baa56f01cc0388a3ea5172c144f0806f149949de3a4962e99cb0fac67283fca4b3144498a489b913647aa918d04b1e6e0ac47e8435d86ba0b5c9b793ad2635489620d9820a37318b439c51b5a94a49cc203441f8152107c203517d8b7616d431a51718bae542a89cc40f292144de13182d0a23b14ec701511b8e625f1a887c16f28ae214244fc89f237d43f634c83cd08651cae2d985bf0e55434e1c18215043a0ddcbef83788cf3174c36186789faf127ca8a42db8a2212da12dc8a9048e1b74091893f1076096c16d4f778af24c3a747c49101165dc2727c5b50cf138b622197629c4b176c33e44c5898a4bd270ccfc11fb60cc47f54e098486029421888150d4257fa6ffc23f03e136f62ed82549b5f208446788d112f2259cbf187589b3b05bc4434d39903e066c29b8e289a1b393c08a4cfb8b96336e1f5946499b35d9c88e86d099ab16c42dd872a84030d741004cd38546029cb604cd18a26121a667cec11eed331ea2d8638998b3f5cc074cc3a62a51da660c32d063932fe11a9344997b2034bbb831c996f194c2054cab8c661b321f0d089210a0f848414ca98c5618c42e14ca79876302c5ed9619184131ceb03822698a720142754c4f805a0ea49aa80b6985f55741b48355185d013e1f3804e983f173c2e585d121a5013e02780ba980b16c41eb4aff8b7216cc31a4aa3870e20dc34d881695431cfc18d4a9da64607b253bd2250d95289e01581bd0179289600e801302bd28761c18215043a53141bc837728125f7a4ffc76f251527468939438938b08d411c89c49387234c49c93b3119e25e448c8875047a162441193bd02e259846ce927727461724026911a91fb1a4447e49b584b23e824d5d7331e2e0704792498395d6320429e8c7a922b0924049883a92171b0c33f49078af215ec09549058366057a45bd35712d122ae24c9515248e5d0243dc03928d121de40f91b9119e58a4466479d824a12743c3c6db08ed080616b87330f0e5c3c45b88c104011c7e3da87f10d6916262c4917d2e511c5e0d382410aa207c2351c53527024ae44c145e58e3e1c5c2e144a7870e1a8c40b439fa44a1b42095c5f707a100061cf800109da1792000c4a7073e000421b812b25561c9a095c4a70256000437c87f70ae607fc10487ed15d22a04634967f18e51796095949e894f0e7c09585730ae213c463541af8a9e05a20d5c1af035510960189844873f15cc2b68c6f025715b425387ed041207fc3fb800102561fec212876b0ae2321427f86f9258e0e7a253c12b106e20d42b88437094e124427692b730a2322430a8c86894f00041d0812a884b109400084298df21fdc3f6875512fe23540ff87ed07211096212812b000215bc2b6876b19851096095883513690e8641a88310e4d0e7e5788a8917e658ec64b439d88a610ca095c56d074204ac000839d097631ea1cec56d073a0e8443d439d894e10dc1ce8aa109b630121cec4a707420e7c10d8429073a201426e8524873f100425383a10256000421b86130bca201c373839f000215b421b85c30bc217542138c7b187a325438f8425192e019c30a8cd1151117961d0812b0ada31ec253856b086e11ec2928219043a333c40b84e10865129e47483a18002129c25d83a1025615c463b43a1894e000425d812b074215bc2788cb718922a5400086f90fee07fc10487ed086e179489c43a189e2129c1d080008bcb0fb489b44a7825610dcbc784a709da283c25384f109da04ac61b80010df21fdc0ff82090fda2a0c63f8071226d129e21b978f0256000437c87f70ade07fc10487ed0ae2129c5128a9d195a314c2798071226e32fa253c4370b32083cbc7812b00021be43fb81ff04121fb42b884a730a231dc542807109e644dc64444a780021be43fb81ff04121fb42b88a1d138613cc2568a05144e05a49dc89ff10ed11e637386e9251910ae0d8879b06950586748849b1c9904ae2b881610ada04ac642416182560584c28812b00021244a0f84370ad613ec3af876f0f3a1094a1085b10b761a84395878f0a9e205c10a859882c315bc4d5812b8ade0584095844d09e23242095c16102561132213c5db0baa1b22095c4910002507c21384370256084c2cc852b0e9a058407282230442000437c87f70fda10ac303875312fa245423c88ab094e0f6c67d92311c31129e2ea86f90ad6129c23584eb0bca20143728745089e44ccbea48ab87d20f8c71b44798fee15bc0ff82090fda11e453b442b825610dc0b0916f1215109e0958213086e16643a6816101ca088c24880010ade15ac21584e12cc6205ca2587bf0e46) (ReplayFast.packedGroup 6 0x62be281849718f162b621f8af30a62323a6c7c5771b1e5cdec56853b2e6d62b6577852d15d555262df85b50cf951fe2ba85770af631b4637853115d14566025804d0acd390e008947e9c03390ca798e009b1f15d457885752a9231ea6c6cd8f1b190ebe1d883af00224562a24c517289162ae2a7978eac9f497cb278274ac0308d44129600a8c31764a3058a9824a126c23a56a9ad522fca974c2c10fe24ba2c53c88d10824fb417e989ab14b05c46bd58a3a4ee0c9ac50c16f2ef9627e21684f107ad62760a48f16b1374fd431058998d1a422284dc0612135625e05a92c2b12b4d2c0f75893a64607bac48c0af0cbe0a9ac47c0ed004162361038190b0b7030caac5461852246aa1e2d461078960ae0928476b04b1e3c3ef56bb81425aeabebd6170d95344e2e8870f1a2625cab0bc80d0ffe1df2987c5c312f618d27c8c14d02e2585c1c448ed8c66616a433c23300e2219c7c844b5808204cc25a81648c4b23b4b7d46238c4a166c31145fb8bf65f5a00bc017261d47b600b91eca7fb005c9fe53ad802e4eb2b28c0172ca14da600b9368a373005c8dc4ca9802e32a22f2c0170bc9109600b84248f27005c3c94953802e254a53bc01714ed06ae00b81aa953b005c54e439f802e0e7abe7c0172f9d5eb600b97aca64b005c9925323802e4c8abcfc0172f3d5e8e00b97a2afe3005cbf84739802e1ce2968c01725a1602e00b982aae1b005cc12569f802e5c32ac7c0172b1d577600b95dca653005c9944e3d802e38f291ec01724794f1e00b93c6a76f005c9db5179802e45e2137c01704dd4d2e00b934aa483005c9204991802e26428d8c0172361465600b919483ef005c0fb518f802e463a880c01722011a0e00b86828e5b005c3964021802e00822e1c0170b8546d633791b52d3e602a1bdc16906f55df611a977cb11700b41d35889900e1b42b99c21d2e655e7611c8390ab2f0da4acb53c58d1a4f12869d40921a534e61b58d389c131164704511b9042446a413c237104d56f63c795bc8b1308f42c4526d847249b2952c0d725495b462ea979cab432094b68514fab42453ac32c1a930c933463788cd0a1fb03b487e51378d3644da7ebc5d11fad271611e89c4b10f08e4b944aa38aea2a8a6b8c0011ae137760008ddc9c7f000471f4d038002340a742c0011d093a0e0008e829c0b00047024e1f8002387a6dbc0011b6d34f60008d3c9d0f00047434e6d800239b273fc0011cfd39660008e58a477005c91d574fae9e3c328a7c659229d395e1f28e56a183206486054638dd2518a171c74305c55a76117969c8c7b173c335419f833e18f2c42c0e51125620e22b92aab103181c844587fa4ee13f2c3ec96727a938be0008e2e86633f8c1988fc8b0f75fec1bb51bb903e46eac3cc0d7252561de11a90889cc708e44148e62b0eb035cc344e2d847238b2c39c82b01ae4b0ac38c4472f5121f643e88cd071161be3c787e0b0db206c33487b4b0d71a7c1695869904a4a4ab71c01701ca0e140c087492dd2455cb7180a1022d619e120855b03dd565e40f838aaaeb0eec47d891708321fd4acb53b3829605345655105a20a4eca9b0d3612ae9619616f834eb0c71a94b66541186960d1c32e8e5a9a3f0394a084a67acc2347c9de4a6594ca19a453358618ebe1dac40b50798b4650f265ec6bd0d8a598a624c4a1093641e2623c69b1979303622589e286bb31246118c51188e0d74606585f8d326176419877b0da13d3e13e8f4e9f73005c3ca8799304926ae4d58fb8b0b71a640a958578a52148c3c78568b0ab06043a495dea51339f41c4508990524a2277acef51dde0f948444ef587be0f7477a4e639cc65ca2c29c2352fd24502c28c5d10755613e4149388a90f1244a43584987ca417ac22c23f2de9610e419924caf4f20acbd34ee99dd20f74776506f87be0fac83750d9a1b2333ac20c6c3275560fe41986330ef95ffe86d84f6aaff2394a1d5459900e1f827ecc3eb1fb1441688288d692831cfc18e48478e0e5ffa3c1c02928b11e063c1878112811c0638086fb2afd11be40287e0877b0ef42378846a4bb08dc92e58118b9636442f6922ab01f0f9426c58018abe132abf6c23d066530a62ac84fc8b6f208461440178b6e005abf1c0e3226d5f7e41b845d0d9d38b63458e2cafb7117c23497c781ca10d2bb3c81f25255d461dd92cea78b20a435c532fa65e4f120e3c22f0336071a714c0b51c515cce10f8816ae2f09dc91a57138e7e0c62b87c1a5068d5c0e1438276adfb173c4b45459a8b201eab7dc5f12e2d5b663be96c1900a1f7a8e0c69b2fb50db61b691c0ad67086410881f0ad431a6421656858ede4fea3f3c0ef0fcd59fe2e888aa986730cc8bb5659905a1b34ad586caaca316c42dd862714ed58ee3788486ac534b74bdb81ee95bb05c443a89192282125c26a4a57ac522b7452b962f9ade2b12b14cba115872e94b108ac2ac3301643f456079e122c82affd367217e0b42ae5c8170a36542aad1c7cf0f86205a4c2c35f1309546e20d94a6aa17604c24654a98d9e1b442fb922ca8d751ac18e548188b61b32a35c5ff0e925082a34c7c528b549e622e9278a8af039422d8116a8a717fc39e9420a893146c2654c078872301aa1ac6992f114c06268831e8f7714f4980836b0f762332a11c64f0ca2205a9d1c16f274506de34d81b6a3db)) (q (ReplayFast.packedGroup 6 0x516c8d78d4d0d0218fc6e498051b2e036c1238def2bae19247038e11098e345467e88bd19f21b6cc0842178af215ec10b82250b53547412a4225842e15e42bd85b107a1085e6e495d7128e17646e6800d1bd216a40f5881310021b2c10b8225022220224a3cdc9300a37d46f785c7037637244098cf11a9a192470382250aee15ecaeb824f04aa09ec141801301b60b441238e351c02349c6a3893f0c7e191415389469c6b38446fd4e018376131c36d86fd1c02339445e4e0d8b8e06ec49f8d269a9b0e4c1ca8e389a4f236440e8dd299e30034abc8de88c931244a068dc91a4e384426385790aee192470694cd211919266e48e07098e12742528e008b5337242d48b871bdd16a66e6800d1bd216a440986491002181c3648dc9044a085caeb8119101119266e686490c0e353245ec5790aee33c4a668d0885db0cdc176824e833b067445e4e33ab665bea708ce331b9b37343d18dfa8603172c1804dcd9b7636cc17a8dcc9b7760146e44d638bb24c22682d54505d1131e68282ef05e2551c6c28dbb098d341668282f31ac6384458d8e349ac734146b182f31c5638ce0068de90fb25412705c4bb0ac1358e682800d1bd2392c1798dfa9a0b358c6828d611c0f60146d94ddf80224b926ddd4611c5519260068de90aea15dc3244d639c22358ca308db29b6b004413a4d8f897a50e2682c00d1bd207a46824d8d85e63d4a673c8e5121a339a6c5c06f017535762fc9702901315d42bd8467101134fe019815e9a7717e431b4d27a8c2131a649d5070819320e19082e8800700bc0014c75805e055c78983a697e303ec45b4b878aea15e43bd84fc928f10346da49178af215dc70594cd1d2521e638885ab236521ce17997dc903b172c01783ac9013437c6ef45ada27e00bca41452d8daa1b6c36e92151c0d140e11a98a4857308f439888ae843f1dec196418d846a2a22006c575031a2fcc006852b1012200415c87dd1d2e087ca2084cb26121764263421f801a2004404852b05721f7443c85ad042e087c28194bb03dd140e409880123a2176436542b98a560ae42ba8577031a32342bd8d8f10f22bc4390940529ea09542968013002a101c6c58d3b0a06350a296c1bf1ab90ae610b821f280a53d40f7400d8f4614ac00694fb10f100362ba818d15122024400852b0fc20d442ba818d001a53ec578400d8af215d40c68c8502e215dc6468b890b5a05240cd8873001a1b0c1128575042e02cc05a8117142906360c6947f0aee0ae46c6950f02e2089410b882b2cd22aecb0e8361086e110496a92d913990ae6a768a36831b532c29588090aee15ec0c6894717d614b45fb892106a2320a0c6c5770af60ae4c57818d0a5e595cb0e418d857215dcc578d27031a0d442bd8c6d253230ea0c6d4e102e214ac10b821f0aee07c40a0818d19262074719418d828253842bd852f18ea08dc0b8818d10e2245cb2b8c432c4e34fa15cc52b1012200410b821f05721f846dd81f085730d44ac98bf106a216b42958b8721aa233444e880110121c743ee86630aea15ec73d9645042e087c15c877b016649ec0064e7b9012200440797f70ef92e1ea65852b003e2e1a5f8c351299616b4409880117e239ecac98437003e18cc3644e7b8a5653ea6a8ca1b0a5e284a641d60b17b52fc66c7852b170f085c10f816323a6131c0f7452d97e214b45f645ad8b5a05042ba8e7b190606cca3f8577315a14c41188c8f170e584c49e88d52915320e2d681410aea15dc6418e8923be3544c57882b1a4e251ca7081710af638cc63a843f2c3938ce11b836f1af5354633f81410aea15ec5c48c6f02363264544868b06d208d4719971f03ca181c0068d509d2f15d42bb8d81191a32642998c7a9d1316b4a9384c30a5616b4404880129bd39ee5c48c9517e615d454482350af232140b8882906c235ea6c0cd810a7214b46494d81990214bc63c4d3f82e24972693d4e3150d320e2ba857728fe2bc455d98ad2a1e15d4b0e8af08b5b14ac4048801042e087c2bb85ad03de51fc43c8c83315a349c579868b1a7e1f743f0866306a228dc11b97629a7f363443c8d8f0df21c74bf68af49a4f14ac10f82170b5a07bc641857728fe62b46ae85750af606fc22f8d3e99073574295821f042e16b40f7857515e206fc69348798aea15dc29bc64b1932323429b8af08c97320c57b852f15dd16b6295880910025024c5894090b5a36042ba85770af6477c08d98af0cd231d421f88788b5b502429585750b5a53cc3258e7b02362fcca7a8e889cf715d42bb852b281216b432591df042e087cc578c83128e39ec57b81f106a215d42bb91df315e39ec2bd8c75087e564a744ce0b05e63a9a73dd4f30aee14e4297866918f2382c17984ad1d4d320e298853d1925251e2ba85772d522fe2325c8091002192c3ee45ada81215dc2bd91990a56202440089471cf662c42bb857b233215d408d91df315e19a463a843f0b59251ea048e97128e15d42bb857b0a06323c6468c6d170e10fc6418c930cd2117c7444c838aea15dc6468579190614ac40488010fba1be438e97ed1921251e295880910023a4c4a398b1a9ea1f72a87c5750aee543a4a3c5750aee15ec08d91df315e19a463a843f128d62be5c3852f171d3a5ea048577316262bca7a8e930a56202440087dd1d2e1eb42518c80b16315dc2bd91991bb5) (q (ReplayFast.packedGroup 6 0x11149794d8d888e5e9a6c3c8330c6649326c2d4dd069135de6cd95b69ae74e8c1f280be9ac308fc3bb49618bee5722464c43b2aea2582286d373119214326aac2a1035a4bf41674d53866e266a02fc565001a5e4a02dc05f00b6089a6a6c13d0dea52126a1c6db31512fc60148bf09a5b17248844d298ba2495a693c2f32a4124be252892f1e26614268dc1cd044d345601985749a27344c68a8f95093e3e0a68ac493092a3e2a689cf851f2d34460558226831308bc0c44d0996de3406ae98c3e99fb1024203865b0a4933e6823901d07d60f747709789204933d67998f2707d60f7475497891e5133ce3918cf10dca1b9c35f86c70ac933c6be58722801b003484d45fb801a17ea677c00d312933a6006930e997b003465e4ce1801a6182669c00d302d31ce006942297c30034ae54b87801a542a58dc00d2b45274600693fc935f003463949a5801a4d324d1c00d225125ee0068cd2894f00342534947801a2742491c00d2e5d245e006917e920f0034bea48bd801a5b1a455c00d30252216006966290fb0034bec4817801a3f52409c00d3051203e00694509013003477d4801801a4e923d1c00d22c91bbe00686ee8f0f00349754777801a4e3a3aec00d22f11c3e006939c8e0300349a546e3801a4c32369c00d23c91b26006897a8cd700349094649801a1dda31bc00d2361169e006875c8af7003489e4579801a45d22bbc00d225915d600686d28ad700348934565801a205a113c00d044d1056117836310fa5a72209c00d30265622128c00d039a1b4a10bc00d21360f520ddd891253900360068dbb1b65036e2088c34801b036c8d3800c82e716ac388400d901200bc20984371bde05cc46e895504a20fbca8194c32a6e06ec252800c837720242e5841301b6085c20a81bb1d4e4d14713441581b634b49a28d54842f036c6cc93451b5906ee3589150801b0944a9b94c32a06104c21b8809005e37bc0b988dd12aa15942b5800d04a2530c2098437101200bc6f7817311b621042e581bb082a085c30e8d130d621b7448b400d9012172c0068de90e9a185c90c84a91a8636e48a88e928ad709441f78413086e20240178def02e6237c4af88e310de236448685cb082a036c0338217024a1b6c43587872e823eecc54822b253e05c449142519bb615ac06d80351026200420984370d9220240178def02e623744aa88db1082172c0dd856504f610541c9857b1bea1ac4322866b0c3a09442d885e32a3237ec6eb8701082226ba2b5c56504f6531c06d4565901200bc20984370ad615940b98dee8ad710542b588db108210544048def0376172c6a9456581b610542b2456b81b615961498b20882b202420980db0af215ec1ed83e7297a37bc5c38e1a882736ec2bc857509ee20242098def0af615e406d94bd07ba172c6d9802f00ce085c0068de9092212ec254881d1cd6397c46c88e311be1b6c092890d10de257c2d698a910d61054387452d8dd64512209d4e50f461d344048217001a37a42ba85790a5a13dc24884bd095215946b98d771b0a104c36d8d1b005a46922b2c809042e38acba186db1c4114b63a688090aea15e427b877b092237bc6d981bb0b9600bc1d588db1082187406d8067042e15d42bc8be117ca58ac52f44cf80ae0a3495844c78b7616d431b44139b0e036a0aac5d11b19036e3d180db2a4e33cc7158217001a37a440085750af2203c25484bd09fa38846b084b90e9a1df436d8e15120e5d0c1ef8e1a81b7055413d82911b660a0c06d8413101110561159160882737bc2e5802f0726091c0dd8217001a37a42b58cef22b20fac58d8dfb094a6144a3288d911c6237c46d888d121a21bc42a895f108242849f6807b0c42187c34680d50e66061c0c2874d0ea2221490c883b02ae12a40cb8de323ae5d043c287868603396c2d991d082ab05547878dd282ab474c1d183932552087c6d98def02aa104c6888ce106023404a81841519d234541248647094a131c36d8e0c8603172c0178217001a37a42ba85770c8a131c092849b0602238c4378157036606f42b28cf50f3e1f644558d14898f0e4c0068de91a1222f437194f30b4e092c68a852d19fa1294c0844158aee15ec9ec860f002616fc2064413aa52087c6f78db302aa10542bc8577082604742448de288272604471886f005e085c0068de90aea15dc2094415805e085c0068de90aea15dc092849b1302238c4378413882a055a0aac21f1bde36cc0178217001a37a424884bb095205546708d291aaa350c4c088e310de055c0d984ce82ab124410f92a91bde104c471886f02aa540c10f8def25520e4c0068de9097612a4248841311b219248ac8db3005e131c09289151b5519260dd8d151a12344467485678db6351a209c981238e34420aac21f1b6637bc9548491001a37a425d84c7024a172c01783930376085c2bc857b02ae055411581b50ace34546888d010db6471c32288ab11b224fc3d487a1048e269420989a28acf12440178125042e055c0d9800d1bd212ec6fd84cf9302237c4af85cb042e00346f485750aee133cba044c7801a37a42548de28827104c2b342258b761ca210bc2251b92085cc028def1012172c26381bb255209ec32483eb1302236c420989a901351046e944c79b92085c95485750af20c8427e42259b9a085ca2085df04aa00440068de90fb6) (ReplayFast.packedGroup 6 0x6052b8fc2352df15c663a1831e8b5b12942d657038c660c9a8edc88523b55b9627e8749064d5b1e8b1838089cf139c2b256bf81560aa2ad1c5d32b4537be2e998190c7237bc340551997b6546461e475990421d62b5dc1030ad61cb23ccc5d50f82241a3cac34f0f2a1e6284fc7d70fb61f1484f56a9a65a4742b4ec62f23a15a6e24f8f72acc731cc33e56578ba65fe4a2a87d10f8a241ab16c0392d7558ae2ec91d0ac4f369431b561387061594987c579261d58268d390a326925a1c6dd803b2ea608fc901983b019955fe402957eaba700c4ab480c8aba3377c49b4741905e1d042b255cb8da2159408784e5044d571e99b912cab67015c71055a398e619ea921d2430efa1cfc13c558981824c92a87c65d2a1d55fe3308742aa8f4404193479b8f365742a9bc181044d427e84f8564aa6b20bc3654fb78bde17b47db55298bb64f8c33d5527917a0332756d4d30d2a201c1278255052e004400996bf054e3ab271ac37923a236142da8e34830700640c1552189c213f2a8ec3110ac91d062fd83d70e824902a87c33f05493096455920a9823559cac8950e840354746128c1104022f92a8ecbdb2a33302c53895c718815386a708bfcaa1f13f4aef84ff09d612bca76550b90665f5aa84d21928d20f52a83c21504460442a82c6cb105e0e02a81c7fb31110a8e15182a52a03004c2d98254a9f758b451e8a98a9f34ce419f9218a8bf0a5c2ef945ea9e700341eb45098a12095400880152a120f52284c5b10b6a14241ea53398022006499c8254a9db08fc0f754e5b0420c7aa71c5b32215538618a830b052d537e402833b063d53763358816a99b00fc2e054cb86ee505c17497faa98712aca0652578f8e495aa5dc10d020a089aa5ad61f090d50bea1795672a5a08fcb2e85b9102d520e33a882f0cee1f147eac7430ac93ab61bc82e11b093aae00c8fd496d73aac75683eb16d551fe0089218a8a313c4a11c00d07a54ff6ac98b24a74b20b44095129849a093c0089128a74719dc127539da82e59f27a4c74909f93d1e33582769d573d1c7a483e51d554d363ed934ca71f128468953739a26129484b534d8426086ca7c534b8ca24c3e3ca85c29fab00447ea4c1398c6304c633530d9eee1d142e14c1397d229fcae38c12a5fb16fc15452ebaffe13fa852c7fd10665b9284fd4970996137427e509d87d60f9484e90a5092a427a8acc3872a5a08fc8ac52e58bbe52b2100c20118c1476e45584ca8c97192c9104f99807603227c4d1db1a091e663cc85c29d7f3e647c483eb1d7d4b6601d956aa58b12b430751d7a3ae474294fc8ab24f71c3c90552578fa6159283fd3652a0141ae83f84a1094641aa83fd065094a41fa927c49f1ef148662fd83d4a42b0ddc1c087d117fa5fea3a3c5df29551d0e3a387430b85484e32d8564a3cb20d42cc51d78b66369a8d8c7610eda15928d7c7c52105469694582cca32f19542e14183803a060a4d7c22709f626bc0c1870f0995139627284fca2ff0cf40558174a2f31f143e88564a1071d9c3bc85649de34e641534eef9cb616cc8cd4ea79d4e420c77883db1ddd420e1f183e9210545d62ef93e50d01414e2ef86809dcb3b9482883df20a5415682a8ee507d24142851c21504460462849d5f309f916f61e9955309c616f4113508f98e61a027ecc72d276e02c278ac803102a1b2a436c41b232d0f861f0978121260f74847415790da055a785c683249d3c0eaee834c9d973c548518f0307ba3c2a764c0290b965822520ca411d963f647644ecb87ba0f7c76551658d021e2c2e15161ae325c9a8acd32509f93bd639c877c9de73bd47799082a28b31cc58d8680a27b559caac5139a58a09527cbc5ef1f2d44b6b0b93caa25316c413b512784ae09c4377831518e6170a884d8570ac5426e12b8271044e440440b5091905a1f7a846c277264644041134fd580365f3a7dcc4ef2541301e270856483c320143fd877c83ab07840ea822684df038c1c380c3034a4e1c3bb826f00b61a0c6034f97805e397a7cac3e52c113e2e02c98212bfd3e1689c866e9f07201c018810900fe5774b4f834a9ea7060c1134f138bb65a6a77dc5db1c221a02779d09107d63bc2708c677105e32f43de8e109d4f423c77983df21093a5e39c86369d271f244424e89910a170a73dc6d3010939ae27183d29cbf172ca9a4e398b9652d49aa4e0d8d762ef432a928b0156383271ac30905d138ae02585ef28dd389e01480792afe213a710c66b04f1386e45e80c89c2b1a5cbf84e118cd6170a706c6290ba61b0437185c2939f1ddc0664065870a08fc06180c10216041488080652646089a4e4c131004126f63d687b3201d26e64e789c9137a053c4dc49c9829605344e449cf938227cc0a489ce9c0f1344173817908ed38064168dfba31e1f726fac1ab0a4937be3e288009bd3085411181169bc71e4c2904ddb8ffa20343674c07826a060a23bc941063a17d431a440d8b5618fc23b850108192ff637782e8887f10fc5fe843b180d2ff621f8bfd088a2fea28fc51f2e65375ebc183909ba70e0c7dc856497cf266c94e94cc887f2f9c5ee843f17c9373608b94f1027e4eda6e4c1ad03520082533ca6707c644ea6ddc809272936e694b97892ea936ce2a686cd24c6505408a454daa2217742a64dadaea640426d5c45b2265366e0bc813e9b33)))) (q (q (ReplayFast.packedGroup 6 0x435c99c83d50b6216e4b5b82548c3f16f4a2083ab00a2187c4a797af275632aea7a97c112a720bc3ef494fad3a187e2de944108ba116c1d586a904f656444a78cab2756254c2ff82832dbe362430f4cab852217fe79182b31ff516f622d83ab051e0a140858cab286a554c2ff85bd28b61e8c9458f23055a3f022dec45b19560a1491a8107021e042c8d3808100fe0eac78a85bd21ad32ae99b82850216469c147807f2882117422d83ab0d5209ecbcd89531b12187c4a7cf270566407230fcdf10c3e253c47084ff09220e924a9cf330566411a1d5c953075632ac756d3371c4f502408a43ab80a2254c319900b01e61aa413d845b08ba51047ff85cb07564004c108fa31c4e3b441f580291c55389e22d8e0da4d654ea1d5d00b0b961d34079827b07ba4fbc764894b129e3b4441e88e1050a042c7d18f2522d200b4266952b0755254e4a980511d5a04547068e8d1ffd38364a98ead022a391c0288ead1da2254c80283e9022a3834079827b0c520a1c7d1804b17ae403435d96089c1b01444a9900501e61aa413d90ff20023ab4768811507c6383480586cd1d9254447ff4e0d80a240141f1804d01e609ec3178287246a3e24a2695111c1a400c7ff8e271f853e2680283e3009a03cc8068bd724d23ffa756c0511d59254e02880f30d5209ec22d845d28823ffc4a9900b0b96427c80098211f4617bc7568f88a13f172c079827b07ba3b244ac8ed112960a1441e8fa32bc245a27c4ced100520fac025946e9d5b0a3c7f5495380a2510422d80f304f618bc314828705261b0c4a9945d07a9389e2088e269c6b52548af4cdb87d22f5a4a9cfa3201a3b447ff9001009655c2429c6752d5a254c27d434f8cea19dc8c78fd480a3014484f834f022a5024655434fa13e01444198ead06420a0c91a834f298a177c35e90d32a0a09540098015235e2ef45fe94e6869f014484f8ead050648d4190944108ba116c21b88330c661d34354827b1e2a5ebc9e59651069e0de41c081a5047e085c42981052bce52ecb018e3490a74eac1c0823f06f2069407995912a5a453c8a691151b0a5c1c6f886231f1245b4a66894f22be214c66d982d1e4d0d3e34a88332ca25ebc91a93ad22c60d3c01d95a52bce47440f585b529950d3ebd791630a563c5491a944106a203ccab3942f222a0d3c11f821727563e9e2c38c3c869f37c48a68377248a0d3c284916d2e0e457cae58cdb1f4d50be9df8f1528820d44b7294f92756564c61e4ead906618cc14b825704e23ab42ef86bd2a0a1594409873927ca50baa82c7c50ca21a02a17c633052e20cc710801904da2ef4bf896369d5b20cc31993cb249a594489686950bc64eb4756509f80a218ccaeb8efbaa7a571a609cc731df50806a97942e80a30804a828e470402502402882012a0a00ecad28f1529765b1cbd78c13064e05e471a4c13aa0a5b1c1008c1308ba0a5c1c0909f09f95b1e100803b00a2304ca8295a51e2a52eca7a882f0d9636940f596c7064e0ddcb74c3092ff55b1e93a829706ee4c7cbfd5505ad3a0802907cc3b175630f49078c20a13f095c13880c103a6030c34194ba9b433a04c2a8da49827080408591a71c8d08066d080512a0a0454ab3976d2a0e10dc361845d0d8a53142ef9441213e1a043288c7309fa13843a493ab04aa304c00a94e1069e0802b1bd45b24ea517a84fd507213d541699b8da0a8d320bc33b839e9c43095c138827928d2388297bcfc51f4f3c9c158901c9be3172c2e3901c9b4337c40288da104f63e9c14193bf022a1174ab39591064e0c7c27e84ff25ee56a426d95050bc65b24852c6eb2149541608a944108ba116c21b835101e648c4265852b2a0a06cc2c38bf3192e1c14a915505a22a48c42e484912882541485f80452b9658dc7018c3cac6f33e41588cf4ab973b1466d8fc4ab5313fc27e93bf2bbe3a04a7695a92a094bde01f91e102b645669db952ca14b20bc53b4fa780a230426f8c051300a30426d0c0512bae30426c4c5e70bde17b41ea8fa698233f047fd82b11e450146608940900a130460288d891b42304408a86c52eda195497b950f2cba1594a968327070219dc3a14da180a2362432a8295051248d4b1b8da12d060c9c8528df1063d368632a965d1b42543c8bf92f70d8a1af4ae54d899b12456408a8297086e116c22e94412f95456699b80509b13014432a92f70c5e18a46c486c10d76170c08a828d24aa543cb2e8f771b4213f2608c0e3226e0c9a028c051246a3044b6380a304ca038c8e0803b22b20332ac6d58d1fdd5b1e146978c9823014407191370d3648d414392172a5a541219ece0318f50146180833d0d9a11749df8f1500a262448c2950f09fa13fc19381812dca0cdc93b96e93042577c6088e812d8d5b9615286c906f10cf6028828b067a579c9fb97df066e628c27e433d80a20a54a8781152a0e5dbc22e86c72dca1592028c0510d9a5e040518e5b27ee5e3408681050b720cf414b803b21355e0602886cd08ba10dc78a9891230a1aa4a209781052e5f2ec109789a7565e0ebd38c3caf03510413d807f01020a14083810f0b7a3c8c7d08fed1ff25e6c96656bb82125aea028d891230a03cc13d91a7050e4ce4a2092031f423fbc7f68ffb1d9e5cfc0288bd6ae5f138421652a38ba61a0285bd0b725463e02acfc0ab2b3d5c9e15498090bf2) (q (ReplayFast.packedGroup 6 0x1445a992610656445c7da8ff32c32019ca0a91512ae1586613d919d02295056a0a957d1fda0f6c7f7527da2ea1b3212cc25916a628ec0289261149649f41c84a5794960e04559872514ad582e1c08fea84b349845a9805125da0962930cb5300a2498421b845d17122aec5c7836b2b253e4621c8b6f2c165e9c03a8f90a5a71b34b0c86d0a4c309ecb638fb499b320cc66c92750d365a649f2926121f6374cb934b5380a209ec5a9832b25a611748e08837240f33644dacb3d136a2d627dac27b1f6a1b32755c23f02163aac90396f503ea0864aef52d384f608fc88b80512c8a4b4a7dac5df2d192d4e7da823f00a209ec5a9845d222e36ccb6388330da236e4be14b5380a22d4c21b92d3949e5e9c5b7823516be2e8c03a816f25a52d4e419823f04f6445c5a996c78c5a5a325a9c0510da249843668b532c3315346dc5117a8ae43fcb0c8d1e9f6b01447da96c72382445ab63cfb52dbe09627dac27b00a20c8c41996c708ba4f248e08db319b25bcc8b58fb4ade709ec0f596e5a2d60452b63c0512d8d09660288a5517422d7c9e7825704b248d459f56c7ad8e5b7e02890d524fb233c43a8a4f24fa2dbab63ca5516be2e8c0b7881f25aa01d45bc527da4fa2d6255ccab906c62d12b5bc22f07215a2644293faac8f10dcbd34b5396f22cec5ab8b7122f609645a950c196fa43045b956378f22254ab05d7a725d92946bd38ba0887329545268a5108725e9ab01c16b02de1ddcb448b60abc3201c3f155cb969e0d8c56052edac8e2e8a525c825103e2e92519ca4b146521c60b88870a2a32dfc1b58ab890e30644aba8870958b0d941b18ac4a0ab4bb41c7485b90b645427dad0552f0a3ed2027c02d009d2e565ca960b17412dd65be952f0e622dd2843c4a5093a421a1c5c8250715464eac98b8896a7464c1614ab396a6588455955c7b0f60e02ad4c7430c0955c65ab98a11499445e59e8b8d16b2445c527552f96fa5bcc55c552b96fa5be45ab466b84e219aaa8eca4f17124a645c05507ab262de2a7cd24902ba2b62a66c5fb29e53e46c508b5e864b08d47c8405180a24aa419254cb8b9236d2a4acfc507d63b12a37c1f303ea00cc991544d8356148a56cc219016244021aac35506ce2b62a1dc5db0e4506a61a681a917fa0d226e6d6831b9950be02e821703a60442751c5db1d4650ba00bc833256e005c2ed877ca85f54148d84f538da63d4a9fbd59318f54fbe12c82c2a7b75cdc6468c7b0a6a2bc299cc53118794a2e44287228e8b1d1430252238a4e14a4254920aa3e71a6cbbb51af9e5a405481b8f631fc625348184dd38e72374a663c5d3198d11461c18226864b0c9422886cca29f4eb43ef5073a0e63bb677683ed07d2419a88bc259279d3bb677383e71dd9115622a9354a117615427e4e2b897e1c9a6dac27d1c551936127824d0b6236d2228c051233a422a208c41108a26164a1d45838c9a027420891170b05437636987e8a1af56fc18f50d3a202330284fc38120190a9632e82a4a1330e142e187430dde5a2a846c12917e5422e19296b49def5e9c5924325864a117421b8ef72f050c9619280510c5a093a77bcef700a23c3c19288330d964eacbc9801104993bde192883300a24f6c36595d72c2d39ae0068e6b044d3b2e196909296d7422c77b83eb213129065b58a4105623b2a7c4d8250ad13c2e3cd97b49ddf0e140c08749044e0d142b24ec9870a0a944bd865d2a39362661e8c4315c214f47d34d7794862cbc6bb8b32864b01448e98324939f0fac77045bda0163b441f58ffe8757402c768827d1f450c962de9275139e4efc02883ab064932ae620870518850c96ac88325049e09342d8801104ea3302192c325182116f64e78f1500a216f48cd803b021a04140518eef0b6216cc15480cd249a48d40d290dd211916f61d595912ace116c4e780511e1e1174655824f049a16c42d98011002600fc1ea82a9065a4eac2de97c12b523faa655c051049e09342d885b30022004cb8b82a699073c8c7fd82b31fd5273e02881628c3f435cb9d91f28b7b4efc41787a3249a5b0a284c5f50e950eae8b58051875650241d580512d3a1b321d5c051022a0a4c99b86cc80a301441d5845b0b7a1424085810d281200ec319883328823c549df97af0d96594492695e72abe187c9d595c930425b5402f9527052e13bc26d81cd0ee6457c5ea461faf5e32aa284c5bd0c6620cca20845b00a20eac30f85df139e44c4c1093372a0e559c14b832104aa5314284801100260f5490c83d3177a516c3e187bd09de0d1cbe449cf80a20eac2de861f0bbe1af431988332882320cab393ab139d320e02883ab0b7a4cdc30fc63310665ebc86b86cb249a5b0cb538013003a06b41a591f504aa44b42da8c828b7b187c2ef91d10c3e16f422d8d890bbe1b14a2080510756541cab38255298a0044c2d83d307aa486426d945b0f861ef48af84cb2445362630f85df0d8616f4a2093ab23a2187c2ef86bd0d8a16f402883ab2ace273e4e78255298a5f04c2d91ff15ad273eab385df07560144a628255227a004c56b8bbd0dc6038c91a826723d9253e135834e8c3f510422d83ab00a2187c898894f007604140868d891e2a5ebc4e7955f23a253d42d883d507a2085c26d9395039a59948af84cb17a9273e05193f71e16273a6c4c61f2d3a253e22d91310756) (ReplayFast.packedGroup 6 0x5572556c93514660e1401b86330c520a543038051155a293c4c9908f17464e4c5d04aadad0e4d2408a8051047e202468f97532c8a293c5a08b89046e561c3979161068928ce01b9703126b087c01b464ba8125314ab397e086af5e9c5854037806e0144686845d1712591c6864087946620ac9799593126a24c43258adf10ea25e447d8357156a2af40438ab0946728ccac9464b926223ec49a897910ea2db45aa8b3916c62d9c043cd73259d00de028803704520844121810f047e1b3495b8663010e2acc18f864b105e51a436882e10d3259146d98db91f69192e033805113262ab43258a4e955b2e8443b8ba28c97292c56188772c5d021e366806700a2192c41786770da20c8c34c80812c8a442c6dc80868c970964028828f155900de0338051006e0e1459b843708b611740838a570642293cbd38ba116f22e445a78235104a58546b78b9d15820604994822683572d044128a4f010201fc033939724b605ac0a082271ac22a74aee81ab13265594325487786ca21da5a0cb7d17ee2e941b28b94966f00dc147832d15670964028883306421b4434c92d31609295e12c8051160d0e361c6816f16be578c5b0438d832221d44678a4b2c0a4bb41c649b585ea407a01bc28f006d264e5598b4e810f29345ab962516f100de033825900a228fc581816f006e10dc22e9605161500de194883300a2096436680370da22c1488b95111b7100dea81805104b237a4a7894570da60ca44198b05010e486401b929690a72cfc5a0959b166d1fa6bd38b7886570cec1734275815a101a12cc25908ba264a12cc27b04b2474c08a4259865620bc13a8259070a09ec3f4845d238262acb5688532eee50d427d8cc324ed214e9e4845d105e1b4436790fb10a62c6a3f4c7e9132710dc028827512811fa6028827504f60cac41792712c8a2502195c27504b209ec195880d0d2e1a6c3f4899308ba090cb43925f1981264e6b387e92b220cac4c984370d32203413a825904f6295c66049938fd258644da47e984f609641c289932792090c3f480312cca43723f4c99308ba1fa24c9c05104ea0ce413a832b0d3609ec12c880d2eee1fa4018832d13251fa6195827b04b209d4b41832d188d0ce621b89408657014413a8cc7065609ec13a981925465f7c19c80510fd255bc90347e984ea0cac13d981925465f7c19c81152d0e09641c293491b764ac476543458182030c010433f969e2fdc6ca8a4886730cac13a8259070a09ec0288339099e49d48e087e90d8e042c9cc98192aa23d2415480330aca481c1a2833f2ab11fa61958339099e038c8e0805704f601443f48117047e481a19cc27500a20ce4663c43708ba25065c697a917110ce619c8ddb04f64e6413a8259128200c486949418672376c13d827504b25a0c660433984f60cac13a8cc6865709ec028832b0672250422d98211e1e498252bd82104ea09640288a5709fa13fca3b84af227a481a52bc05106a2374a4a0c27b065610e4366432ba4f209d412c827b00a2019c195843708b6043c085833900ae60844a092b30b6216ec6e98351211651bc5c4832d14ad250693c832b067225049df827b08b6608413a843700a2374c1a884ff1d563bbe55d836b171d374ea8e9506928309ec9cc8275020e043c12c86c528b64acc93a93e505523bbc27e433984f609d493c8ecb04b109d612c838504f620cc39f83390c5a189c4a086c904ea374c403869b0d761afcbb7914f2692579c9d694d322c607ac1bb82e12ff5374e12c873f070a250436483390c4e18b474b42758e7e0e1436486270c5a20cc9cc82751d2e4eb4bd194d3229e1a6cbbb94352d86458cb37921d06ee157cb5784f692830ce4313862d04b21cfc41980511282117435f88131de2584c6e9927501c619746d3952d240f2e24847cb8f2c422aea6e9c2590672250435f908f106609ec313873f0c5a584c1c292b10036374a847cef104f6096419c873f0ef60c748ce95909f6b2b5ca834ef184b220cc19c89410d7e204c313862d0e7e09ec9cc96131de2133c9ba92749de309644a08339106609ec313873f0c5a1afcb09978b070a48d46e9c77b122e5a2a4a0c83304f6096419c8dd30c4e459c77881152c9e0ce412c8ef12d0e1dec4a04ef184f6096419c8dd310661b3c8b3873f27325ddc3bd831d2f2e4b426e9c62d0e7e20cc1c2908e84eb20cc39f838518e61aec36186270c5a4e64b868dd30dde05d4adc927504ea1fa4b7b433984b21cfc419838504f601447da86c9240e1b346d5924d0d965ebc21b845d0d2e4eb48a7961722c60d44a8383391e1e0934a3f93aa8673043c08397771de24e8c1bb921d06720864b7453a3870a157c0eb953709ed481e7da827b27453ed612c8833070a01447da845b240e5054bd7827b1e1e0934a3f9260a82b096439f8833070a31cc8294d61870235841bc5261a7562dba903c27b22d526d6366827b0873499c08a432b8d9a09eca63417f82fe562212cc051136a096421b845b08ba0cac30397a708722d7c5d0920716f10cae4da825908ba10dc13d832b00a25e9c7fc8ba10c362de2903c0752c01096612c827b136a0cac41780511fe649c4b2291c1240d26d64da8f9188ba10dc0288cd9af4e2e224dac27b19b23ed4028877b246a26d25a9d6451fe509660288b5304b210dc22d845d1f21096613d82590486))) (q (ReplayFast.packedGroup 6 0x181c00b803704b20144032843708b611743618269149e5e7c11a826d06a22e54ac996f916bd09b64178aac80cb005c417803700a201946d58ff32c8a4f24b56855d248a06ae2678a4e80cb021c52b8629071a005c01b86bb0a9a06ac9e482432d5a15743ed8065158613ec3d383831c1e38746e78e1707b62b5a0d5c017010e1aec1c68a570c5200dc02881ab2c8a387413641ab810e1aec1c68a570c52005c03284fd042a1e9a043c38d002e20bc01b808714ae06ac22d845d05c64efc3658f072f2613f46d084fe85c70e1441786770cea1af41a78743129e0a5caf994bd0c0906ae01b8a57010e005c41780510d9a4adca348f071c4e020452781ab05c64f24b56855d15f2133e55f8f58810f0e3400b882f099e18bc22e8087070e1a6c91a924d04ce09b63d384fc810f0e3400b84cf0c5e014412c803708ba10dc134882f0dea095ca188271010e5ebcad98992810f0e3400b84cf0c5e117401b805104b210dc13486f5286213f412b827108b620bc35e87a70c0209b43d18e21242e192ca2080872b963b923d3c677105e49048c78f768deb0e3400b84cf0c5e014412c803708ba10dc134845b105e0a5ca20807f266e21da317c82f006e06dc36886cd0d2e4cdca2f44cf871a09640288a3f161a2c0c0288259046a209458083912b8a233a1c6c05104b200dc00b8b07040318cc267838d04022ae21c6c82f1e2a0e32267c82f0da23854366438da77e594489686c92759080612b8271105e19dc33a8e111de906ae368869916a5005e00b923504b201441008017035648a491a41ab802e48d412c8051035608061318b06835706ac00b923504ae038c8e0803704b201442678437226213f413484ff0c5e0994100838d0de9080691a826523821a6c93a80512882080449a83811de508060718387047e08049739324871b08d4525843700ce043c0858081071a2af49918ba116be5bd41a893ce8deb0144527462f947e2c34585961b160509a65828a4d04d22de2267d27d002d06ae55a801710661a6c8ba86ca802f133c01b845d1fe600dc0d584cf10a6117412188370f4e2b0c00b8385106e090c22e95f30e92451c27694770bf2497c98a86f50c5e1e4ca698564802f01442678a4f046a005c5258b8d0356181cb58897714ce2e124bbd15116e9214e267845d006e3fcc0288017099e117441b87a7171a06ac1218ac3006e4f248b88a4f1c3e181c11a8ab109da214c5ac8ac12c01214e5258b3b16fe2dc45ab885321821a44399938d12ee56bc5bb4ac3a40655f49604ab180a200dc267845d279206ac8b888370f4e005c527823514962e3430396b10256214c5588ac187d20f8c82f4ab1846a580489d8b5c90a74544a9547a78d323702267c05117120144267845b149e08d400b81ab0f4e295c31785f90d8e1afc21b86072b262ac45a047a78f4e005c01b9092899f1e9c00b81ab006e13f4af985f9099e0454143964e8f4f005c0d58607006e09640288a4f158210dc22d86c3160e5104525823510a62b0c59f8ba116f22e8c5af8b910e6602fcb0096f90ae61a444bb83df128a1e9c8344ac3971a22fe45f8b5890a7292c4298b3f17422d7c5c880bf2b624b3a429d2f3171a214c49888bf11f64b3c5ad4abd957a564a560c051006e2d4c02880170356181c5278ac100ce2e34b008b58958306ac87f85f70d32582408a41ab9f2206aa134cb7d117e2d5a0d5c6cd1c4e09a414281aa84d31b340d58269022a516cb2742698d9a06aca2d92b2835709a43668037086e520452b8297020e043cbc6801708ba3c5402881ab171121debd78f1524325e6a134c0371572198c00b825900a228fc5878b0d046a21dc580401784b2014400b8633160d005e5608833006e295c00b845b08ba608413493bf2796594489686950bca13dc5619147166f1bacbfe4adf821e041c1134ac3adba13ac37497fc84d3005c52b8ac104ae09c4419803728b62b0c134873f1826490a561c27900ae517a00bc0370d9a39a400b4ac1956a00dc52b8efb052d2af6b0192de95734cdc14b4ab58c66295a559cab92a0d253e417825704e2253a519d30d0ac9264e9df86cb2dba59249d54037806e0a0c52b4935958a264a170c8332ca101968c294571a3e55b49434037946620bc01b89350c5218cc14a8327070a019422e93c904865ab4c55855d022a5d4c27d941728ee59bc2464065806e24d43198327146620bc14a82e10d860194bcf8aadadce254a032c037126a0a545198633064e0b8435f845b086e0e14417860700a20d44a838b952f3e1594397806514765672032c0370d7e116c1c28a33105e24d43148295246a08fc1ba942f1d920194ab3952d0d861afc1c2882f0c5e5e7c2b287492afe107c2ab944703dd0b8631786292d0e0b84bcf8aad101a1aeca69831f0dd6254a556c385105e0d3c36742e1870a18cc317862900a20d4455683770f220b8408a86291b664e5455983d520212ace41790ff0d321d0489942e1870a181ca978b750e5e49dc1708ce8955b0d44028823f2ada36ccb228dad2a0d28ce01b89350c6618a414a860700a228cc1c28aad08ba4f24121811524c65d4cb6995db15662ad47778ea6956b29345be8b7f27262d12559d6b1068a5bbc93b4aad926a00dc319862f0c52181c0288aad086e116c36386bf1682293c5c482372b262ac6ac3872f2c26) (q (ReplayFast.packedGroup 6 0x181c276812b24c2320c7f68ecf1f425cfc1a893bb1402310461c82332e5949865c28b6f13c6293c5c6963d17012cce45f92292d3a13b45995251a452494445f88370d9e44cc27696d51fe63fb47678ffb216e496eb838cdaa4a322fcb7f90aa96672ccc5218b2129722caa8fbc017227b47dc36548bf917e42b63548ff91fda3b3c7d097652ec244f239dc73b2159493e3e08ce0a103224c21680ed07ad41f6afe90810f6241f282ac81f20a922fe45f862d0c66093a91ad00f201a1eb4804521f9ae6460a90ecf3307d63aa2896d12d12e93dce7b58f5505623c5a45fc8bf2ec222fc14b9765164122fe45f86c31ee645a67f6921d1d9d3dce45f86c31ee642dc36086bb1fda3b3c7d08f2309fe13f4014804b092213341d388d911c620f442a9169305a3fbc13d94a89ee722fc35d86c3002e3fcc1fc983b1f313bde7918fc1055a3faa45fc8bf052e5d943668d33886e5d8477b49bba0d63dcc9278f7a917f2f5c21b88bf13762f5c35f86c7243e3fb46e38fa11ff63c8c27f84fd242e12442669367300e471cb9f8d331fdd26ee5eb8437243e320c45fc9bb09fa57cc45f49bb802e26ec7674bd7a43e42dc7f68ecf1f423fec7f983e900962f5c914c27b02c5487eb54919ca43b0fa47f948bf971a2e2445f8a4ea42f1334608950f180e484e7f68ecf1f423fecb9f8fef1a665bf2833d7a713d13b9e83398491dcd481e8a483a8a387100c0104ad984422b628e0c0a9044d461674987bd0bf649025dcd593177145d63c88376a2a707d4a0287e4a2a316d412a4f6f85e20bd47b7513d80524ae289dc481251944c6ac98b0aa0f30ea483c8e5ea25b452431e51178b9e50f48db51058e321c842e150ff965e2abc59685311c0543ee4558486a1eb1a6c9b446e3a43e1b8c8fd50e1906e20c433f50dd826a0ba2869c01708c1147e28f8226a18310cc07692b0a16f478c7f950b39002170a448c3bf2ae62242853c6a5214d42b639e83d6a157005c06550a781de0b4a849c5650bf61d2a759d01d1ffe0acc7934077805201da53ec029005e3aca389ca7b0c2e29f2386d0931515167e389859f0e19425e11a97288dff1bfc49f50958bde3392849c669151d423e2f0941aa10b005c4f7506981c6597209cc1390699417e09a82ea9fab573c598442d9c7a10b27e3c4bb0ad13ed6b948391104a33221b5cc4306d62b827c8c4bd2f1d3df60948c3c9df73bec1eb4353a7a20d4c5f44f77985a0d6464c4f1599020d945f64f07829e053451b45838b062b2c1b58bf89df747142fd4ef5a94a448a57bc21915ed3bc60f181d7044d3bbe70f8ff89dcb20d4ad385989d97470c35390829d931f044004eab8d623daa753c1df03a6089a727c80d2afd38a62d892509c4f3d6c80782f31fb911767b182f5206d04d609a845c9c432d0433f4e1f8d623fea689cf5b1ffe403c4978fdc8deb1a5c3024087810e344c25186f49c3b069c2aa94ec9c2f176c63987bd0cf538566b984049c232d4c7fc4de9af4e2f926edcf5d09263d9228fc51f00a1374e7b4904905e63f926e0d0f50dd6114609c813508a20b9a5a9cb532e962cc430a8b32881735cc2054db39eb23ff41798fda9b632ac47e04dab905261e26d0c82d0ef92b8e5398bdf02922b8a6cac5f924a935eeb4a88849ae7195c9094d6796422cc42228b2e9aab111461b418f8292063a5ffc12917fd347e793901d01723f12686c51109112d565aa802f005a3c5a5b0d0e116c1331e39596ec998704cc69f4b018cba19648d8444b97ea27c42258bf28edb1db45804b7796ee6242623c82d1de9304e20d94372aa5303641687e097e30e147ea4ba5885652925d0d0b7214e12548554b9da4e647ec3f34b958d623fe25bbd3650cdd2dd67b184a3206d2db65c58c0d17112d9e21986f7901a201c37b8e3c96c7403c7ad84a51ffd2d86b928c3c96bf3ff47ac84a51fd92d767f68f5909363fd2510c12914412d6eb1882d096ab3c9c0158f5c96a72c846208617187d2d062ed87c92cc52cee33585c2967340547f19037125e3d8a587c5b128490f6e7f98fed1f423fbc7e083db1fe12c362df8e4e960b203418f4b03903e61e2580c76118e6179257cd403017a02547e34af7842207b2562c3e917e12b061b39896957f5a8c5a34295852a087a55bc355156d160e1b08ac487b70f6c2c1492f805e24ba55ec8252b2928fe4148a3e956b10ecb064873894a21ca558c02d2a710cae379832a955b039c6aa4a67906262aa52bc3370b6a16ccb6b82a88cd7095c335422d845a4cba45bc029116d292e11a8d7a947b005cae14193802e064a3ddc3671c5108c611887ba9137124451e46a38562226a027c5cb009d0d6e1ad86a2947f1864bd94993895a50624c1d4c9165d25de63d8c690882283a4a7c447220924d684a9085094a3df243bcc37187610545ed48538d7e1b1cb994743a2020c6a37ac497271e42ca325c8252d2518be1419718863b1d0c18e454d87be5462267d59317e5117609c822688b71764913438da942256c8a941ad803a06b46d8435d90661df2171c53d188509b67fc83e71fd9096612c8a8884d3052c5f6425999322bc429f8c7a810f425c9b990ad1a2500de2be803680cb0d745ef40518e1e2e1a01bc9830a7214ec57b4017810e0e3400b882f14ae00dc1c2806508ba1afc7a4979f0ac900de1c6808714ae) (ReplayFast.packedGroup 6 0x14829bfc6151b5d17762ee867d2cea2c3cc06865300224dfaa9cd6cb022154de80e904b1fce24bc7b5413f844204fc95948b391660e22a97c27d2091192e2c1922117e62bc464b864b151154ae0948a14869f19dc33a95a9069d53e62ed94f8aa3b098c9b355198b960e929cacf171e6e0bcc79052f186d24bc25fed39517f93e4e06580391f25544667e8522aa0f127c249903ea9f3552439454e18bb639a439254cd9da603ec793547da8fa132a7a7ceb91e9e3e1a5acc65116b231ca5ccd593173153262ed928a9f5709f47d554c79d5209f478e52f3a5e610d2831c49720c532962b685710ae63292a14d27108114d5629e8a1a894f4eb439c84a69aa300e40b242599aa2285201bc03704b140e63828ce49e2340e424c904489a7134c9aa4f059e223c12663c7d5198d0d3e1c2834e9b7736ec7214251843a09429c9d429272542fe3b790bea27720c4b8a47458d421d1232cc55522750b2632c82c8877b0e641de50a38ffa5382703c6eb1c0d232634588c89b5b428c6d6425b85e6096aa46c22129f109be060826e9fb302047ec43c5872a0f124e8c38513a10d3e417834e8f331f343cc4f8382063e0a679c5d519e50946107825090cf11244335469872a60428a7c82d229d1a26a3486cc8d0f1a1c344893ea23f208488f4bc3a1de26940fa42ad855a40124f5c68b178527964f589e513d2110c5c842ad9e5a0ab47e45481a4fa59ea78cd4750386070478c4b3faf4e2cfa991d32303e551fe0ae815b004104e6174813905cd0dbe1b7900ea8fb07c40d081a7091d51d67b89057037e3ce283bc24115392b6656c831aa0e35e9c52a4ef59dea429a79fd07120ee4184b3f8f3ea38347040c18cb6a2d345a4796545f9062153cc375459816a2d1a164c2c92cb9470666b91c1196d0cc6198900490231ff440844d3805a134a9a5d34b06993bfe06a910e9dfb3bf477f44e78966139aa2bcfeb1ffa0bc47ed54479fd63ff417a8f58a87b04d417254379172214290bc213242d50bea1182e6a84b19441c191210352508e1c2830b18e5506e449842f0d420f5aa0cc27d1e992dd65ba9030a82b4acc71e8892a7ff56fc0f74d378e6205c469b84d8a7cb3b1478f80fb1f914f46418918f2e293d9e81c8f67093a41129e7c015290a16eca4653c983b6073c36948398b2620e29d1c0152bdd147e04384df09ba147a8f8c5cb23e14e6e185833b0ac94e669598432a72f3d8c817849b20294e561c182e4928f251c0f65393a8fa10929c7d1572845487690e8f26a19720c4bc74f8f89de615a4c8c99128613e0627e939b21952646939899081d75f4407580ef07a53ade7c08f8f07d63ada9a8d7bb208126464c898210b624d429b5c4ed26d54dd63de87c9120d4dce2529014a6db3ea4819827d1db14d4e2c5808689cf22ac27343498692457a9a0c28306594cbe80b901f092a4062992d273294a1f9a986d7b9092e5ef293cd27917b54566ab391592ab14bce0768278825f59f4b84812d025e52ea976cd7b0e514b9e93980e303252646939982113225efc16550f9850643e296fc03f2681425680a90331db242547d4445d88ba4012426c84d27d947b67588ed31d9a24bc7714cb5a3da328610d821303d9287e6508a1f1c5a32d28acc15b02ba4562969d23b059d4b0605494a6a57f49c40b2910102620c7a95bc30906160d0cb99822686e32abc1b88b3492931a344a452b381d2623a958ca7118822b84ad08c38a1c73c248718c3ea50f10cc0748cb6a4fb1ffca2c527986c62b8293bcc3f15c24afc5d5446f8ffa11ba93ad75f29811d161e5874483bb61442e8935283a307740e88226a4e3004c9ff50b58bea2c6a273d84b0a26139c85a404f81f6013a45dd87d1175498e8c787e08de74db487b86f32715498623192aa8687089c1a1905ea423136c87d50dd8f1e58ea867cdaf212d432eb298522a18f006ca4650b591564842857d6a527793c4686590af092a42ea782d0cf216a12648634efd9e223bf424a8f04964729cc591806f14051bc63fe90dc869352dc98a8349068e1bc4afa52519512584460b522f82de614a903c1a70a454376402880d14653e6e243969521f5334e7cd82e72d2a334a7cdc34d0352086cb4a90dc9023201440688111465335e3298cd688a311441744d8986d6362232dc65b23153e4e0ec8e1a8cdb481c3364f879f3648bc7c984991f0d48a63c98528a42f086c11194cca2d345a47018b88a2d3380c8b4521393ae111c5975169942a02d4578512d813e10d285fc4c327f542de21182169d933b244ff50ada31e1f7a849cad71e4941be792900501f63b42423cb47171a278c5c2884717053ba661b8a01188230e44238bda9dcf56b42ce4d11814e34425ebc131122d2d66270909296670f441e985b928e922fe27883d28bff17fc85646339dce41bc7744629893e1eb489645ff8bfe1b0c00b9409216d17fe2ff8633117e13c400b8bd708ae04ac767973f300517fe5998607117e20dc00b862922d2115c35f84fb2be617fc5ac8c831b8e5cfcc0392168bff2dbc2ff90bea2d3005c85bd0b722d228025acc9e3149e2e345ac80712c0142fe5388c412e3e302a314cb33117e005c8ce803b0c52032400c90bf08ae0f5490984faa17f22fc41b86cf226613ec85f9213899a484a5f0c4dd17c12cce5999251117e48a422b80170922)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9542da85b3006e37fc87881a1034e0694246808717aa55fa01bc583006e40221ecc98903960f642c5803b2cca52ec12a85b5281a043408285690ac206cc0608683220249ec228842b22be2f542de8d1287b3162c4c4803b2cca072ca5d9413105a3e24060868309ed072e4c4803b1d1a47442d881cb0a4e29a460684cb2d0e4d2400b83811ac206cc40480e5276e11f409e83d91df23afa606ca690a4e072c4c4968723a216cc746835100760e046b083792ade4edcb2e92f5253a3034bc787fb0ef261941934c0daee231ec6c0922094d3149c0e5898923a216d4746803b050604140868a6909961c3c6064ebf9a1254da606c3811ac20de406086832202123c228929d0f364d84c484a699312149c0e591d10b6a16c4746803b021a04141c08d6101821a0c93d80872b923032293c1cb2bb626220e5c98923a216d42d985b11d1a00ec14181cb1f7a369492a8e5b0a4e132c53490cb2d0e4d2426580171b763afc0d981df06ea0d148ab899b08fa0f6477c8b6116713afe26595c7019a0294c1d8be709b62d8477c978294d304140868ebf09de1de499c452783962624746803b14d25a1c9a490cb06a2005cbb8852703be455cbae93f68a4f0ddc0668791014a149c9ed956517d93afe1938ebf0432435a75fd4bb0612440406095c694d326240868105039647442da8e8d007629a422c95a5297639ac28e8cc5810e30369d58c3694d30434082843706a25694a5d851d010e4fda28ec4df24f5072e3cf898923a21714746835101660a0c13d81eb0f8e14742ac8a690a56005c079908d198a072c910952283975d540e58c0c998b488464a4c0d9ec6405493b8ed894d3262401d80cd014656948e885b5181a52ea28eca692d0e4d243e387d31312474401d82831989072e0e586b11ed23b7c93b901a839714747b58ee1030a072a662c1eb250a16d400b80cd282e549cacc80a304860ddcae38563035a4e6cc2b92230d4e136cb704a698f8e262401d81eb250a47442da810d2a4e5694a0b8a68981b0ddcae38309035929a62c5856330ae137c9114989931229a4021980c94d3262400b867f131233145348ebf0996177c00b9481022a2c3c33e93d1181a194c70b845f09fa084c26d84349d7f005c4c485df198a1f0c3e785590cfa59d43298565002e045470b845f042610d46f4d0832a4126f63d889bd2095347e82187af20892626a208988956745247ae4989998a29a48ac8491050609ec07989890fca26d62c1953893133314534827b050603cc2489539022a162c29591590b0656a492a89893122187c559498981e654e44c48361211926265aa9539211a26247be921d136a3afa559c1150b16456421b85531a3e106c9d58ab29a3f101ca80840494d33314ab3801714d2177ca20915b04aa132c00a96750cfe552433e950522f2194c26e971a94d33314ab38a6930ce485260fc587171120fe1ca804d107d29a6a208a68981f00940158eb094eb17342e3904894d33314ac88115050629a427985930b1642e2534cc1f070105de6078a7502ee29a212fc5ef04bd307e1a88cc5022a10dcac8828304f603cc3cf83770f22422cbf28fbd09960c9c18f833709fa136c5aa93ab1bd2347c5599551183e3dcc8a69277829201f2845c3770f22045421b80172116420ca5184212f11422e1938115002e13f4a51908b09c2108492b5215847e385a662ccc52ace53b4ac8823f22ae045400b94a2a41335cc97a4cc5802e33143b387792412177cb315209998a1de49048115281a10dcac89567002e3e243f28583242a090c2789769271e3bcc6849276a42b160c08a8437002e2daa7c4c58b1f1148266628115281a005c1c083770f22420cbf2852b0b16528c21093ab1ef9331608a9567002e13ec27f82430b26162c088976901be331433f8b0f0bbe2ef412a867d2cea463c00a8c730fc21d2490a4cc589fe04542c592090fca160c662900ea413045427f858b0b26564414190b9864e0ddc1c094df0fb9347e85c8d1e9f133e242b14621a4121882acac76f2b294336b2d8d09219956b614191d29e9f5c847a7833cab531ffc40387dea6b759749ad897aab4f3424806559d8bf60f5aacdc5bb2b7e4ed2acad17d27f5232606e88c8a8333da4a0c8eb08ce3191c3384c4bab26312aac3c0e52b0d1d5e30a8756ab0f005c22f557fa00e40247ff8e53200555f61b18b48aae735ec307557185ca0b9c8a8c01522a155b63e587bf2e65559657595f918f541968328c491ef110260568408a2eb1f748ba87e4844b16c4112524fb016493aaaec78f2c3d30368c78c0caaa3564c57252fd8c2a3c12055c0ab06824bf482f54ff902213aa98bc0eb264942f685e93010fc9483e9078b6ea17b1ff440294ff262d42ee60f90b9a17a42ec2e690b8a17b171c2e490bcaa733b447d1804b29433ffc7688cfb201545267b483eb1d613afe75f82f5209519c62e68671229244fa6c4d79327552dae6c48b6b2773564c08d525f862e0c6c300925ea67356f42094fa79f4e2b8499c8c3a959f2d3c1b38ace85a74a8416990a72da946a600b91a8908b174442251a9886e46a45b049b5a38e238c42e94a1017606f47b04989936a3d7228ed01d1f622624770413b8276147270bc0172a720452649c8050ff6385a28ec0ad0a3a324a3cbc44516890dee9dc837a8a434ee48fd82a90f2e) (ReplayFast.packedGroup 6 0x269411083f106ea5014a628da517ae4c242d88d632a620d44889814107de0114bd7846287df08842ae8fbd1b4a4aac2ca883106361b2c1f743f1a55650e456f93a287df088414b805b07aa13ac1e28ff721da4cba1e2cc7d1506305429343bd867e501495585950aba07cca0487e4867f50142ae81cf298a1f92199d81b0592159213acb7113c238b45bd42378ee64e0a0cbd19904ea07ba007ca49046e208c2be874d133e2674266873102e227745a887972b6e0cfc99983332aaa549492e89310bda172424e86db07ca013430b8027024a23ec48f8b45109e21a44b7807910d65d0429e83bd29220f1447788eb001e244c0cb982b07ea143a1dec46b0ada267434588ff27a60fbc5a18a2b169a0fcc1f883bc968b049401385ed107a2434343893f292260ac1f880d9082d27764118a4902e22d1400b89dd25c229224e1c9c322f52f4e14d8bd2a56f559c945d32922d5114695b8450a18f16d42d890c729093a4e41785d50f7a19d435d8e932165159e2ea85652f3e4a2a1ccc3990acd4ce63f2981b2fc94bf62af980103e20dd44cd528588ae44ca93bc4492291488e7fb8f591e463fb47ed894d1ff9434e361978688bf434c22f5215a6fe621a904c387105e15943d1918f04ce60228cfc25724a9055e36e812302ad463622b919ea2b308d49d04ee588b2090cbb58ee520e5219e06a868d10cd3abe0b88eaea29308cc03888252fea4a4a873c0d722e655d442f50d78252317a712c6531c49434615395c6a19b01fc8b550c3a2d6046285cc1e7025d42765828564896712cc9f3508d919e45ea845d71d2789063611e818c99e3175467850838ffe578283dc6bf0b4e5a22804c0172c693f5614382930bfd3e2671497f88033195434c8a331e0a2ef4b2e80190e8210d2782c0eb0fcd3bf64558a33091d3b2e2c590d3294533ce3b78cf29ca70bccaa74443987e28042218c349b770da4c504c538fce10d410d82130442314ca6e4d238e8a1e9a5f7c7450f252fae038907097873bf484e8f0496d7564c5cf4adb9faa2c1a4e7d07b2039017680f8ee307d64122022c037298a01743bd80448b8307940974045806e01144e78adb0b821f940f381148b83011408a805d0ece1de401b89cf039a079c01c8045047e463456d8321002e5a1c08c8dbb22ae4edc2e0920902665044a268ecb04a92b6e4e78045006e079408a49cf808a00dc9ce8114808b017401b89cf047e011456d8e1709e608fc2c5803f17852b6e4e7823f008a017419080371f12385c1a88141002e5dac27884f31ca222fc9d5856b82ee01865388527187d01164e7823f006e09ec0798039020a094406081e503ce15aca5d87e51aa200840308491008a444ca5093ab2f89273e02e80372bca273c00b8437248a444c3f2858316d5273e01b805d07020ddc41687911a4526d62228ada9013273c80e405d806e51845f5805d0229192e121974c80bb00dca62803710122fac02e9215011501765f580371012022c11f976904f6005c079976b2f6e0a0c01f825527ce54b42d885c50b660174b2e864b1ad62fbc8a68a412e0e55ec9978c36901326d44048beb006e0c9c141915923c261fa582c65d054d26d64048a2517d6124401b827b01e60a0c8899159136928962ac87e490132fac01b95672b22202401b803f04aa16cc1418beb2b2228948f08e53054e495458283269ca700dc8f08beb2ace571a404c8091ca654b27c4d113006d192e11f95670b1607ca29bc5370c95394e06f947e97df2dbc5c18b8d25fa2e2a5f5cbeb28c200da5f5d40917de2fac01b939d03ce1f94060823f2c5a00e400b9687023236ec8ab93b728fe04cc96e8cfd2a2209542d882171df23424b2d90cd2c82434472990c297df00dc01c8105021a04bc12882270182551a4c4c98916dd2fae01b81e527392f2e9b584fa91fb2f2c5f58bef11fa2ea201bc291006d3dde12180e508b204625c9cbe515922e4c5f14db5af4e2fca64fcaf3088a2bc2606cbf3088a2fd2602cc052215292ea2a93c1269526265c48445171524d63588db48e1b0c1c22845279052292a1d7c3af09da5362055c3090156089a0ddc1bb0f3511f664f866919350f6600b870c806f2624a0480368697005c5b041cb8b165dc201bc0370922072c4c4803b050609ec079834b2692510412a85b32eaa54e423e858307b256a492a8e5a88fb37fc2af97c487b3160c8ff8ab6869700dc24881cb131200ec141827b01e610dc082810d07b2510412a85b30b6a11f472d8da70146495440395390b0606943bb834b2202558223ec5b5092203cca9c858308fa160c293855b09da51f2293d7a71eed11f6b8795630eed0f6601b84910396262401d828304f603cc3f2855f2882599406680a323fe0d2655b9538806f072c141803726920d243f28dff28820f621a4c0370396262401d828304f6149ca2082550b660f64060956f054e11f461783491e2911f6079847d2e8e24d4873900b1eb63e8c768900f004e532a1ecc27b0b060f62293c0372d0e072c4c4803b050609ecad49255288209542d98e5b0a4e4aac12195268a4f4d248ff95a924aa149c2ab8a69aeaa483a293cab707b3005c23e893521ce226c7ad40378396262401d828304f650341ec87e504aa16d401b85271bfe1c5c0d081a5091a021c5ea847c8a4f1f942c18e8f08fb03cca9c40378076)) (q (ReplayFast.packedGroup 6 0x1a6c1c3819f00c21654418855d03ea07bc3e0821b027e2a8c34d8387110a44dc365907b09da142209fcec90d9504de00a801b1d2a624a028c0511d2a0baa043c19f106215743c895ea80a34ffc0fa403d833e15743f28375006e0e1c7de86c90c2e20c43ee97ad0f161e3c34d92ab310601842ca944123a6093c2ec824d22d607bc2d88011002a086c1ea936b00a2021c61b8a41170500dea2080610aba4aac2ca803d03de06840d381a3043a086c0ca81f506a247f401b8459033e20c409b84f309e2493c2448fbd2672021c20582750efe2e0a09bc0610aba4aac2ca803d03de06840d3821d03ea47f401b8459033e20c409b84ed0f2e185c87882d3027e087410d8da50a3d0b4e5418c7d186e31fc93b8a0e827f1f049ee86872eb24c3409f8a82826f01842ae92ab0b2a00f40f781a3043a086c0fa91fd249200dc0cf883105a612443cc85b90b6616fc34e878d1bf6417cb9986f90e5e1d2c293831728e62bfc34e81a704360d4421b866130d621b41fa95d7148204da293c0610aba4aac2ca803d03de086c01b819f03664a8418784350a4e107a3ccc49100c215749558595007a07bc0d081a703ea47f4924819f0366185c20f8327065a1e64135959a8f3320c48828dfb0b6a4daa169c0610aba4aac2ca803d03de06840d3821d043606540fa835123fa00dc22c819f10621e5c24488470c2e43c477482750efe1e64a9e82d3084229023bfc7dd010e1dfc63e8c2b176e263c50742d3844a178c744427585a61f9a09fcc7d186e2edc63f8867141d00f6a7a8037007a4aac22c819f00c220c42ae87e51b4a3ef43ee837504ea074c3c7878b1d2a487c9b58917170e04fc2118ea726b2572209fc435007604fa01ed2ab08b2067c418855d2a864b7401e8da51f7a1f7427695bd0192390c4058c05243e44b201bd441006d185e03092ab0b2a157430b47978b7216cc99f8dfa8c2f369c435431b93e2283c5088325137d085e4108d36806f01842ae8037033e1f94a7a81f4806f4aac01b8462826f04dc6328a7b22b2315a09bc82929b6233c465897911821d545be8c2718ba4ad45d94037826e067c03092ab0b2a157410b81d304ea04140858e6b06360cb4a7a8036863720c427984f10ee61dec3ee90dd1989085e95580610b2a157430b81ee826f018495585950aba04dc3cb81ee826f53d42ae92ab00c2067c10b962b086e20c41e28869186e067c418855d0fba1e2c3c78fbd1b4a09d40e980b3042e0dd41a88061255610dc2ca84ed26d6132c97e884f08d6104c09b831b01a220549e692c3104a319240ac9f913de281474f89fc842f018495585950aba20540f78275042e23acb15863291d71654018810b1cf5085e9ac8216902b074c3cbd2610c2f086c94581928b6f1f741e2878d0f1632a213ac19f1062157440598b0833f018495585950aba502499b81ef2ace1e5caa4861700c215749558595281207bc8bf85df04aa00540088a1d269a4cdc95488150f2e1f5c3e2837506a207c42db963f0cc620c482f936b091a021c50f88eb05060a4416592192756280c5d782751846067c62648eba812488a435d59f03dd21a683596792d363dea427c59509f62f2c2659371020a1c3a40ac7970c2e07c495585950aba3b1cbbf81d32ace118a3cbd4410c2e287433b86170f8a4aac35e88310cea1f5c2db963f00c216542ae917914661ce440a81ef0436104c3cb4815a556185c3e288310cea1af433b8017146645e439c87d70b6e58fc0308e951dfa1e5ec0084fa8c2f157403085dda81207d20f8c061255616542ae85dd03e208740fa96b308b200ec70d45dda5561164c4185b72c7e0184418855d06a20dd43e287d72a92185c10d821d034245fc343879709da17749b54797aa924abc2468087170631f45078c2b18f2067c5db46878fce429c3528c072541185e2ca94f68b6f018495585950aba194c87894f680c35314030456b8bbe19f219fc51d044d0186889833f00c2149e41894a5230e0dd48fd4061a80a0182260d757075901865e4806102824aac21b88310aba15f43cf87e51b4a1f740f2877f10161e3c3c58bd724361304287d32f2a0e3c42260c1b30982152c49289291256237c4ab89730a1e149c80f901d130e3f12293d1c71fae412a287c90d1e6e3c9c7908d251e5e3c7c79a85d10726092c36e93e90c8e18f41d28d5f0e621a1c30a911e898306cc80c90431f962ac49be441f9ff63c8c6d88fec80c3157419f84c3095e368c2878831298a1f744058fbd0a4e073c1a884c125561654bda841f0816620c22c841b044e55a40b58d6302824eac0304527a55616542ae87e519ae07ca287d42d03ca1f921facb6f170a2e345c585b716790fc65fb8a6117ea2f6c1f7c615219d0f160f087dc82ff05fc87943bd901a205493e8b4121050cfe01f833f27ce0ef219fc33f280a4aac2ca88310aba13b4279815b298a4c24a748d630fca36947de85b110161e441a881e517ae53cc1f786cb07890fbea98815b007e0fbc141831f26d20a94a4643ef95b20c6413182a2878b444c0a083270ad618cc3698f53020e24da1dec33f007e501495591132c7e05042ca88310aba0ef41a88375298a4c24a748d631b4a3ef42d8880b17ae269411083f107de620c077842301da266427593ab063e30e465383c487df0cfc418855d29d2202c9558595007e) (q (ReplayFast.packedGroup 6 0x2e1620d8eca96a3012c01485cf07fa0fac13e85ef11b24ae4abd878319ca223435782332d224fb2477c5d911dd2d368c7857683e319fc231846903e2032a42dc5cf10b5219e2fc886696770a148b54a1d833e1b323a2c74509e2117a229d655293210d440284529323032c7924921a8b639a434091970ca6264493992f28def2fbc51946ef8ba65b3c31a90b528a90d3e14784b9126a5d52122c0fb2b9906a6b80942b00a601540ea4019a88209142af8559281220bc49a801700321b4434c8b7107f247a47964019848a1f6c00c86750cee2d442af85590f861af441784fd102228cc3d18ab71c1d0066122855f0ab214aca04801700321af434c83f922d10066122855f0ab21f0c3ed94090cee19d44178935002e1b445f8846103620d3c1c181a9312200621a7c34f156e3c921a7c01723d22adca9f85bc848b1bbca04893504f62cec5a68245069e1816a6281f4869f20bc33b86750f8a2fc41938739143a1592122c6ef048a0e141c1880b064e0ddc4904245926a20bc13d940916762d343688017069e11846918935105e09eca048b3b169a1b4400b834f08c21bbc3028423230a09143e28de922f109163f0878f048a104ca6284ca8c0b24d413d940916762d341a786770cea18142d4c73909f90d3e49a882f04f6502459d8b4d0da21bbc33b867508ae00dc27685a9069e181439c83268c0b19dc33a882f0f460ddc30286f696ff47a45ed8a71313a2b825bdc01304a92d3600b86a90d7a1a646dc8bdb169a0fe427992f909da4ac25a6d0151e5a40cc9668fa896770a0c377c67716761e443e29409261207d43774b3b8cea20bc49a8b3b220a19ac55c4b3b8cee19d44178b4d0d7a24d43f094c516765a5a5b8c6d10d3236e25a8c7390e3a60fa5a6d409105e24d45a6964b20e650d43684b4d905e24d400b86d11fe63c8c34c91e9006e0fe259dc25704e21f6c3e291db16752d2e07d94ca94934e8c6c74a039712278c2238b6e937b27c421e844717f524c610d821303dd1bde88289308de750340cf43a5a28e449caf943438986560404580371a910c4e37b843484a348d44de8d1e83cf20cc92141cda5b23a5401c83132622474c1418251280a5024b8481e703ca1f940ec81cd261217146b19441043a35442488343044e0e94617970f06121bca1a1c21d04423e4a189d40528124c242da970903ce079412891d3265a280c10e81cd03b2016c0f280392e1e1bcc9c589c90626027c1a14a0394061f94aa08a48968b2364c5388da9683079c3f24ad9a7ce143a128c21d04a239ca524d4571c322f621d2c5bd201640348078fc31ffe401c7d183a50bde292253dd36d212929261cc88d89483176449a919a943f0c9c1968283257d200e3fe8805101a1a7210ed847043a503c059911319ba50146f2880310161f841c18df71b8a36a46e582f10f62501a10ec0b322263374a07821d140b0794ae34a03a0fa417482b87ad20b5141e016850693fb00bc69049f98bb63a4c9ba47758ba651543ba863493bb038c86149b79b4e5afc0f6499f9f623e7478e8ab11f49161e2c38bf2933b3f7c7ae82f3203d0cce05383328de7069437983468eeb1dd43b195a2931f011419646ef956e3faa228c6ef08a1003e5fb8b4f001e2d2a4b7cdc923fd256e3fe830b17f9255e41294fc8de301d411a88290c32375a376c72f1a5d1b8e3ea84bb1e2639a4a2d864f28960dee2ed891f19c106c61c386750cee1af490486f101d61b149399367262e3c145ce826703621b8c1ba92410fb61bb41bd4953a50e530249ad441033d24c648f87e10d01247e3289164922f308c5b98a03175e23fe14d93e48af71b042e9857b100246e431c48fd894a34a2477c2871a7522662ea946690db18ec91385fe90d71f5ca94428d851a45aa434c73f1b41219e3bd922c90b303ec49a484f8096336a423c2912341205628894a484a3377c029801104a2076436940bd8126226442c895523d602f41af8d828f330a3c022479783be42dc753437186e22c5a3bfca332b391d2ec0e8b7e85a717543b784bb05a626da34ec56519c24cfc0fb468780b239ca30bc03f2621157604a912b12b64c122a6d04d1ede413c7bd42abac620aaa293d5a92a69147e416862b0c6242b2284d7b1081700dc27f43f5938a0e421d7ceeb20c2153483643178ffa5b02169c7cb0f7e22148594275af4a254a0d0ca0f088e31ea0cfc2911fa900f604485fe806f20c40cf8037007a06843b782258e361c5453b41a1833e00dc2ae81a083475e8cbd7403d8aba00dc0cf803d034320c43ee97af2f3e058a0cbc3af304217fa09fc633186d021e03889d680c323f45ed403d810e00dc00b8e4325565c0409f84fb0aba165403081372a8600f4c41819f106208943cb83d5231658fc9ee9477064e09e42ff4087827e4aac01b84fb0aba16540308017026e550c01e80873106067c41881f503de49243e0821d034e134483d93dd032e0c9c3a494e528ed065e11286cb2a7a47d440685ff0022266209fc55d255616540308037002e04dc01e8087033e20c4276958f0e3204fca7a81f503de49243e0821d12f65ccc0cb85090d95065e01b988300c215749558595095a368c0cb8721033e563c04388311c9e15943e0918f2d6609ac85e413f806e1c840cf958f1062550c8b5832d0bfe489c365403d807a53d49558037007a) (ReplayFast.packedGroup 6 0x608408280e301ca040c01d93b70cc2202c2088adb2b5a095c06f822104260ad492f887b04f603cc08280e301ca040c01d93b70cc2202c20895ad04ae2b6c15a82fd29ea00141ca809d1dbe17b476a4395a06617b4810409d81e602748248f6920463f940138d2707c60134456409d8bda3fba002cadb2b5a027431f8395049616847f08fe51fc600147664395908620fc7708ed91daa3b8c7668a7528e20e54919483f907e3fca421d0472092386c7b490231fca29d46938395111520fe41f8a750b92412a41fcfef000b3fec35894891f2a252c01388a91eda00147ab409d9cb6027215ac35101660b7c7469755174e2f745e882c30536228444e82b4813b047404e441184e2084c10d9359102d027604e8ee11dbe3b6476a8ee31d9a3b1453a8647072a51c41259232813b02747f94097a0923da47e68fe5012e406a04ed18b082240a47b490231f9a027401383e3049220fa208ce1f07da3f047f784111fe1202e330880b10852b6e143919c908756b47f5480b8cc256b407183011ff60abc7e04789a032173c8214661807647d416bc10323a647442ec82710f320a5a164c271059242720becdad16dd0346068933b06ea19fc56d8b35160e2c5c8e98f0f0c9a4cf48b58163203a3ec4918914d222a17bc81c40d184e22c445988b07162e1a341a88379163e00dc14d928f165e1e2486a8b2d119658fc6d181a7232262444cd91bf05824c2c7df89d701a22c9c16b823f2c461c3c58e916b02fa0d14ac846218d36562a2b0d00908d1138e65f9140872f00943588b4a870b0e5c04a884284e351046e395d704e2138c2f78dcf070a33ac13e93f519c9138e6f58dc7052251e21c3c5cb17890e0e02580290b9617bc1f58620807b005c01e421589b604aa0f6c58b097613dc7658421170a162c25d84db09c613841e58d2d2212560c3b781ed2c46338423487bf0ac248a42ed97ae83db12ecac19109070e0e1410a83831016526c3ea87d9229e502c330940f26ba49c40f64d2daada52725d2c58b097613da569c5db29a633824fec4db28d9263641496b692bb037c396916a8f7309ec3dc44bf897e257438c940c897f12fc30749859e6a03ec81a48c385ea230a4aec7731c55231e9ec801509a1231625d8236900700fc3b984c31006287a461c7b115a51ee6c01807300ea26fa194c2f30dba23f4ba188d90e9a22a46e583288f5312942e893d68f430fac349433589b60cd2388cba523f516b613e8d2c812f12941c986dd004e048c125892f02aa23f4ba18845030e236440c88a9012e349c72981991b3903662e686dd004e211447e97430f521e8446c80d911b5096e252802f07261b740918711238e16b44fe87a90f42236446f822b036a22a44af8d271ca64f840b792fb0e66231446388c3117208344ae8305011e190412d4693805e1294422461d80764ea22f4c5a30c390e6e1f48c36866b12a4686801d07350af62668d4281b324bc0aa822b1152394c0cc8d270dba048c12584a5005e0e4c06c83350c8e24fc04b8d9d0bd256ea04bc047012e20ea06cc73302de048c125802f0726231446388c3117225e4106895d295e02fc06c85e90d56190415e8692839306643dc81c9130a263448a80470419055e01381569d6b17a4320915480f30ff4471885511b222341f585ef04fa012c1df93ed23e24eec77f80789d3f0fac13e92b882e705cc88b4e89894a3a2243cc2b310f13a4e8438f7e9b3b36744bf80be90f31ebc2e688789d13174409186dd266110be77c842f07f22ce273dc3ab2a71211642298509c6b3e8c2e5935696970fb45a54e1ba0921b747f24e0f802e19f25ecceb72e923adc1f68bd89c0f38d4bb847118b9a1c4492391c6885747ecc48842b20fd360e148932a853f1ebc2e686471b06254488c88a9053d37ee1f48968853f1b7414f4df79eb60abc7aa4de5809609f4b554ac596c200dcb9c466d853252da1e3d3ab1d9e3fb47f78ff907fa01342f683c6853b12448af81cb2e79047e2e1918f18e61f8a024c0930b9e2b141c98647037206d401289970cda25a445b881b11b203d488c829d0d1a1ae44b5820d023e012448a4dcb85fa349a0d4c10b035137162af8557262916462c887cb0ad136c62078eca9b5336a42b4856309fe525c4169257304936a625d8fc70f961efca4b8564843b0874b5d426f847e09ba199c4a11039088e11183329b4f087485c4d8f846a0e423aec21d0eb933164188cc49aa320dc942495b901a256a68dc0e92fcd1d1e00b874683b3076410e8d1a9a77171c83c4d379c7a4202694d17b1f69348640690a29a3f17547034c258c9e50925f0cbe1184919b62e7866c99bb08fcac44ba1a6a62e8266dc483295119ee2df942e825f087409743b5802e1d1c89083b50cf533163c79704890724d43684441890613da21fcbe517ba10fc2209084994f34441534c7985623e72632c01707f13176410881b18cd315e02283229857028c8d14c27a6ce117a611d22117c9305687485c304d60ba2603cf1928ea3d0c0de8f7897fb19541538013266916a640885a896b7038c5ad4bfba1c65e9a297cc430a5e30ea5f8c23506c65dec0c44bef9dbe03ec8194bd99d7a0f9c75a4bd78f821f3490b4bcb904a20ac6304b899052207c64e494f96de2cf44a78b88976720c458d8598970f39cc14b4a278056289c0de800b02a1)))) (q (q (ReplayFast.packedGroup 6 0x2ece1388bb2969b09c45a649f984e227e2691c2711a451bbe13886ee9d2f09c49e4479784e21e5a688c2711a211a76138869c8f3309c43cc477f84e21dfa735c27128a11b8e13886e285a709c4169457b84e215ea2b3c2710acd23ae13888ea82ff09c40bf404584e201122e0c2710b8133ce1388cf29cb709c4ace40ab84e202aa228c27108a1314e1388c529c5709c49ad4e2184e24bb270fc2712ae51476138851c9c3709c47cd4de984e237a270cc2712c4d3856138943c9bdf09c49cd4b5984e22d626f5c2712991373e13894829b9709c48e0494784e2251a6e3c2712421139e13884e699a709c466941d184e207425f0c27117c136b613890fa83ab09c40ea4d9d84e23bea6cdc27120bd04d613881349b1709c47784cdd84e23372649c27119252c061388b009af709c493d4d7384e23a9a6acc2711ae5351e1388e149a5b09c46bd4d2184e238823d3c2710f4d345e13891788edb09c43b64adf84e22b7a519c271146534561388e6a9a2709c492b49af84e226ba678c2711a4133be138950899d709c4a5d4ce984e2595a670c2711bdd1d061388740997f09c490c4cbd84e25372653c2711e8d31e613891b098eb09c474b405b84e2016a639c2712289017e138805e98cb09c468a441384e2104a006c271001917ee13885fa97bb09c46774bd184e233a25e2c27119792e9e1388ce096c309c46394b1b84e22c6a4d2c271134925ee138897a924709c4491490784e2241a45ec271117922ae13888aa910b09c4442487d84e221f240bc271102d2d2e1389156900309c4400478784e21e1a387c2710e1d1c0613887008da709c436946c984e21b224ccc2711331192613886488c6f09c431b4b4984e246522d3c2710b4d15de13885768aeb09c42ba456584e21592113c271044d21e600b8d8710f2609a5a1c271253d2cce0bb8c3f30a629c219fc271067d2cb63b784ad19e12c7e138882f0f1e200258ec27122c61b248824b17a41609c4b4a88aa94af08cc9714a27850e058a502c2352641268e1388e5101e22692482c2ef05e23db21a9c3531a2522de13889a2915b2014987489f98ca2d82433c28b10cd0dee138837b06b9222e49a86cc90f724d4926487983621182424c44908762832134c1b304d22a0c7838a6084d305241344843adc63dda385c171105659a22d5c271100219ac14b45a39be25aaa1d5c2712aae106c194845f0cb639ac27085932e650ca620d8b3284c309c426d946282631b3486f400384f645ac001407785fa45b2001c27b000601dc8e98f3280ef000c13d80772552411a03bc0770756222c0018faf009609ec78791dd115a00a42e782b3238e236447188df11ba2234437885d12be255405e8329283200fc8d592650b6a21ec3d788792366167417885a30b5619047f2870b21ee04c441082fd04c2210c07d889e9087217448280ba8653289c0de8d8a80ef02cc0018ded111609ec78791dd115a4aa482391c711b222a4a98941906523f3488a8076865309ec1268013049e16cca989419267a000c52b82a91086386c6e9832f2a9901de8e388e310ba00a4558944500e60122001c27b000654c4a0c4003911609ec13e800323a63c72001cb1710f6222c13d97651e1e4774456898111c6217442a88d907d6172c13e800307564aa47d8807700de01a40aa8f9f065204945028d53133635647ce432980520e4c13d8915163a093a03bc27b25523ec4424824f0652055403b8f9f000e295c63c88b6865300a41c9827b00d60ca448a8f9f163b295c7ce48498052002c00480b7028601da001c98111c621741f585cb00520bd40de8c750006002c4244b1784f64cf2583c6e9258922b6248888b2eca2c1ca0c84a5093621ec4568a04960f222c13d803f24ca21ec24c9311140b3eac81d48ad8dd2183a445c27b1116228699e8ee2911709ec76f8f0f1da6222ca0c84a52a96005401d94c7297e3b848e388a111ba16ac36a86dd0db625547668edb05d60cbc44b8ec51aa60eac15991b291433b7c44594192a9600eca63827b1d863c3c76984a50b960e4c2f78247238e236446f88dd1152351c49f895f12aa3b143228ed723f6093c1978e531d9a295c1d582f510f1222e13d953090f73b8ca978fb290873e7c766827d1fc920fe852963690170a0c863825290071a649b290c08ffb4d9c07584f108cd1a9e01b845e835309c40d445a182923dc2208c271194d0e86a2093aa86ff0e842cc433384665fa49bb42d7a47a585a15ac333247e345a04ed4f504e2040c04e400f84e2040ca7a800f013b01148e9400f84e253d415a803b276e038c109821b2c563a348e882d70b62205c04e827101c6086c10994f505ae47442d8881701ca005c3538e8d06020ad401d93b7000a0384082822106fe04f44cc8aa1228e1ff4402800f2b6a5e3a1bfc2711b360b7c18a8ccf1692132c0f5925706fd0ad620885a1000a0ad401d93b70262038c10d8301068e38645a145a184e21684138810310150ad61388103056a200c405c0452a61200e13882b50b43178c401441181c60c0401d93b70262086c50242b580764edc09880df280a21eca2b400581c6086c01d93b70cc256b456d880b29ea10440028e8d060202740f2970b2b8d027604e8db3027a0b7c18a9477056a21a41bc42b5820a088427d91610996192caed409d81ca6082002c0e50cc2) (q (ReplayFast.packedGroup 6 0x32447c3350a32399c6fc85d109321bdc2388e7912262e1446f8fd71d35146619a88ab1d4214641ef896c8a330cd44558ea1005a37e42e883f70a3239e4748888f1d363f5c46c883d078625b68d38d0e911f15bc2b6888e915700b46fc85d1066a15bc2b683dd0a0e0fdc28c849f1cf23a4474d888f8b16144462d4735878246da31bc56f0ada14442c58c8c8a2b145419f4335a8820cd46e844e7a87233da19ac3351bf2174444786f7093e379c6fc85d1066a223c37b849907ee18dc2b8856d09ce35c46ba858b190a15dc26d8d7d07ba35a2273cddd1bf2174419a888f0dee12641fb856f0ada162c39a8c8d0aee22ac35e8ded1bc2139c1ee8dd491571cd48ad867f1ea24912447d4090c6e531468c47358d8a1f3c33f46ef8d7a59d219ac3351bb118de19a8dd91bf25104a0483351a4a18dc2e487351ba119262b7856d306518de3bf86370aee352a31bc6370c9239dc2bbc6c30ba6434c58796750ca215da31bc4a50946392472285d30d861bbc3ba8763161e59d431b46498c92174437b46499c921b0c2e990d32cea194457f86491c251dfe69e8e6d1c7e174439ac4a50ded0cd6a048df90e6a34f419a857ba88238fa19ac6530af63a1444c879f101e3a0c3e187cf066a12644478e7f2a921444455869908090cd601686530a0e396419a88df1302340c2ef977900b21dfa44cc65320a5223e25284991ae24f7c73f4335922611c419a457b8ca64a8c329879f101e3a0c3e1857b2f0d1cd6a048df90bbe1cd2407c56f0ada3f5c24f97748e6b194c869867d0d0234946f6880f19da1cd443ed4411ba11cd601280170ca6434c6f6856f0ae215b41f591e90a3200dc6f08c5b18aa11ec2428734901f005c36286bd0ca615c42b6977f2ad2374465b94a718261e3c22b8dd514660f7462a4335866a39fa37bd83711e254522bdc9350af51a7e51986f70a2e1e4c28986030d3d1cd635e86c517c10ca626d83288a0f0f74c2883c1a2ba0f020e1c1c30a0d02b624f84a51af102a6a8d841b015202b45e6845e8d4f00b48db43c38ae615c402683df07851a7ea3b8c528b5f1fa48338357167e294403980d530d1062e0388a5725ae062a1e2cabf17e90e6ea068ef885430a841e8887d034a4712182c2392f990bfe3fd94e685bb20dc36542cb986a310c5008b6f01ae207c1b492c2854300341e9428b840e295a140c685086509bec46929284cb0034901411d8c0e000a075c0eb023a2ca211ec68b08764af2010c021090a37d208ec01718fa099408e823d046a2a5a08eca83186e5ca4467889502390996132801701d609bc52d8bc7175e08d48b597291eee23445e08967147d09be1378281054208d4117828b147225b401b88d52b2e2a6a150cc372e5223444b38a3f18d10a2e5398a3f15210a0600b8a99189a08d414588cf10ea0a047578cb08503005c54c82350516233c44a8c4d00ea13c4bca828085170e24b268367197600dc57e426f88b2090c4ee4265802e03ac5cd8b0914a620a46c788cf112a2dcc08ec0750c320a02075cbb7023a03aa09fcca72eb104760848017186e047409f826711325034bb0413f802e4954b688296823b1dcc08e9255101a178ca7a9383064e564418f411d84ce0994145958104863ddc1ea976925ba4eaa084c08123e903ae5db813f04de03ac084936706961e647f94109850a0452075cbb7021203ac09f826f023a0114150801730423fcc7678fef07c63112150d12329a23fcc767839b1fd90476071861d059504265db826f027e03ac071827b00fe0204084880f050a4d9c92a95ff25b656641a5969f065e1cb47d490371fc640847b1811d05e60b7444794b284df04fc07591ad050a46b4071936f24aa4b6cacc8f8323460e0209fc13f04de1e6422c8437002e30dc2c58593170631f400b94db26fe0a843458c688543536c468896710524aec35c8c7f0cc6575430383c4827f09bc075813f008a2c4c613413f947610dc00b8c4b1732564c57d89b313622a5c65c8ffd071220a4467937f09fe13dc45c966b183605bcb34813f0d0a6204b0b413f82de4a4492a874704ae3fec17f83050b9a199c9f086dd0e6a16ba075c13f047e038c15080eb26ce4b6c34f91bc81d70994150813f01c60a14a968cdd01d62e7451e803706f11a7e3538378854304fc11f80e302220a8492a82cb0d3e26da150c23f01c6044409f826f04c6099470a82a1155a54b40228cdd25ba4134075973f17bd2ab611f93290216251a150c23f01c6098c70a8267022255bc9b19347234e2c4caa983e1209a2f7a09fc2a104ca038c556952d19ba01141328263288203ac6ae813e955b0a14150c23f01c64954165880d0ffe0a8455691a700fe02045a487990efa13ea556d52d008a030c996825484df0d441378eb71e2909be5ea8ebd06a22ab478a823f01c609bc9c3952d026a1cb275ecebd06ce55f275ecabb06c22b3275bc0e324aa0b2c3a395a88d071a0ca0e4ca784d22baa62bc05b194d04464d28033007204425e6c5951a29006e1e983d1003613449da4a639ece315c7b284951ed90e5e7628f9d1f9e3f447e68f1f072e3f221f2cecf1ff20f947f749f393e63004531984f1799315e7b38497094640fa138c27118ad36a61388da8823f09c408f4ad384e22b4a37bc2710ded3a9e1389622901f09c4407477584e21dd24c7c271131d) (ReplayFast.packedGroup 6 0xffe01b808a85b715cc2b68c6f11d23774041856f0ada107420d82db07fe12dca3b8c1c87ff23a40a080830df21fdc0ff82090fda15b460b94770a362e9c64b963915110b6e6ee841d01060b6c25b851b0282020c37c81ff0fda15b45d383fe85b7377420d841d11d2050404186f903fe1fb42b6844d1a360b6c275873d07ff325cb488a8885b70b6c2b683ab11d2377443e83a301060864108817b0e0205a467993ab18790b6e6ee858b1bba0ffc20e82db0282020c37c856f03fe1fb42b68c8d1512305c28b9691174e325a1ffcddd08be0d7e2c58ddc866b0d7c44142db81060b6c6ee8335293e2e14a3b43358106377416d841b06690eae2618082866b51dc5d243299a4a21f401683dd0e6907663ea84bb0d821aec3b78dea835306a46bf41d18ade15b473a8d6d306a39c20d4ce9b111e39e20b3c49708e504be32887d509762e9ca1d410d8ca627e433c40c787ba0f046c840ad8ca2169a041d44102ce37e40d4810d010602b46988e45094607346b240ad810604340d481671bf2127c05681cd1a89020e041810d0352031c014842b039a06a40638083005237e409781d90a3224340e88471066a37e419483ff1be50ca66ee83351d363a2c14683291ce907660638083005237e42e888d90759074619a8df91cc20ffc733412f866a37e46bc83ff1afd031e08681a902ce0cd46fc856f0ada34c47268e450f5a60bc71d80a5025e2494063412f82ce34c46fc83351c9a06a4722982f1c7602943d6810d0ade15b409780c78a8a06cc063412f925625cc6fc890d08e2390441e8ddd066a39340d48e45305e38ec041812f065238da097c5730ae20134a4883c91c92179c2d28d5f0e9a360c7094083821a06a46ee8167066a37e42b7856d025e34c47268e4519ee1eb40e8982f1c76029460993931c6e06cc2a28925107a139c0418d9283a304bc67b81a91c8a059c698810d1bf2128c24a8d6503b23902097c10d035237e409781d1093e12640568d0b1d16076649b8cc300aa014c0ec41d1825e04340d481d11a160eac0e68d7887570cd40d48e9b1bba37e4017828d1cea02946098e610a0e0a7e8d38e9883a304bc19a8df903a200bc1ff8d0f066a37e401783ff021a0a7c8d38ea0853f00c46fc802f07fe0cd428393031ccd0746086812f039a356a097cdf9021a06a40b383351a9e351466f849f0a82524c2158925005e20f40418d1d09ce3502086c10d03a213046ee410d853e06a40b38335075634c47268e451aca00e4086812f26223902097cdf90f5a37742b7856d08e224444938545036604ba086c1a9053e0eac6ee81671a623594082810d092204421d5c1671bf214441d5849f093202b46a28e8b00724c421d5c0291bba37e4215828d021a04141ff8e75075639841ef83c322ba61421ffc5d107fd144619a8df2853f0a7c0d485111ba114661ef83c322ba23f2288c0271bf2050405685d1066a15bc1d688d9107a24341e1879d1be637e42e883ad11be24a46ee828d29263a2c73a813b1cc10a7e0a081a91bba37e414f80ad005e10ac260c10b19d910ae6fc85d102ce0cd46a78d4507ff1304a49429f9bba059c698810b19ed06a66e881d11bba369c0e88ddd0a3206a41ff8b85053e338c1ef8d68853f3774215858b066a37e4252829f0a220f7c687983d1a0d14466ee8b85066a37e4733983d0a210ffe0e881a9085614646ee858b1bf20ffc2a38cff1ada0f7c2528e550af660f4738457b8ae215b425484db195d151e21585710ada60e4146983d190a23cc25288e719c635d41e18d3487ff06a46ee85191d96162c19a8df90ade35fc73c8d0f07be0fac7338ea1084610842fb95c903aa36a42548e910f3a244447a83ff0c3a36fa0d4c1a91bb914666ee858b0ada30f2288cddd0b160cd46fc8d691cba399c252829f051a3952215c029005e338a14fc56f0ada12a42888cb2851b60e4478897483a334940b3c1d11bf20cd474381671d061eb4407857a82cf07446fc83351d0e0a3473f84a902ce0a7ca068e3e853f0a3473f84a90b9a02cc2b78571074644fc252877f11b2237c2889259107a22a44af8cad1c0a136c1798d2727c239642f88a9482cf07446fc83351d0e0a3473f84a90b9a15cc6b8813302ce38bc15987af222239b492c8d0d1c0a136c178829f085636da0b3c13302cd0a361468e3f0a8255e4741428d805a60f20e8cdf90a3221f4016983d1bc237e428c81d110fa00b42e683ad11be24a4a4988d9107a151c09d86371cc2141c1e184e71d32342c1468d9e8a8f00b42e683ad11be24a4a4986f70ada151c73a45f183fe08243f6857109ce44bc9d393f310fd151e254858b18f507464558dd11bf21464016983d094a37840e88d5a89cf15cc2b895f683a3139c248941d09be074401f910683a304cc2c581d108be00fc95944e79bce12446fc849f092a128c2738e41222635d2273c5191bf21eb4273940d066a15c42b68e371aca136ca678c85198a322a273c7ad0ae615bc2b6940d1aca04cc3638547124a20f447284e7291e38ea273c1330be2139a363c03f228517c602685730ae252441e48e490be2364c47786bf0d8e2f82455c4912819223e04a85730ade223a28cc3350a325104726488fb062192228ccdf90ba20cd428c8e67111e3a4426d813b1cf21bdc248849f283a3a6a09dc4db08360f4c652813b0b2a))) (q (ReplayFast.packedGroup 6 0x32fc94b920e83b308fc0be811701be038cb728115010253c4369968303b227249c381ff03d225ec156833116c907fe11f817d022e037cb728115010253c436989c9270e038cb4181d9006e43bc1a8897b1f922ee48c941ed83ca2d020bec1ff020608fc0f6874720d200142dc85b324d205f20f6c1ff018607b408180e101c600dc5e4820311f2480c102963f0411082e58785d32ff2247c45b4209a022483a102c0c1002e4bd4203865b23025b3457f85570b4e5f92101c1ff01c207b410183d50c06198204ec103013a0a5a101c1ff0206076401b94411df240cc81090151db2080c00195ad1fe5080e01485cb009a03cca3294871cad07fe0ff80c103da08fc861811900fe030c5a483d3234e00dc7469297187907fe11f90c3023201fc06080c316924ca410e803703fe37fc2af84f683ff0764b7841ed847e07fa0ecc23f006e07640f681ff81ca430c08c820303a607ac03f80e50182030c11f872d16921c3ca0d816903fd080e03f80e50182030c11f821d26522d246ff941b0aae07fe8c1974f0b7250820f6c0370695076608b80e50695074635e87ff035222620d0c1a1186d06a632980170cee1f6c0d486990d361a5c35d94d3080a5b343378409231649d49cf87952d1e004c8868db916de28045d58c212ad223fa0d4c6770ca6345c39c848319c21b420c5cc3d02cf0b8c570416198c6281c5728b79103e2b0410187ba82771ef4569412f96c21a02095c1d30f2d04362ea85f70ede18d449a89fe810712b44fe40018106178c8e88000815b02b491e810c815b5154056410d93f21ef42d340ada47a1754bfc80ad0b8504062ea86ef161e324c2d397f8818f042cab4955a815327fc2ea876f001324d431a40019bba04bc2c581a902c23774692887d010615bc2b680c7000200240df8543124a24a448688df02ce471c40e8101015239943b7810c820305846ee8e6702763a42004c12f1bba164c0b0818b10fa020c37c8d690836489405481ed1aae35fc6718b511afa17543b785f7025618d431c84ed09c21afc2b340019a4a21f40b0818b1bba020c0ec80011afa1dbc0868d7f238e081446c40019a4a21f401680010ae615bc0ff8209041615c42b681bf0a8624944968929107a21bc42e88df078654541d3859b0792001c00480b702a20404bf98860818f06a40c5887d1af207440f68e61018e0a7a0f6cddd025e164c0b0808308360164bc994bd24d622fc65f888509da19cc3c7872283a3062c6bc81a902c2377443e8d250106342c7118b071d1611cc487891311ce237c1e191c71cc202a474d41a990fa0744250849b1d1607b473081a903b23a620d4c87d03a2128424d8e8b0352020a0e8c18b10fa35e42498d7503da35a40ec81d11af9081641e83c309ce338c9d78d5683db058409d8ddc83b321f42e58d25005a0f741e083a883a3020c0c5887d1af2124c6ba81a98dd21244b42416183b2062c6ee8d2510fa020c2b7856d02c239d46b681bf094207442a1892911be20748e38e771cf21dbc36189f9165905860ec818b1bba349443e802d010660dc47b892902c20a340d481ed0ede1b0c4fc8f8883db21f469286f70b96062c74c86491af905866ee812f0b2a34940ec983711ca23640c5887d010612441308d79092635d40b08d7d0b960ff41fb8ce307ba08146b4416183b204bc6ee808319e61dbc0f689f908560582130c49103b204bc6ee887d010615bc250849b1d16098474c8cf303da00dcb9a8aee84c33774097859503b221f404185cb07fa4c1c68583dd1cc2081626d94bd084609820f6c6e90b261754679876f2c1e1e3caae890709ba214a0ecc35f025f15bc2b6812f191905860c5887d1a4a35b46bf85cf07ed04be0b08ddd010607b42b9856d18de05840978ddd01061fdc0ff82090fda0814258851318f615a42c881d93016325c5f99671151107662b6857103b23212102c2db0ae615b46378571190a04bcb2a843504363e3c10242db8ada15cc63781611bba020c28b841d174e08162b68c970852020a0ecc4dd0ac90586097856d15e2062c6928de7037e356a097c903031600042b781ff04161fb42b6812f03ea49241a88c8d034e3a9c5448a15071e234c4328a57187904be04181610faa382c04181610bb6240c6ee855511d2331c3628bc50d320764097869e82c33774041816103da37520b0c44d0aaa155c474856d18f630f40b083291bba020c6798dec82c3062c6ee887d0746020c6bf8161090a27f46798e6707ba3a820c5c08303161ba41d597fd08e20eac16d963f0115062e1d5847103160b6c0a08ddd010615cc2b688e918de31ec10283350f7e14a410d81ed2caa10d219ac14105b6062c238856d075631ec102857318de23a46ee80830ad207b42294205945615b461680830df21fcc10281ff0fda52c49038c99066a2bc2238c56f0ada32340c5c0830986062c2b78c3b0ae212dc61c418b85b605046ee80830ae615c4215818b08b211c4635418b9bba050421582db010615c40c584711509062e6ee8141085600040ff82090416062c2b88a11096f0b6c0418471811658fc2788726885700042b9856f03fe08241058c6d150e11640c58a1285b70eac16d8ddd085611640a08083000207fc104820b0ae211c401b872709e230e4542818b142111c61d5808a88570eac045808307560b6c01b872b2851) (q (ReplayFast.packedGroup 6 0x34404b80c10f3e06cc3f2944106ea0a8c058962b00763fb47fb8ffd1eb23fe44398fdb13363fd4aec86db056a3fc2058d7710366107a02dc097018200dc08b81d5298a1f94058803303b6073c060805b27464aca02dc05b044d02c6a6287e503b6073c1ba81ed009e025c06881b303ae03a4a209309054616c42da932d0162550440b8403228e535c287841e83af53143f283751f7a034404b804f007e076c0e793090b6216d499695410e86205a0abc059052d045e027882f126a045ca6286ca822f53146d240d181a2025c352869b018200dc310811681a30344027815703ae5eb48b141d781a2025c0ab882f03ae013c10080370032469413387a709f1075e3c8850482af025c060803702ae0dd4bf781d588ce045a0dbc82d0b6d055e06887e5012e030401b815703e218120abcff308965314a2340d1809e055c068882f03631a6c24140d182ae06c489180d10abe030401b879f0366437ca0681b703a62c3caa494c50bbe32d20e9d027200a405481a8f2d056615720dbc03b1d2a502496c923b2b520b3a0d8c5571cde05f693991b482af034402780c1006e47e422f81b101cd0346060803702ae188468981e30f8e1f4c2ab803708be49cc9b39325262e13a406841578fa61f6c1ba8097018200dc8b39363022f437c7f940e7926a149a04bc04f0522039c41780972812149caf486ca812f045c21b80e7105e013c1488097036e149c365896306a236942af817d0546055a0dbc2830522030401b80190d7a118469184f4822f039c4179441009e0a441478117018200dc50e86d1036e50242ef80190d325d5412a83f9002640dc7b19015177a12945e4891682eb1ac40148d3a81cf030401b846901cd055e2959441022e00dc2c3833d183e457c9188f731b8a12944ce40f18bde2d12073c04f05220a3c06080372882438cbaa9782812f045c02780c1006e06cc190809728820a3cc0285df05064cd4008801501ce438caa4846905d25d5459c40e7809e03045bd882d006e06cc33a801910f213dc5de8bc905ca039c40386990d7a529c65f80f1085d039e41684830e8a31d204bc77b288220b40be804f06421d3408b827b018200dc3cf81b3051e0a0c0ba95711b4a5f949e580e7054a025c2349754812f0004bb890bb23da055c0e98dd3012d055e7ae901f1fbe26740ab41d3a3e200a42d285ef03ba3eca073cda5059a0b44073933882fb1e44b2f4175809e0c84ab8855f0aae0a3c3b3882d022e030401b81b302ea05f426d913d21c64eac2348b3882eb157c2958117018200dc0d9915f17aa2ffc7138d1303d605d42b0975482eb05d48f6417d891245442434175a2be2ffc510939501f64fda08bc04f051e53140f6804f018200dc08b817503a65ec4848852724e21e443c682a90c3e05f20e9c0c1009e531408b8175006e0dd40f48da52fca4f2c3c781d306ea1d34060803708d2444c9b190df224a29ea0e9d44108d229a20bac51f0c6218ac3b281e91c31045ea6285091ac653140f48da51f7a0dd41a881ed0282013c13d80c1006e06cca9a803f28824c2489285b52a820c9c50f831f0922056c0b593690546267c234839702ea045c412938482eb0e5cbaa811716da453427193bb299a26fa08bcbb91281016e02a8936809f54c40b1804f022e0dd402d882d0fa2474c126824f002616cc154832d1821016e027811706ea030401b91d322d65104954824d049e004c00a85b30b6a0aa4175914d00b614ac2ab855f091a457c5f68a0f18f64e5407d8e0280b7093400a811706ea093c2da82eb002616cc15485b100224aa4a2091d300b6030401b92491b4a3ef4365831f133249cc86f8465235d03461ba8d11058a05d46c587dc80b74aa402d8807022e030401b8da50a56078c2ab855f03ae315c00180d1086e581c899898281a345aca20824d049e00542da848d1e9d016e08b81d300b644a40ea82cd000603420eac8052a1e088c168405b822e0dd40e992a90fba15940f181d703aa180402d827683ab000c126824f002616cc15482cd01a1074e95486ca809f045c1ba8351018200dc0d98b4703a6474c12785b3049a004c15481631ba64e54a20916b03aa274c5858d8d226247b402794cc83ab058c95480030c9a258c93989e520ce5e9c8388b6b172201bc6d541d3822e0dd44cd81d5006e030408b835106ea0b544cd8da303b208e41c488cb1182074ca20980083b327a44ef89e7186643520ead44122bd074e1ba8b6906a20b544cd91771b462e5a08bd2a92b52045c8e98ca105a20b3c0e9824d049e004c2d982a91906431c9c341d3818200dc0b1852702fb2db466c4117a3a600dc060933b0c3e058c326852700062db41ab40c3a61a376cbdc40c182fa53d40ec81d5022e05f408280c10186042c11f87e51b4a0dd40e98d730406475c8e891d3252216c484d932c8407042c880827083b350240be41d5822e05f42af80c30182041434181d482fb510411f80371c2e05f40ec81e90abe045c8b58107155907660ec952d022e00dcac341d9806e045c8b5807f047e51bc083817d2bae1e1c040816506ea06cc22f94c503b207fe151828526cd0766248841e82fb05f495b94ec82fb157c11f80371c2e469c8b5808100fe2a743ec87d30f324baa08bc23f006e05f4a788115022e5ad436980e501c651040ec81ef2ab2155c1ba87d30f8e) (ReplayFast.packedGroup 6 0x2bd457989cd15c228dc2788aed02e20cca130c4f115d9096e33492f08447206c4b2898b0e3d087624595f322d908363a392908297052c0a78a5e8413052c0a68ac8840b45ac76f42038ef617fa100c3df1ebd0446045823f022107c63ff880d16c25e1a0f6c833002e13c489e41e9904a0c120ecc01703b107960298434809f2ec40278a0682af24d400b8157170d078e2ac83f883bb31a421e8c3683af0de445694e6833f111c297413d84b24a34060c9cd26aa285205cc033126e3a5c0af40ab868640da053c837090502764de843e800b178c00286eb0f2238c4175801505ce017c00f80f32a7e231c423827b064203043944005800a54fca7a8114800b02ac02f809d01720014107821115be33ac12a805f105a0cb4148801f23c21bac394849104f643ac3e58005048603cc0098043014e26aca9c83611595027604e8005041e084456f805f003e03cc37582eb05ce38c400a801d05564e9446388470e5209ec060c491097e0d2204ec005041e017c375809c817323143f140ab800a083c02f86eb0f7a1d1c1a6954505d5001602f80170dd6067c00287c90f7a1d1c09e8cd32846383a04ec34d05d6005412a40058dd6017c0028dc11b360c243c88227068202748e89566813b3c0c8b540058436001402f809d23fe007c55d822f05aa1be405c409d81be088400286eb033e017c208897b160a16e4580832721d60cb4394830b0182029c5e8809c814f0c9c16f832d0e5a0ce408a40058dd6067c02f801f03ae02ac053800520d22c1458093092a760c9c39481150616030421b82c90f9626ac578961d159502ae0558dc083af474430f419f96b6038c386413d9c7a039422840c190625c4205ccab703c5017ea7a9543033e030489a80f303ba1bacadf87d90f9a1f5c3cf8b5500be04f40b480c3294a04fc653872103ae079405c841f0616045c71e8d4683cb0bf437595bf1e6a3c74793897511b2223412a953b267a004c00a811504f633f4a8b84d108365bec6f78f3c817306fc3c48fcb0172410a09fcb551ed63d5478b8f5d0b9e02e209ec05f0dd61f343e0813d095a2f8432b85e32a764cf430785ab273d017e37595bf0fb24a0c02f84ad2629017e37595bf0fb24a0c0cf80c1226a1f5c0ee87cd0f82030c09f87210e3a47d400a84d10a5a0cbc727811723ce38f41968fd9022a601422f80c1048613b402f93ab187229c46208ae12b422f6a09fc0c3027d067e0f481dd0fae007c1bb82df03ca51043e687c10dd6178ca9d933d0b56067c2318e3d022e2d34678419f833e29da0f4c01f06ee07940ee87cd1bde1bac2f18e3d29a6118a0f2c6f905aa0d443eb801f288207642f18255002a39f40f1852d2a764c2460898052eaa2dfa0f1cabb149e2d1c0a488b305f107763758d0483b706fc7b141d9803e032a0ebc7cd0f8219ac18a8d592209013e06a8304803f007c99e804e803f013c00f87d50fae50142ee4001800225220eac0011d4901e6000807881b3000406c41c980020722024c0010091074e000825a8263000488740d180020832058c001110d025e00087f880b700044a2401f803e0344060803717f5007e068804f01621c7404b805b018200dc4e286f91a52234c432940529ea07d408b872f1a5e318400f8cc9145a2a941458332822f1f343e0856481a3016c49a95348163025c02d804f29ea178c8a987cd0f821a7204bc05b009e1f2c3df855f0bc61a7202dc05b018200dc04b80b10d7e1192058c0d1016257b404b805b009e030401b81b32882045c24893c72d4e601420f41178de6437c1488ff281a302c402d85f3009e175440387ff101a034438e8b1d120d034602780b1012e016c06885d5076d034684181e501660d4402780c1006e3a54b5c963f27ba030c4bb8c6918f661cc50740b1812e013c02d803729ea1f640588291190502c6b228cd8812f013c02d85d530161a64b3b405b809e5014027805b012e1bac2f18e3c812f013c04b80d100b61a84c0586a5101a178ca9d8255002202c44cc94ea81a32bdc3ec92488163025c02d86a50d4220340278117052e1f6457b899880b7013ca7a805b0162045ca0680d0822f013c2f19405100e1ffc40681b32bda4924a9e91f5288216ac14b801100260054ba284d1133258c43748b5d083d02c602785e3280a201c3ff880d0abe4f1caf692492a7609542d5829700220054268899880b72034027809700b657b4058871d064e501414191f52492005498040b180b6420c1a8804f018200dc058811723ea004c09896cd2c7d04c600a93dd280a030c9fb4117a83e013a02dc097009e030401b85570abe034426284c9002a4f7402d40d1806e03040588557101a1ffc6a3804f0fb21e7c0d981d319b21884232861f0bc60a8c41f9386816310dc098405b8a56423c40680b100b61b2434b93ad09fd02c64bb833c812f53d4027405ba1be11949cb404f80b603040278097006e47e48718ff2809f025c027820100b6157c205405b80b6025c3cf81b3016203443f2944106ea55c47f68ffd1eb221cc7ed40d1a882034402d81d50162025ca049571244502c602d80d10162510408b81d597920dd461881f4822f016c05885df01a2025ca04933503ea492400880150fa2488c17585bf063a289c9218097006e3fb47fb8ffd1e463d649118fd713362364c008ff5121a0af427c40b180b6))))) (q (q (q (ReplayFast.packedGroup 6 0x5c2228a8b183236ec64e40cda652041c085984515590286aeb80a122d60334994808101be0ec4889986681bf0284b758109234e4cdc00b8ffb1a123834bcd40a1a2d603349948109048601fc040810b020633744e894410142576c2cc883523ea26ba050c0cd021651048b58103234e01fc12180a101460d2c66e875d2652042499b871726ba4c5c7c580df252e5f1206fd1a7002e5eac1f08c3e819b04241c0858322d6020412180a101be3d6c066803c81bf1eac2ba815f025a086c0718e2a819b04241c08583266e005c0668149151e098c54540cd802e0f1480640a181be0334050933702120e0430f8abb0b06090c8d38111020e31946034111802e04fa06fc0a1266e042406683810c3e160c8d3801701be041c09f40df814251ea066c0a122d601fc04080df020e0334088858b05a103360848243014245ac99480df020e04d41bc832f2dd64cdc03f80810922156cc3380cd1fb206ac19d81ad1bea12d48f341ada66e45ac040840529c6479a0d5c3791e16539a09ac9470ab607ca06fd16b234e4ca40508109266e01fc040801726de037c09a90770c3e27241a38c2f027f5eac5c54135848602849b7895d019a4d1c06f916b237a4ca40d996eb021201fc0408379026a35ac2c68551080e04fc19d82df197e32f41ed413fa68e4cdcb75824322d646f408491a70102005c6e68e1b09b613c494b87271d7d04d6121859929da1fec4e494e6819b156c9b840a1821245ac121807f0216040c09f80a10ab60d142cc8281026a0bfa050c10b0206042412191a722d602042c18381019a028470482a3288234541f0413f8206042c084916b234e4cdc03f8111035620d40d68381027d06b60818cdd09f506ae9a381030222042c084916b234e090c99b807f0102005cbc795db2cca04fc2a8834519ba04d41a38c2f1b3a0f8414f413f802e160c7ad97ab29f504268b591a7266e01fc040801f106206ac1bb87911b920424ae3805f22ea156409f91a3069a16d40d682852be621a427d434dacda45aa09fd3371062007c0d5916b010201fc1bb8dc90212571c02f91750ab20d5c3cf934701e600f4134813e8213007c4189337185604248ba953b0b6641a4a3d4109821245aa0d5d16b0102007c4188357266e0d7c0d5834d0e4209520d5d53d003e4cdc3ef879103560d547f5435f8762442c2f08a2486af090c0458575020e3e421a6d45f1062090c00b85590c9613b41de84cb020e104a1a5c72d020604d2056c0ad22fa1c545864349804a171c1f68858868341946249062867b29c461f8c41187226340b8873122b2233c37c891909ae132a0edc1db1e59021ec0187b9010e290a19cc5b90b66002219acd9500110cc645b83299002002218fc82d2b790c76412881f19950c563bd893506590c2ec0f89d485f3112464d42e782261492172c4f325b90b8e07d80b685b7284461c844719090b4611f9892859f20dc8c642cd803e19fa004c0090c710b260348914857b07d401e42ad8f921592155c5a90ac90aa63848f6c854b3c3c43642a3853e005c8f48990853f19fcad342098dba0bccba1414b8412052c51a428d980e00f2145c4a5203504aeae4812a850308fc98c834503ea0574991419983320a6c97442638f3e1aa433f8a4f0cd200f41b9909e836b06d4068417982e208cc0388262807b28dc01e817915da52e45704179807a2b840bc8af12f52363464f8017139905e601e882502f22b543a4818115c21d3451b82350722233c44a828b002e2734038828d155e186c140827e851b0a2c41b8017139a2b8401e8a37229210f45748699086e120a145c03d146e209411a839115c205e456a8af30c2a49dc6d789cd086e5ce41218843007a2b845798a3702f22b543a481810e9a2abc378828184ae3302130c63b00ea08120bcca3715c200f40bc8af30e6618543ac897f11aa425a0bcc03d104a005c9c489cc807b00f4bd38179007a15f464f8ae082f3005c4e6803d1b1a2b8209dd7f10cea19dc2dd813b188d00f657a8af102f228dc00b89cd15c201c411984f309e22bb40b8826104c62ba414089350ef649bc01e92a110050a0600b89cd146e08cc570807109e22bb40b882632fd62ba213bc89301da627a138d7a3116d098e21e90e684c3005c4e6843708ae439c57441918e722c6a0bccaf515e22bcc0bc8829146e363c4678875046a2b84757826082f32bd45788a3715e608d44148aaf04e22b840bc8321212e2b5446788d102de21d448c896709e22bb413192c9259606441dc83e315d21ae422c80e5050105e6130827705aa2b845798a37106a13340bc860704c62b5439f97130efa4a84aa1979884c705c411a8737212e233c43a8919301e06420bcc27705aa28dc579823502f22b5484b828d119e422445c86850d1a4ec48cf8ac682f32b8451b8171099a090c41488350e7e2a84b89822102f2098c9508ac711922ba422c96e109e61664686828b0efa142c1cd428b8c621dbc5b3427795e60a2c5708a37046a425c46788d311a221d4480896704ee2b542788aed02e20644033828d053e181cb338ee5158e5d44574429fa1124f1434297e3158d0a3651b8af3046a425c467887502e22b840c8806730a6050448c973907c613cc77284d515d649bc3b7846b199d09de51b8277212d0a2e51b8321212e2b5413bc8cf11724c6c130427195e2) (ReplayFast.packedGroup 6 0xd0c7b185e3233605ae0b581aa81e303c40ce8f6283070364055903281e340bc06c8ed9004e049407881390ede49bc9fd86eb1fc60bbc7f9900529ea1dc40b581b682730364819940d015503c67f9818301b20e8c055903305222c6206cd5d71fe502ae76c80d91ec602ac7f18ff3007e40544c083eb0b96181c4058fa9000603c2055c0d91ec6405476c8ff3027202ac7b1901513020fac2e582f1200a531481a86dd11be257caf890311abe1d34196827b050603c47d44139807e0fac0148bdf033a40dc36e8845027212f4818419d86863fca06cc141033a03647f9419d9db23fcc80a81f10282260446c890d107a0fac3038029206e06748108395009a4fc449d81f3205e1e7436d81ff048e09244d08fa91f92117414182ec83ff0494207890d109651a404683f3081a409a0f9c60722da353417e8fa9000638ca0f8c5e3118a07ca06ccf63202a3b644c088d9121a20f4303975501b240dc0f8877303e617b49f884bb289d03667b18fe30246405476c898111be257c471886f11b222a401486072eaa0e4c10b86dd05e6082449781551ca63a24295869301b21d440c2822b039106764c088e310aa2364486888d0052181c1c982d521f207fc7d48003205e091c0d6804b077e04943ce8d4319f620ec03d80d50466067210bd0310df23d8c80a8fe3235e1b74179803b02721a4a0ffd16d21f20bf49f68fa883e3405481b81f1097607cea7a816b005507c681b8b07205e1dcc2f185cb0c0e183c11b86d51fc662a426681f11c964fe480286cd05de30047dd821717ed07c63b9933f0bc608dc27c837f239e0c9c108862e835b21344c0402b835640dc796802b028240c45ba81ad08ba40140fa8acd0f62230c3f285df255254fc13d829105063b648198fa90b92547c81784ab202a5d540788fd6835b05045ba9031206e3cb40159441202a25347eb88d9111a06b433192a91b2e09ec14782911f5229ec76c90332eaa4ae49dd93ed077e1d440c288bb060506b681b90311e5a40547eb88dd12aa237c4948141235e2dd481a89870f5a00f47e485490a96007c6a98501099636020d5cf2d00561dcc583902f024a06ac8188497035a550c0dbd0310bc63cb480a81b7206a25d4558803d11b23f2400f8ce70e4a409c23c94a4836f40549a292a91b2e21ac13d82911f521aa48199755257106b60d58141057906ae583902f0bc61dcc25d88c51c9647247f19005003e0bbc566849b0307503480a416b9e5a05040ed81bd2062392c802415fb00a3fca09fc5d90bee002209cc7ad266a40d209ac4912ee2486c28741118f7a0ab2087ca0b1396281c4f78a090e0a08c2083c5d30011040e56889b515ad037e0458f5902962b8a066c01f2a1a033406f87db0faa1e7c08184bd09523d64a048f451e723cec7a082f50db61a4a081d50d019a040c3e787d525d6041caa480df0fb61f54a2f8c37021e49e479c410fa82e123486c40cd8206037c3ed87cf0faa033486d801f021e13fca2f8932821f043ca8687db0faa041c059879f0ab212f425485df0222227c7ba8f3e821f1f5406f81070f9e040c06690db003e47a458795491d96177cb3a867d074a194c5ac97c6819b007c087813502061f3c3ea80cd25d504d608187d510d2041caa480df0fb61f0c2ac8553097a47a43a39279027215345c9410f985213ea083c01701be007c08341038f9e1f0c40085d3001222dc35d967481bf1f3c3e180df0206174c19441038206162c0818559255e1f3c3e1964b20e617eca1095530b1e13845d98b610d3215aa081c1030f9e1f0ca86964b20e617ecaa9810f0206177c088d549161e59d433e8b1b0ca65cbc69b410f8206037c3e787c30cee19d40878699146613d425c964b20e61d041e79420821f227c7f9410382061af433b87db0cea2c6c40881d9002e117c21b80df09ea154c00c931717fa3bdc2d7410388be552408185df1c79040e58d846901be13fc27e84e50aa612e427086332fb6335c56f40df8206033406f410b8d7607c206fc7cf0faa585c6d0886921b604eca4b855309725d84a29964b08d25f6c0878dca819b1f542ac92af01be040c6d080cd0b16514c83941038f86040c084c6bb04e1040e0f888b681bf00dc08180df020f032c8f48f228207156495787db0faa517c278882d2c2e21a409d8dad186e3b0459940df8faa1f0c00b954905ae22da066c58b2c9502062c1960a80ff575c99b91a71ff63fe403f86b10102028600b8c3e80ff01fc99b81030142007caeb80171fe6042c083810f1822320c632953d29de36cc1f840a18206575c0509337234e005c7fd8d0102360f14b0e8081a88209b203fc1032bae028499b916b00ce005c066807f003e08fc7fd8d0102360f6494c959301be1114afd8c71086e5b8c0b88c8680ff0334aeb960b019a575c7f58081105a03348b591a72bae028499b807f06ee1e44a9e944121b606dc72d852b252e5e42040c10322d6469caeb80a1266e01fc040845f021604241bb8dc915be20b48b5953b2a7a0a142d985b521b621a49b3956103064342084c61f2a7607fc2d885b30f22453a066c10306c20d9c01e835122d6028499b8017003e0f14be28c0d019a40d2081c0a10206005c4c497a68207575c0509337169e295400b8b9f105226248b580671ade2aec00f93291746046c1b2907525aa05ac56f40df80ce)) (q (ReplayFast.packedGroup 6 0x98c1b480ef151a1c0c30a822312f21d4c3f787f50d6a1ed2077c241015e2a3c527836904062a2c33480011506206c41a80ef086e16649c6852b09e22a1c542846d25de07e428640ef949e000407789bf041207f45404209906a09040578a8f04062a2c52786690cfe2a0c072845909e24e345428a87124643120fec0af151e0da41018a8b0cd21a2c6e1976312d607f4480928105d903be41a8241015e2a3c527836904062a2c334867f00022a0c40d8239237638b4abb88cd15021fc4342868d12e2096c3da8a590a5614cc24f849501de2a1c27881a7168658a4858400189e608244df82031516000490a8a8c8413080c545820908b22a042798a8d156a0bfa104c001005507ee0578a8f06ca2982000c0af151e080c5458437089210ec4df8a81048603942798209007a156c276978f150a1fec3ff988508660ee495081fb294a00041a88359271629ba0fdc1a7251a19645a5800d095e0d149244001951a1cc41018a8b015e2a3c40d8a871dea1e1452c80010d1a246c02d84d9119607ec142420984062a2c2798a8d015e2a3c9a188cf12f213b410440af949e080c5458303006e00f4a4588cf12f202bc53884f309da2a34104d11b150902be5278a8304122a0c53880af149e080c5458037007a0d9c117852b0a6a2a1c6628663047a2a0415b845921950ade1018a8b14e2293c01e8367047a2a04a4588d112ce233444e8829137e112415b93d5053249cc52c422f949e080c5458037007a522c469836714e208bc4df8449016a4622117c037007a02bc1018243045e06540cd8a87198a299cb0781af2a921164960833e845f293c1018a8b006e00f4a4588d3110208bc541836d14c108265449237035502be37c8a4f04062a2c5308361060600dc01e929b119e25e4057871d151a1d5c53840af84062a2c5278a6106c20c0c01b803d2536234c440822f0df22a0c045826927023d6c54387d900be0ddc94e879b312202bc32f98630412045c3768a8c8607293c530836104062a2c54490d511a624e46cc8a7085ff13b454242df807a022c16f42f18892485213fc44911a2259c465919111a62194414868d24024f0c9a788d684e7111453841e581160792028d54100a1080e0cb8a89002e26fc6c68a70832f09fc0cb97eb1501065ea208a71002e26fc0cb8a8d104a09fc10183b9087a035c13993aa8407080c527427380ce4a4a101c017137e10f406b8197151a209411c8ac1007a00dc54791bb11a6240420c87f5115e29820cbc0170406115c5408437032e09cc4df80d714e2290c04392a52526217c3f588fb08320eec1764273802e26fc10184571502035c21b8a7104720c845308a6b04e62a3c9c888cf12324b2c176c4f1150909ce00b89bf047200dc01e83632512234c43280ff016a293a0cbc20308ae29c413f944109e2065ca5e979a832f065c319420384fe1b34a20802b04e6609c101427f802e29c44df827f1b1a2a2213fc27f126a005c043808914e2290c30389bf047213cc3bd926f0bfe095c1768a8f103e375a176c4f10ef617fc9508627015209c4ad5901084ff24d400b89bf04722a3469588cf112a290c3038089010e09fc12b893528820cb42ff4273802e0224baa8a70840751045388833002e26fc21e8a810d320bb404482f10ba61d8c313820310ce2d8484c827285e351044198b7085db005c4df8a71087a23b454042b786ce02d415b416b929e05aa16fc2691eb10b4621b889f1e1a438a15ec9ab05790b361bc801f06ed0b1666d9010855b005c166429f819a432a142c38f252a0c7211bc467046d0a0622f826d913e00aa11bd0df005508c6234802a84573624baa4217861a0b141134209905a1f0438d84a683ff24d404441f390665fac89e41f1a2ea0e020f2c2691eb5076ebb88cd122bd072639f92d0837f05c4c2941b998760d6c61c41b788862124638843d142d067621b90e32d420fe20c1c1831e4630447fb85df26123d640df819d035619fa0cecc110d7a1b143618ff91e46060c7fb8ef70bbe4c247ac81bf035606746de953d178a010c12791cd06f23b3c7f6827b0e9a2e9c67285e7115906766088f2303063fdc2ef93091eb206fc0d59337033906ae00f803c833b304435e86c50bbe4c240c1945b1cd2510491185ff224e44e20c1cf23182203344858ff91f82177c98480930d023d6431f86531fe254343718fed1ffa172c252951511b223946d883fa82ab1b74016839305e6253409187a111fa24bc104815511b206e440c818511520724729416b9716005c4f14139a3a653d43cc40f19a5a475206cc9c700ea282a055c5d50011010602c81e4805703c430b8ff31ec600ac07880d905222c1c81990370272405425280aa805701040b58f63005640dc09c937282d703c45838ff282bf5104baa40418c2e03c2015c02b1ec6057c0c18041262203c20afc02b240a3d8a015c0f11fe6057c3bd802b0bee136c1e884fd0c76041c6a8402b81b23b647f9815f028203c4787802b0bb2466c80884a9022a2c8a0afc0d920663c3c055402ba33a00aa09cd4c301e303c424880d9288202ac0af9032805740c47b181db005503c6078903702723d8c06c816b205e405424c80ab206651847f9416b8272444c7b1413982be03c481b902f093a04e2078cff301e240bc1a18f63093640542f083b702d503c6078827b1fe6) (q (ReplayFast.packedGroup 6 0x5b62094c6770cea0642075cc3702f231f40758a0f089220a40778071025200f49498bed040e2fc2094c129006e32040758a0f02f207f463e40eb825203ac0bc8c7d087631a40d0c07f1eed03ae075812900561164634826101ba0682130cf15025200dc75e41a1825200ac22c8c6901de08d4075817918fa4a5484588d30c2a240463f9281058905e600b8a0f03ba24d40bc81a1087a5fac6344179802e283c077914918fe077449a81292fd605e211dc619313104a663d97a7018204a20eecb29186e077403a80ee83bb2ca40ee823b06065e9c63d423b98f630dc63e8445005611a4075882701dd077661b81dd165245ac077823b141e005c7bb80eb18fa31a43468619087661da11dcecf047631f4130817998d205e4162c4f118ed098622b985e847749b43788e63176e095c9b38c6883bb2ca463f8261002e283c0ee802b186e01cc11d8c7b08ae61d4634423b802e283c411823b1e9507761308017141e077417f8261086e1a64a20916b058a30da181c01703410bfe17f8261af2a2ca40778261186d0bfe63f8017106e283c63d9871186d0bb659182ed00ea01cc4e042ed93b201c4522426d8b7a0a8a0c5c83704d905860c58e0302c10b9e617835305b751042de42cb9b9e0e0203dc3eb00f509f62f1919a80f709f403d42b9926a02b215bc7d70d02193c3eb8ea329c1082e2e9967504150abe7588ecd05e62282152c235215e34aa14dc5b30b7e194c21640b9a74602e2020d8912d860102145c1f50519042e3e2810b105a1f142fd90db07ae004499a410b821622da142c33d007909ce346976284c711bc066831684b3202c00893ce847b0034bd341ef84c600f20e2c707188106a636487910f461a5c8a7419f8ede02a471485f50be6045a0bfcf171e6e1294793417ba0920a2c7b440c9836e00aa063c29b057d031617a8f5681672414713409fa1c600aa028c017019600ec00b80c5016629040e6801f04aa53d412694090b6a5ebc74a956b01924b4c04f817b03d6077ca738d73018e01420bdd55f185e0bac7e18e27047903165208e4681675104a7a880701661a6caf390ab2716007c520803b002e0734354824d185e09ec8058fff16c63facaeb95ad0b7a38d2059d4090076005c0628699148202cc0ec86cd086e05ec165405180a2558498f8309052d05ee00b8e430d9a1ffc89e88eb0455059e1b18361157505762ec98050549056e13e838282b300a474f4057805a015a01cc211007104de38e831e817b0abc05e40bf901a37a202bc2b110b500e6110817e806719546124031abae45acae8801f126e015c55c89350ee900869098b20801b00c4295819f018204dc010800d15c229c43c7857f086e005c61f898d11a62204467887517b649e46b781490a0607140338c39016611ec1734021a11a00c400b84450a56067c0608137001a00f40108c19151615fc43a891912f2281400b83ed07c602fc9648c9b09de321a010c4450f1e005c2be889f01ca10dc0ac8c8708f61d2430981810a4a52c427592392882083c20083cd004244142658033007246a20acc017088a2a2c2be870b181904de0068031002e04dc22296da826f059c006c031018215f444f80e5033e14ac21b81a7047e04dc201800d1e1a201c32c8159219a0462006c57d113e10dc295819f0062039409b80c1047e069c006840328fe056c0ac8e1d2206301424094f5099504de4498807254d0306018819f0afa227c21b80c1034e04dc7869885080608fc006852b02b613da0acc34502b1056e75380e502f633740ac41378afa14ac0cf80310182069c403928d088204da0acc23f17ba328a09bc23f113e039428e8ea6818300c400b803d2e6214ec6aa4031833e15f444f852b086e438c01880c1034214ec0d540c18f1e1a649af80c108021c648828b1f0d11030641787dd03521f82018c57d113e438c0cf857f0b0214ac21b80c1088e310c29e8539007a30dc0ac82db006204dc1dc8391119e21d448c92c9181603bc4e192ad18820c840434137886e227c871815905b6069c34c8433033a346c10980ed28fe07bca04840108fe1b34303970d18821cc44ab4031886e227c8718159034e1a64a20815b006209642198213026e07bc01d9398806310dc44f90e302b251040ad81a70d3200c4219819d042603b40f78137084a17fca2d85f9309a13f2018c5b102b251040ad92a1079e17fc9d18067034e11fc0ae8031249207d4a35835101de6284605415da38650520adc69902b605749599399123a09641e7840328fd04de109813684b3508495085fe82b3069c34c90fd08f64b1c29188050ff6100c1ce947f07961e4c2139441289103062c0857f0afa10dc295889f21c603040cf81a7143614e45078391119e21d423f8a010d3209cc16d825913ae056450c82b913e109ce34c847b258e20143fd95032f4a19441ce970d19b509667578202833f15f41428273033e005c12c428585da005c15b8445050a323a176c2b7088e0a1450942b798760a1629881aa84e715f4297844523bd098ea2c89f0847b2ea45e98b46845f11f45c6422382e2138a104c82b219224f446a857d07e907f622480712ece07ee103833283f32a9c38941e58616608c58a40ef81de000454481fb2b2503be0008a89040609cc54540af83ca00f2000ca71015e2a3c1018a8b149e19a40008a831036) (ReplayFast.packedGroup 6 0x321c0b09191119634ac2788c9a82c30b0c9f782572be630620aec235212e234c468890112ce05745938b112ea24f1459584f116a5057611d8a3f176904ce21b81050202056c5d58459186a1a440998017187e2dbc6848037007a522c465919126160a640c14133802e30fc07782350d6d04060ad845900fe10dc08080450df21dcc0ae827b002e03bc5d58c35187e04cc6208235212e133469788d311961ccc4809191259e1894161415d80fe0404022859302b6116400b815d09da387a0aec15b08b201fc0808045002e164c69683432a861dcc2c58039020a47540c993ab17ae0af2099c27b002e03bc61c89a713522eac61a8c3f046a425c8ac868d01ba1adc46788d3188242242e388b912020c8420b92cf18162f6c32285ed26360b64a1f4101865a20d40ad8459002e162c27884f30ee6040488983b1002a2c5c087ca6301d50406196877309e6162c0ad845900fe0404087877b0ee613cc27888350486005c0a0808b039e0ffc735813301de2e240758bc302c10406196877309e613c42c588350036056c082824308b201fc00b87e501de2e240ae814102c20404099c133162d040627980eb00361dcc3f2877b09e220d4af28101178505861118c3882bb041415e415b820a090c03f9768820b04e40b0810505ca1d3422c807f01e63b3c7f6815d02b660847d0415d80fe05740b081050c0e3fb41d080170b1613cc7fb83c701de30fc0ee81711052128427141059ff205840ae81050486005c26394410b1613c401c84f31af6143c0ee4161802e057431d8e1082bb04e403f96a915b6116409c807f052e6084a20827b01e64eac8e885c51d9e56347f6414b99aa1df209ac01f011504461c588cf12f22af2086c01b1571042617981d2820f342430a822e815b00fc9f340a9829a0aa2030c3411eb100e6c02819f020e005c056876f015217cc2ea8335234e0ce42dd82d30bf217d408695951c5242fc08484370072116401b931309da347c18c803d00c203bc55b85a080731dbc08680a90be60ce42dd82d3020e469c00b819f2b2a38a408484ad217e1754bed84fd29fe086401c816923060a32084c0172a86432c16884fd1d020eba083c19f015216ec85f8107015217cc3b783390b760b4c06582bc820f02a43b7801f1c5103a68a39250815717e42ff4009801217e408380e9022202ac34a8128820f042408340e9926a0024074882f0296489c2eb81350d9d052e49a80090bf203a400b862d2f46380445b869b2eb604d40158011221a1a640f14135926a47cc2fe901082535e8c2d3400982521dec14a80e9003620bc36786970012175c34a811104ea3694af880e9105e1b3c00b86950d2e04446d29133005640440f1821522be03aa094c935025204248b5815c825303a441786cf0d2a1a5c0888da5234e45c42ff4111a75a02aa074c0e9288224d48b583150bfd03a6074893508b503a635f82708193602c08b404d854a4ab4026881f2cc24ef48ac87310b9225642f686fb1296210441e893f0f0224ec3478096814f03b449880e928fd006e053801f25ca029c00f8e6928b6006c2ef94c500a2095448f94d3002a044436280c90aca07d44ad81d68193006c08886c50bbe095400a9441014e007c734945b0192534c48f94c525520a3c639895b00361b14053801f03664aa449a81d71b0a0b9a088c01b00a2029c00f8e690bbe534c95481110316120a088c5df298a006c34c985d255224d4bf580a7003e1a04329891d194224c41a8852b2f224aa400d834f09fd043e0e580ea8203476415040c9a6f61db46fe40a78036029c954801901d6006c05386770cea4aa400c92af105e040435e80c9011624d40e581291d1d04060458017019624d424186991b7247a461b814b1e2d029ea20801b0b060e049548935014e5faca2d8fff201609b415183dd2aa64002053c01b002e029c2c18381086e4aa449a821b02c1029e954801b126a005c354827b0cc6510405381110702160c09a832100563ffc8058f25005a0f9c08792b9020104d609a8833064d04d649a86a904f6120c0d886991b723ffc8058f25005a397c95c85ed1f4650c48004111a156006a053c01b2552029ca2089352fd636e41b58381054504067d1828920dd03260fb8110817f4a749538376813f0fa4122401b803602fc04f80bf003611a205fc1010bb6032400d845f01ca38946498d212cea02fc21a40c9827201fc08a40338bde0e1a00dc5df006604d433f88310faa0d0caa180c9000a0ed4b3a81e125520ae433e865308620834587891f0aca00dc55b8e21064e13b4188830f003601fc7798284826b00cc080c799255100ce33e867f006e20c406480cb026a00cc33d8ab71e4a3f748f481ef020253140594101a552040410dc28f05b504d6064867f006e032c09a87d506860af209ac67d0ca619fc48480c9006e2c3c48f9675255244ec957802b036e09dcc02828f2eaa24ca064c67f0cfa59d441887db0ca604d486585990426224c0644135856e4aa43cc82b70cfe19f432987db006e55242318377253a086c957813501d5086e33e86530cfe1f6c15b803706ee4a74a5588312a0a5524279837716c2194c19394230e926194ae3848f04360c4ca2e8e5a83c3324c63c40218042005c6b341298d8a117ca0085630cee19d4094869f09e906463c6878b195207820bcc82d0a3e)))) (q (q (ReplayFast.packedGroup 6 0x20600c93be80c700646c38baa809b30fc49a8019002e0134419913d009a13cc61b836917b60c942788c38809b018c13d82352c9a233c4bc891910ea23541b489a713523104605804d0e6630e4b398c3709da02fcbc14063846a30fc031964d119646441b4879f126a00640408837059e21ec61a972b1755018e61f8235018224d41b4879f0032005c4d389a91402308462081b3034a30e40c08bdb010220dc167824109da21ec1138c370e4e5b1403180a8810330f40408160818330fc49a964d119a25c4465919111a6219400c80171b0e0c8439f804106ba550c2ff825704d6031c7fd86f9187e20cc1b4881f0032005c5008bab1842480406a82c3057e15e43f88c35056217943db82cf01824bfa063d64d119646445008bab01aa031a0e7cc5f047a435a0e3d0e3046106ce11a8d2b119e25e448c887511aa4ab4037804c833b0694c334139801e032a095cfb11f661eb47d640a5a08e41243d6904081474eac0959754803b003c065800f29ea0734a2091d10b6a077c0f597710272007405180a5117a03ac26584df17ce123c3cd82cc82733e64007c00500fe02bc0ce800f0f3e045409c81572882474c13d81759fda41cc7fc8ffb02ea3b3a0d8c0af01e6213a007c07f000a04540ce800f00fe0014b438d60833b00147564143872603cc04989150286313a0c6c0170e8e177c8ff8a4a83171b7c370805a83074cf41318da082d701fc002811880eb01fc03a4167800a005c14f867e82af00142ec91d12d69054e00c984282674d9c140404180a2005c04489352ad200d40998b3b274643d404280ab0d52019c1408041030605aa099c13302a6005c04489352ad20ecc2c58457106e006459d85e3277e1b2c0ab8a770dea5b343748de31fea3fdcbcd95131fe1054e00c8837002e022443d89350766115c21b80671676055ca85979b18822804412986930f203545d6413b8076211a099c01703fe02aa076c28304b1036e00c867e8183030461e40ab80321b32053c0191115018e93889a28033006ca2080a7106e00642e989350d760cc48b580ab123d0066a208019086e018c94b80a7106e005c07680cb23d204cc368801723d2032c00c843700c61a6479480db16ee0744a5b909282670064031813329823ca406dc0db1e5504ce00c843700c61a644a996a081db029c00c8437006e39a441b85df073d029e0538e69002e0064031819d28b6113c21b889f05364a8c34c843301da254c9b294410036059c13c81e72c85029e00c843700c6227c34c8017033a254c14d8677105e1e3c1554019826600ac05386c3003604ec22b84ff003245ac0a99782814f04cc01584570d8a1a64031801b11321f9c21a80ed2882516c053880502ce09e44098f4882cf005c73985fe814f018c09988990d3210d4110802b28b6502400d84570d860dec27f95df1f02029c29b4161987a5f14ac94133a66e04cc0a9d44102a504ce01580510bbe006c22f8b6f026652b40c14133802e006c0998f2282a7018cc20802a825f035406b8bac80c7005c00d80633042510434385fe80c7018c59d806322d624d400b805900362e1a031c01b255224d414b85df2612177c95084e100c6054c362812e82a75104954801b02c2014495089350d32018c00b815302ce451cb64818b20e65f120c5d74720de511c4f741678d32177c031892082c3014495489352fd6177c95084e10d32018c00d94410d0224843298b610d8a0b2c48e893120e614ac7be4063803619dca2081610d32059c2ff80631d3a1d020b3c1610d3219dc00d805922d624d400c874102763a7469184fa82c351044178017003660842ff80592ba624dc6778cbf0f860a2a0aec36b12de2b5a0adc01b052d04ce01b91e88237227c05740e99d263d6a05fc081187902be002802a810300349104075822a001603a807f086e005c0408005031a02bc4c789411a52234c440964717e60d8405f811b0a562fcc077803d05be05240e38553191902fe03a80af2c8e325c5f98017031a34a44678875086e25040c5800500fe263c07780810fca046c01e81492b423d6464285c1030653bc07440af800a02040c58437105a02bc05f8e02815f02044168005031602bc05fc52b026502be040801f01de005c03a8c9517e620a4b49803c800b02040ad801f007a1c740758075086e0b7c88e80050ec22fcc0ae8415015e32343e087d906ee045c05f95850f3505760b38ace82b701d421b80172f4e05840778c3d07de325a099c01f22e9046e00f808081c71c740754081836201d421b808106c23362040c0e302ba0202071c1b302b60de40d2813900ea063403f8437002e5644a968ea701c6046c21b95928237325408d813282b7062c0ad900c836703bc0d8944100fe03cc1c0803d015e05242488f5b300a449473d41b180ea10dc6da419f85de1ea20c5c577003601fc0c5829728124cd4008801b0e8e060c03f85df00ea10dc00b867f25ce2c3c377918f04f24e944a041939f724eaa0c5c07f003652fca2080751a6505a69d980ee82c35e9c64a415d803e0ab47fd815b80ea10dc00b93b8826709cc4f59762820b03bc0a4803c820314542464075820a01fcab3824308b201d4132944102660404b9f407588b201fc03a810102660a5ca209821275501d6099810102b6116421b801701de08d40ae8b31177631c403a80dd10e2) (q (ReplayFast.packedGroup 6 0x68a0fcc01b05ad07de00c86ca83eb006443d40cd803603320f9c0192f5d07c600c954883df006417041738ba205ca0f6c3a30b4507ae2e38eb480f300a403c41098b9a04220edc49103b507a601282e2827b14ac09e41e7803207b20e0c1c1118507962e78de483c70064a7c41e1803a402a0efc0e108922fd20ebc1d7003206520b4c89b089205a20eeceb104023d7206fc63301bd016602c815c83af00ac00c8074816b00f45c680b501e5074e00c8b0e83a3006410541cf803200120e6c1cd1ed103a607580e91f0e3ae456b83eb07da2e820e6ceab0055071e00f80ca81474d640514005800a071a0e4c005140506ee00281e4836f001452440b9800a02e2018c005006106ce002820881b3001406c41b1800a07ca0d4c00503dd04f6002813c813b001404e41a7800a27ca0d0c00505d906660028e7c832f00143fe4195800a06da0c6c0052a55060e00281cc8303001418d4177800a112a0bac00520cd021e002808682d70014aec4169800a26e20b3c0051e1105760028936819700140654157800a27da0a1c00513ad046e00289ec823300144e34115800a2802089c0051445040e0028a0c8203001450a40f3800a2862078c00513e903960028a1081c300144f840af800a276a050c00513f502260028a3080ff00145174075800a118a035c00513c501160028a28802f001450d400f800a284a006c237000b055c006807f000a057a006c017187e01ac00b800f1a120032007c06b18850036006807f1eee003403a8089188203bc11a800f00fe005c61a868b24fe2dbc1b48b53008a1be482a87ef239502260778005106a13cc9c680eb0a7e00f203ac82900d60034121800500ea310c04480ef187630d411a90970f0a1a2c46588cd24fe016c4b88b6f06d2096cc36852b0e9e4794620408980d6005c684407583420032035c00d00fe3ddc002800d0c96299c057801710ee2b12007d44100d6003c04480af00fe001400b9349055a3fac0c6810280d701ac03a82871fda01ac13d807f1f423fec0d88ece80eb003c03a8017171601ac057827b00fe00140ba83691fd501d677780ae80d701d48ce806b01120084057406b811201ac072811a80d701ac11f816a80d701ac03f8005087101ae03580af00fe0014050800f1e1e060c82c907306d5028600b807f000a3c3c8398c3e80d7038403f8089015e001400b800f1e1e028493397730e8e5354089802309fe3d640c684910206005c04481cf00fe3ce4768900b1fa64144c45861103f223640358142814303840578ffb172a0282070c07f015e5104776400d815e30f40068f7c8113510403f8005022a02bc03f80891dda005c61f803b001e090c057807f000a5a1c08c91ad1ff23fac45e80e10d623fec5de82ad02b9022612180af00fe0014079919d15b6059c7bb8ac31fda3b3c7fd827b24b502160b480ea80cb12444dd8ccf0e1e040202ac83314ed014e00c82dc806b01fc0448293006a42a47fc403580fe42a401a808500b23fbc02983dd00fe42a41d98fec80a701fc8548041038e05dc03f90a9006a55a459d80f103920214029805509e206042798241281a39443698777034e01944918b5c830301fc854818101e105de03f90a901e2007c0bb818189e6037a0bbc07f215201040e340f180fe42a402081c700fe022407f8181006a021402c829304f642a49d18b3b1ff23e847f783b31fda172c2ca86d3032a03c400f8d3f1cfa037c7ac849109da4c1c71988290722236417e88d3107a22340bb9533286652ca078c07f215206041d9858b1fee3fb40788491093e1c9c7fe40f180fe42a41d981810b263fb401a808500b23fbc59d8fa101120a4c7fc804104f6546446c883d111a54cca59840f0576065c0788ffc832f01fc04480ff18ba42a41d98fed167601fc8548035010a016404482931ff23edc7f78fa1030210dc13d80672a3247c446c883d2a6661e44f787051415060603f8089052600d4042805907664a5c07f802b21523fe435893351ff505865af841e82a300bc0a8876911be20744ba9046825f0014a2140ff809a30fa060c39324561a9a05fd5d72882178ca2e822a8153006413a406f803247da02fd33d2095013ebd38c3d009a00ac22b80a9017e02a40158457015e01bc73e804d009e1cfc060838911a62194043805e818300641a881a915ad013e026832d009d01be02697a701822c940578a0714f201bc5f2801f18c65d9c1b280c7840e5df2060c04d0056115c01b80a9017f02bc0438c351606310a054c0af1401017e8b98c34809f02bc5008041009a080c9258b20809b013c02f804d0d52005c0cb8c43188226a44d38a010366207cbce8c39119e5f145ed84ed116a570461b404f80be20dc00c8935009e29dc16e958f003e02aca2095ab0b1644d437480c3186d013e00f89350156017c00c93bf2f5e2a8c21b85e3009e039a02fc935015610dcbc1404f86a2013400c801707020ddc8f4882f01522f2c0278e030a5607c402f81bb1f4d02a600b91e9009a24d400c82cf0152280411c812f060a03fc412886315ce2344b9140a993c22df409781e8809b24d400c8017106644f400c8833126a0134112804d126a018e00c9658809b006449a82cf00c61aa400b8a0118862dbc1018c3501aa46ec1b4804d0d22232c8f4803d232223040cc8d390582308461d83810cd9) (ReplayFast.packedGroup 6 0x191ca20901f00da41242e5802f003a3cdc91880810126265c197837d09a5020680f802f1e6e225c0a786a280f73db40798fe902463ff414c806f2882407c03690490b963db401783930036575c0138ee300f63ecc123804b260e4ae401995cd0f06236435586af04660534446883b035a0efc06995c511460b0203dc0010036009c1a8806f00da412414191290c9a2cc4126824f061e0b1c35880130b6600acc0d959f0aca085c2cb93fc80df510480f806d2092172c7b6802f04f6000c037805f1fd2474c95481231ffa575c771807b2676093489482c700260c3cc0d85650ef20cb203dc0271e6e1a9c46c839324623f4416489ac80df01b400180ed1ff901b60b182911ff901a601a8eb080c7173c8a5897480bf389c05980c51fd1015e000800480a7099c2e1405185663aa2027c001025d0136097802a804f009c01a8ee0804f014c3a680271ff6444c9a0804f00063ec401381831e6a411c028901d1be20134ae640539ff6014c80e802703063cd4012803f009e411c0288057209649944a1827b00663ec202bc053009e411c80e83fd11b6210401380510b5a44947d8405180a24074029d113004d01461f59047009f60147fd40279ff6009cc029046804f014ca208df1006a2024303901d07263fec7b58ee1004e4c1c46c888d009e273c02b8fe701da3ec40018247009600cc9f683bf009a4eec17e82bb01aa3cd40c38051060204c441d80991f9d015ea208035101240747b58ee1009e412c02b819f1e6a0074806404fa88237c401a8809203a3dac98388d9107a014c1c98ffb1dc2009c02f827b023a01a413e80ed1e6a26147f3824b024620ec48a80951f9e40aca13804e80bf1be4a208df1006a202480e8f6b260e238c42a88d9111a014c1c98ee1004e017c7d88247009600cc0ac93ed077e013403d882105fa1ccc15d80d51e6a06140c380510eaa0c0441d897d1f9e0264068405f9ff61be4141805e80a73fec029828300c6474c79a40639ff600d4770944100a603b47f38283101240747b5805f00af067c0aa4053a88237c401a88090c0e40747708fb100065732028c12502463f9c8b6903c809f02548158f85204901362f780f501f203ec012804b048e019c6f8901d10120e4c1c3896925721e0c41088d9111a4fb412e816f27aa25944b588b901a22144093809080330d440308582800300640268001065a0c8c02881ef106601343bd81e703ee1a640558437009e0f449d5405180023c3a026c0010032021c7674019a2d6000602880192882000449a8063009a0a049b382832ec1010680983eb1dad0066000806300820a2409940018002029c21b8935009a01bc41997a70202325c8a480ee800324d40268053014e5fac21b801901ae510467c8cf50002040c03580dd056202041dc80352755000605389352fd6014c0268ecb003233e4342843701aa02d402b82b105822294036800080af015c06a80a7086e5d9a05ac0c90099015e49a97eb014e2e0402680530d0a10dc02b827b00321aa45c7859d003e00246d2908312a202d437c8351111a209430681111e024de4c3c40d781ce24d402680a72fd610dc5da811b01ae0004038976681cf24d402680532fd6510467a8b3d177e046c00f963281031a4496797a1058101b64328a5680af510449a813502521aa407f811f01de3b7c9d5901b00e201b409b93510102015c90e408183b20074073801680af173c04081f301561aa402b8fcd284e40a4322838d0566402c3149049160e02fc08b8053027904de055852b0b16063209ac28f023d04a649a8019208d047e020804d288224d4bb040f3866e0b32074c381033a0de2073c7b32015038e01e8c3f022a49e4414822c81bf446c5fb40cf819e077c38382f901e5033e0e28bda818f143c075409d89e603aa031c83703e90026077823500c6002421b807100c20d441c488d310ca031c52b406380e208d4030835103560274bbd818e801313c4279806100120d44015844901d6321c1928bf48013002406781aa8013002402180630139033e00481530032033c02180ab0362018c21b96812639033e22396f100c1032603880ee815304dc075409d905a0324054843702ee0274004916e8193007c0e7806106a2010c4168c2315922f9429585310fba1e3c5f140a980c20d442674083a5ee3dcc252923080c3010c03080e701060184147800500c2020c021801b0fca147c00f924521221e4451284f1281a4374074408380c2010c4168179032203343f0406180c213cca06806109e6010c064858b0152020a064d16b003e1f94747801b03423b3a041c06122d6007c279808b09e2010c2c5802b0106511c00d877b21225d540ed8c36810745ac0458bdb037603ac0b48eb080c3010c0e790910346001202acee305ea3ac2021c0390e3a503402a871b0086094c01a81290e2a20b43af811f00c21f8c335815a80c320b43b980350e3a007c403878f00c2371c06f40618ee604a407180610e3a04d202ac71d003e022c38d80430f82094c02a80350252038c38a871d0ebe045c06496310ee65af4067800d018613c4a5a40438ee6010c00a80350e3a007c0ca808301bd06560948043007e030c07141298e2a1c6c09494d31c7a01d40ca802a82531efc5d340558e2a1c6ca69812900320152073c01901cd067e017819e83ff006467441a38032))) (q (ReplayFast.packedGroup 6 0x6014a2080f31d62374c7ae800d1eae0ff412586dd11be236c46e895f1082255403280eb0c7a1c1c2f440659eba009c2e68667039a03042f686090c163d7c14e899480bf006c01380470f3e1be401c805f1ed2071c78b82b12bae510499e82fb1d62303c7ae8ab304f60a0c4588d3b1e9a46440f291bf1121017e01382b329ea3c5a023c01f0686011a026c01f226a011e002808a808b015c00bc01f008a011c00b808900be319c4148071089208d41c888cf10ea09ba00bc01f002e007c026804724ee310a026c01f00c9011e00f806b14fe046402282f11555011600f804514fe13cc62880b317d2011c2788c58808f05340df404589e6007c0268045153601c40894045809a011c00f8045064203bc038807300f202840a6922e808b0134033807f008e007c03b807100f208d484b84f10b16233c0228ff710ea2b748f783b909460f9401c8ffc80ef01ac08c98871cc6233c13f8a93117229749b3951d04ae13c453693b1153d013601a8ecf006a01fc02384f3003e0c84a06804d068603ac7718ed3093e4c9a039c15700ee613c5e7404d80fe013401c800d0396300a026c07f27561dcc14e800d0135011e00f916b009a01cc03e80471d9d01f600f8b3480e745ac026807f086e007c03980a7148e02bc414807103f64a4a039c01f009a011c10f82050c320192026c01f1885011e03980d8805b2d447d94007a55201fc015801b009a478c13d80b32882006c7678ff91fda3c8c1fe85cb005a01f4abd88e3046a425c003816d008e217446980b7036a614a011c00300450136a04802980fe02cc00e8eef0055008e00e829700fe2c8200ec07f0036009c015809d003a510480d401d8036009c03f802b0b9e008c0628edf1bf62364454801d013e0a0c05e80a6803b00ac00d80270b9e37ec46f895f11c621bc01483a329ea060cad6904902f63da47d795cd277603f407b8185003a1ab435981e105ea04843d7884501621b6436b8096803b060c7b483a302f6412400d8027003a402c02682f502e50316015801b004e01fc35880a705060314a7a818301923b0c7cb8eb0819300a40ac8d3b1f6600743d78fa2818b00ac35885cf00fe03141fe802902b2238c46d8d3b1e3a217442080fb0c4655ec22a807b000e16140f440c59d864b34754409f9dbe3ccc04f8fae8047006c013807f04f6000c01191b711b222a405d80bd81da006c01590e5004e1ac48929129267a073417e8d272091008e011824c817701fc059409d8d6202ca03fc15f300a00ac03f9441017501fe01c8d631dc63ac405e94411da6129403f809d027d01fe03f802a817b510480840bb87d23fb205cd4a502f9000600080e2816b000406740b3800230fa055c001020d029e0008b30814700045c5409b8002069a04cc001078902560008b32812700040cb409180023332047c001107102360008d0081030004532407f8002059a03dc00101e101e6000807e80ef000460440758002326a037c00117e901b60008c8680d7000455440658002327202fc001199501560008c8e809b41243d7900a80971ac401340499dc61eb476e4041a88200bc17a8351288e60147b4805f01da3d342f78247004e3c5c15980030f5e17340068b551eba01241c983a9132e4ae437e87510e9e07ac90688d911c6190c04b95d7111a2174453805500820efc8df80ba8083009c017805f1356015417a80ed1e2e3d34c028040809300341c38f5c80833da4000834900990046000800501b6015c01380410002004400280db004e342402587051ffa01241b7404b8002001406d80271a123274178801680931c1401780b92882601402e40118002001406d802700ae0044020c4f3045d00460008005171e1c140178b8b00d6621c46788b506ca050417d40058002001400f88310ab245d4a2094c5002a006c0e785df03ae511c6d980f3266a004495440158c0e469c0259805288e00740798015050e01240208027039e03ac27981fe808300343318c1100810126248821d22bd0056000804b300a511c079801d0bb24684954801511de131c17482eb08ee0cbc108822100ca479a020cecf1eb23fb47918fc100920582006c00d0082012ec028db2808300348d39805288e5cfc00088ef0bb204fc4b08477065645b445b915f008200ac000809d02cd0106000842100e90036000802f006a2accbaa93ab05ea5d842de801b004e42ec0198b55243a01b407980ed00de3b4c7e2901b1f4a4bdc025824900ee215c4a8898726a2162c006840f170a009c57c8041028e0e1203bc5ef111a0e649f68077202d01be90e976100360e4c89f88d911c621740378edf222a3ebc7e6804b2806051c48a406fa27e23641c9802707d65254761914d049219c432385ef0dfd01b60178ab305e6374c4ce83eb1d9900eeae4800100ea108c1138595000900ce01a80a3027100bea20806d005e00d402e402fa882407c03690490b963db4017839300de01eca23805f201e006c07682d5004e3ecc12380330076575c0b58ee3205a012cb7e81ed0f0623641198145029a20ec04d80788067009c8248f6d203e00bc2f785cb1e6e1a9c15981bd1c7200cc46c88dd09a61aac44680bd000e002c0468095011e42847e8825f205a0b0432f8e07114650dc0a84011a66e004400a810d24e60b346788c1521c22d8203dc07b1fa23db47fe801b004e) (q (ReplayFast.packedGroup 6 0xd4a988323000a000c1574005810e00060089805001200440028007006a0a0ca208023086e003c00580010b1600346a494f501d20af2006c005005e00343a5400f80120044002800706421dcc006800f003213cc3f44011800e00440048012802300140518011004e0054005800101563fe200ac005000e00d4a208015002e5d842798019949a05345b9401783923b3c0ba8beb0fd1004e01c8012801f2d5c007816f1499000e183800301de050c00b80a703fa2c8200bc01d002e029c0a1801908922c8200cc03d0286006c05380ef046a4a544698865119e21d45908019000d006e00d8370803b029c0a18589165d006e00081cf0042007c01e8d77165e43fc0d980a8803301c452b8207031100560048f588027510400a400f8146614c526400b83922502004c0570012185c1a191130306002c00981410032003c00d80270002310c05986650d56001c62e801d1956411200ec01b04a20d4401a80270092001c6f887ad0f4a407c79b903f05f62d44458812b00b6062c07685eb0182092c7f44019806a358c004801d0b2a006c0138343222600fc00993ab26a201743d680170116377c2ba84ed08460f4a004d113006a358cbb080570002310c00492530026036cbe9400980ae444c01f80351ac6050400484f109e64eac0b292df025a2a8404a400989e20022005c035003210dc6b18edf0026410400281410306444c799901b004a00a400d83430c2e009c85d80a52092001c81d850f12ea018c77386db11b2237c3218641121a257c6af882103aa1ae4398896527d211d445a800b03860bda014cd631ff100666b181831e662fbc03f81148027358c02b858b036e00747fc80570b1600ac018804b017500460e7800101b5003e3bd834309e639440ae801d0b16444c05680c6801313cc02c800900361dec0458e51048222fc01f89a5084600a2004c4f3106a000472893eb07ae1cec0a54007800e015c0008bf8800f2f6c070806f03fa03ba000c0010b16003c0308007106200240e981e30bbe498a007c009000e4abc3eb80371d1e03aa004d441000e002401b808b002200dc003808b001e03aa008c0eb0bc60142007c0012882072a004c00707fe13c402197e521ba043a003c0070086000421b8037000a066400780a316de4dfc5c64007800a00445a34001800200dc0654001806e00f4000822901de001c27984ed001e233c0048c8900da30e493b80e4801f34acb948074801305c443a89792282052403780df17b5001e000858f045200dc01e800701d6003c02184f12fca006466281810f22002461081b917b5003e0008037011600f413480eb0b1e083c01a80071eb2004c00781af160e3312007c0ef001e015464892771875004e20a853501c23c6c75d80fb1f190006ba68037011620c42cc80470002004c27d877b05bd004e01c8f6d01d613c405a802a80035d3401b808b10621664023854f0a5600d4000944117b1000601e8c3b03360002003c0351062006c06685990426075c003804300c2042c21981f103f1001e41880cd0b32084c0eb80070ba60242002c013030650140198041004e5104016800501d6004404c40339ac6004e00280db006a004c0028027011a00ec746800d006604ecb9f8b5f027e1d347f68ffd00fe009c2e78a7d075a237c027895f2fa6167a019c005004e0234009803500fe00ec7468ab300ba013c01993510b7a094402281c080770014013808d006a004c01d805f07460134032921d00ba0acc15885bd00a60faca4a80f302123b32029c02705624454084805280cb00d4c02813f2e7d017e01d802700be6014a208fec80bf001404680350026510480d800d1da602045fb80710c2a01ea009c00501b653d401c85e304aa004ca20800500761c944c991c927c61b5402f8f591fda30447fc8ff51fee0ad429082a701723fc202fc5e3000a53d401d87250dca1b9c01380392a7a007404680bf011e1592029c0f31fc90146248875b018501360468ab3027e077201dc03b004e013430f85e30ed600e43b9953d267a095414b80132e8a2e9c442865d00a62c12026c76b008600e43b9953d23ea0de4a208013267a0e040d28297009a064c046404d8bc62cdc66a97fd0f2a5d14442403b800a00d40139441011a01fc028804d27560ac415985bd059a0e040d2803b0b6216e4301809316f60a9ca4a911480a351046b180150131013601a921c805b00b402f804d00d2129401a8ed2809b017c026803500a23b4202fc66300be01940268eb280cb00b424f849900be124403392df007e29d402680651e6212cc79740658cc6187c3888393056616f48018fdd20161a9c322824b0dba2364470888911ca17bc2f6948f1f460194800404d807e013202fc02d14ea198c002817b2ee2457c041817f102a0acc5b180ef00ce354c02f8f5d15663d847ab839312d2191412586dd11b2238444488e50bde17b4a478f4d1ebe0196207982080bf053404c402d800a00b401f802f0131013624895f115b100b6824901f000a03bc7fe95d701320934771814d050600b2020c0db000b00145308041000a007c06580e117b601c401a8ea88083001402040478ab20212020c01f035100c601881d1000d0016002801f020900160268f59003e1e7c00d8047004e017c0028041027218746fb40418036009c01785cd00823c5c7b98f5b2bae) (ReplayFast.packedGroup 0 0x44000800702c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37981 : (runProg 6 (evenMask 217) (s37981,get4 s37981 0) p37981).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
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
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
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
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h28 h32 h38 h76 h82 h86 h88 h90 h96 h100 h102 h108
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s37981 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3251 127),(R (R Z7513 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u15 Z731 15),(R (R (R Z4859 u38 38) u100 100) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1911,(R Z5569 u90 90),Z1911,Z1911⟩,⟨(R u113 Z2635 113),Z6412,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z179,Z3456,(R Z7687 u28 28),Z179⟩,⟨(R (R (R Z996 u18 18) u24 24) u28 28),(R (R (R Z5021 u38 38) u76 76) u102 102),(R (R (R Z996 u18 18) u24 24) u28 28),(R (R (R Z996 u18 18) u24 24) u28 28)⟩,⟨Z2116,(R (R Z5801 u38 38) u102 102),Z2116,Z2116⟩,⟨(R (R Z2804 u86 86) u102 102),Z6632,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R Z378 u24 24),Z3686,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5194 u86 86) u90 90),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2295,Z6000,Z2295,Z2295⟩,⟨Z2976,Z6845,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z557 79),Z3866,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z5382 u38 38) u86 86) u102 102),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨Z2469,Z6164,Z2469,Z2469⟩,⟨(R u63 Z3125 63),Z7130,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u63 Z3269 63),(R (R Z7532 u24 24) u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z751 79),Z4885,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2009,(R (R (R Z5663 u38 38) u100 100) u102 102),Z2009,Z2009⟩,⟨Z2671,(R Z6472 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z225 65),Z3538,Z7738,(R u65 Z225 65)⟩,⟨Z1063,(R Z5047 u76 76),Z1063,Z1063⟩,⟨Z2154,Z5818,Z2154,Z2154⟩,⟨(R u127 Z2849 127),Z6703,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3739,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1429,(R (R (R Z5268 u38 38) u100 100) u102 102),Z1429,Z1429⟩,⟨Z2342,Z6042,Z2342,Z2342⟩,⟨Z3008,(R (R Z6946 u24 24) u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4381 u90 90) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5413 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2513 49),Z6280,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3182,(R (R (R Z7308 u24 24) u28 28) u88 88),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3320,(R (R Z7561 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R u79 Z788 79),(R (R Z4923 u76 76) u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2039,(R (R (R Z5759 u38 38) u100 100) u102 102),Z2039,Z2039⟩,⟨(R u49 Z2701 49),Z6547,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z275,Z3589,Z7794,Z275⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z5084 u86 86),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R u108 Z2177 108),Z5863,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2896,Z6747,Z2896,Z2896⟩⟩,⟨⟨Z459,Z3767,Z459,Z459⟩,⟨Z1490,(R Z5325 u86 86),Z1490,Z1490⟩,⟨(R Z2369 u38 38),Z6079,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3056 127),(R Z6976 u28 28),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z690,(R Z4744 u76 76),Z690,Z690⟩,⟨Z1786,Z5481,Z1786,Z1786⟩,⟨(R u113 Z2537 113),Z6346,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3210,(R (R (R Z7399 u24 24) u28 28) u88 88),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3394,(R Z7645 u28 28),(R u65 Z129 65)⟩,⟨Z943,(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),Z943,Z943⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5784 u100 100),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2750,Z6587,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z331 79),Z3639,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1274,(R (R (R Z5148 u38 38) u100 100) u102 102),Z1274,Z1274⟩,⟨(R u108 Z2223 108),Z5956,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u49 Z2929 49),(R (R Z6804 u24 24) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z507 u76 76),Z3826,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u32 Z1511 32),(R Z5351 u86 86),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2395 u102 102),(R Z6124 u28 28),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3101,(R (R Z7087 u24 24) u88 88),Z3101,Z3101⟩⟩,⟨⟨Z712,(R (R Z4789 u86 86) u100 100),Z712,Z712⟩,⟨Z1824,(R (R Z5545 u90 90) u100 100),Z1824,Z1824⟩,⟨(R u113 Z2575 113),(R (R Z6379 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3226,(R (R Z7492 u24 24) u88 88),Z3226,Z3226⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3255 127),(R (R Z7518 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z737 15),(R Z4866 u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1920 u102 102),(R Z5585 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2652,Z6439,Z2652,Z2652⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3465,Z7694,(R (R Z192 u76 76) u100 100)⟩,⟨Z1004,(R (R (R Z5025 u38 38) u76 76) u102 102),Z1004,Z1004⟩,⟨Z2131,(R (R Z5805 u38 38) u102 102),Z2131,Z2131⟩,⟨(R u63 Z2811 63),Z6648,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z390,Z3692,Z390,Z390⟩,⟨Z1370,(R Z5201 u86 86),Z1370,Z1370⟩,⟨Z2313,Z6008,Z2313,Z2313⟩,⟨Z2984,Z6853,Z2984,Z2984⟩⟩,⟨⟨(R Z586 u28 28),Z3875,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u32 (R (R (R Z1627 u24 24) u28 28) u31 31) 32),(R (R (R Z5386 u38 38) u86 86) u102 102),(R u32 (R (R (R Z1627 u24 24) u28 28) u31 31) 32),(R u32 (R (R (R Z1627 u24 24) u28 28) u31 31) 32)⟩,⟨(R Z2479 u44 44),(R (R Z6238 u24 24) u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3140 63),Z7135,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u63 (R u32 Z3273 32) 63),(R (R Z7543 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z758,Z4893,Z758,Z758⟩,⟨Z2019,(R Z5671 u100 100),Z2019,Z2019⟩,⟨Z2680,(R Z6490 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z233 65),Z3553,Z7751,(R u65 Z233 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5055 u76 76),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u108 Z2163 108),Z5833,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2859,(R (R Z6717 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z424 1),Z3746,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5278 u38 38) u102 102),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2347,Z6052,Z2347,Z2347⟩,⟨(R Z3015 u90 90),(R (R Z6950 u24 24) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4555 u38 38) u100 100) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1735 u38 38),(R (R (R Z5422 u38 38) u90 90) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2517 49),(R (R Z6294 u24 24) u88 88),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3188,(R (R Z7313 u24 24) u88 88),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3326,(R (R Z7565 u24 24) u88 88),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4938 u76 76) u86 86) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2049,(R Z5769 u100 100),Z2049,Z2049⟩,⟨(R u49 Z2712 49),Z6559,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3613,Z7839,(R (R Z296 u86 86) u102 102)⟩,⟨Z1171,(R (R Z5105 u90 90) u100 100),Z1171,Z1171⟩,⟨Z2182,Z5869,Z2182,Z2182⟩,⟨Z2906,Z6784,Z2906,Z2906⟩⟩,⟨⟨Z471,Z3774,Z471,Z471⟩,⟨Z1495,(R (R Z5333 u86 86) u90 90),Z1495,Z1495⟩,⟨(R Z2373 u38 38),Z6090,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3063 127),Z6998,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z695,(R Z4754 u90 90),Z695,Z695⟩,⟨Z1791,Z5504,Z1791,Z1791⟩,⟨(R u49 Z2543 49),(R (R (R Z6356 u24 24) u28 28) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3214,(R (R Z7404 u24 24) u88 88),Z3214,Z3214⟩⟩⟩,⟨⟨⟨Z147,Z3412,(R Z7650 u28 28),Z147⟩,⟨Z951,(R (R Z4981 u76 76) u100 100),Z951,Z951⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z5789 u38 38) u102 102),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2768,Z6596,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z341 79),Z3645,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5157 u38 38) u102 102),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2235,Z5972,Z2235,Z2235⟩,⟨(R u113 Z2946 113),(R Z6820 u28 28),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z3830,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u32 Z1515 32),(R Z5356 u86 86),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2400 u102 102),Z6135,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3108,(R (R Z7092 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨Z716,(R Z4795 u86 86),Z716,Z716⟩,⟨Z1831,(R (R Z5550 u90 90) u100 100),Z1831,Z1831⟩,⟨(R u49 Z2595 49),(R (R Z6388 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3233 63),(R (R Z7500 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3259 127),(R (R Z7522 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z743 79),(R (R Z4870 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1978,(R Z5613 u100 100),Z1978,Z1978⟩,⟨Z2660,(R Z6452 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z199 1),Z3505,Z7702,(R u1 Z199 1)⟩,⟨(R u82 Z1011 82),(R Z5029 u76 76),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2136,(R (R Z5809 u38 38) u102 102),Z2136,Z2136⟩,⟨(R u63 Z2826 63),Z6667,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z400 u88 88),Z3701,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1377,(R (R Z5213 u38 38) u102 102),Z1377,Z1377⟩,⟨Z2326,Z6024,Z2326,Z2326⟩,⟨Z2990,Z6873,Z2990,Z2990⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z3880,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u32 (R (R (R Z1631 u24 24) u28 28) u31 31) 32),(R Z5393 u86 86),(R u32 (R (R (R Z1631 u24 24) u28 28) u31 31) 32),(R u32 (R (R (R Z1631 u24 24) u28 28) u31 31) 32)⟩,⟨Z2494,Z6252,Z2494,Z2494⟩,⟨(R u127 Z3154 127),Z7159,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3293 127),(R (R Z7548 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R u15 Z762 15),Z4903,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2027,Z5685,Z2027,Z2027⟩,⟨Z2688,Z6520,Z2688,Z2688⟩⟩,⟨⟨Z244,Z3563,Z7757,Z244⟩,⟨Z1086,(R Z5073 u86 86),Z1086,Z1086⟩,⟨Z2168,Z5840,Z2168,Z2168⟩,⟨Z2871,(R (R Z6734 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z440 65),Z3758,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1452,(R (R Z5282 u38 38) u102 102),Z1452,Z1452⟩,⟨Z2352,Z6063,Z2352,Z2352⟩,⟨(R u63 Z3024 63),(R (R Z6955 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4657,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5469 u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2525 113),Z6312,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3196,(R (R Z7318 u24 24) u88 88),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3352,(R Z7633 u28 28),(R u1 Z104 1)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R Z4944 u76 76) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨(R Z2053 u38 38),(R Z5773 u100 100),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u113 Z2731 113),Z6566,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z300,Z3617,Z7851,Z300⟩,⟨(R Z1180 u88 88),(R Z5112 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2204,Z5883,Z2204,Z2204⟩,⟨(R Z2910 u88 88),(R (R Z6795 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z481,Z3810,Z481,Z481⟩,⟨Z1500,(R (R Z5337 u86 86) u90 90),Z1500,Z1500⟩,⟨Z2378,Z6096,Z2378,Z2378⟩,⟨Z3082,Z7062,Z3082,Z3082⟩⟩,⟨⟨Z704,Z4763,Z704,Z704⟩,⟨(R Z1812 u100 100),(R (R Z5522 u90 90) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2549 49),(R (R Z6363 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3218,(R (R Z7410 u24 24) u88 88),Z3218,Z3218⟩⟩⟩,⟨⟨⟨Z159,Z3432,(R Z7667 u28 28),Z159⟩,⟨(R Z964 u81 81),(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2104,(R (R Z5793 u38 38) u102 102),Z2104,Z2104⟩,⟨(R Z2778 u38 38),Z6607,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z349,Z3661,Z349,Z349⟩,⟨Z1295,(R (R Z5161 u38 38) u102 102),Z1295,Z1295⟩,⟨(R u108 Z2274 108),Z5980,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u113 Z2955 113),Z6830,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3847,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1519,(R (R Z5374 u86 86) u100 100),Z1519,Z1519⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6143,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3112,(R Z7107 u28 28),Z3112,Z3112⟩⟩,⟨⟨Z720,(R (R (R Z4817 u38 38) u90 90) u102 102),Z720,Z720⟩,⟨Z1885,(R (R (R Z5554 u38 38) u90 90) u102 102),Z1885,Z1885⟩,⟨(R u49 Z2610 49),(R (R Z6394 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3238 63),(R (R (R Z7504 u24 24) u28 28) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3265 63),(R (R Z7527 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z747 79),(R (R Z4874 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2002,(R (R Z5622 u38 38) u102 102),Z2002,Z2002⟩,⟨Z2666,(R Z6459 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z211 1),Z3521,Z7730,(R u1 Z211 1)⟩,⟨Z1023,(R Z5039 u76 76),Z1023,Z1023⟩,⟨Z2144,(R (R Z5813 u38 38) u102 102),Z2144,Z2144⟩,⟨(R u127 Z2840 127),Z6691,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z404 u88 88),Z3719,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1389,(R Z5228 u90 90),Z1389,Z1389⟩,⟨Z2330,Z6031,Z2330,Z2330⟩,⟨Z2997,(R Z6889 u28 28),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z621 15),Z3885,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5399 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2504,Z6264,Z2504,Z2504⟩,⟨(R u127 Z3165 127),Z7170,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3316 u96 96),(R (R Z7553 u24 24) u88 88),(R u65 Z66 65)⟩,⟨(R u32 (R u15 Z766 15) 32),(R Z4914 u76 76),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z2035,(R (R (R Z5755 u38 38) u100 100) u102 102),Z2035,Z2035⟩,⟨(R Z2697 u100 100),Z6536,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R Z270 u38 38),Z3575,Z7766,(R Z270 u38 38)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z5078 u86 86) u100 100),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u108 Z2173 108),Z5847,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z2884 u24 24),Z6742,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z449 65),Z3762,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1479,(R Z5315 u86 86),Z1479,Z1479⟩,⟨Z2360,Z6071,Z2360,Z2360⟩,⟨(R u127 Z3045 127),(R Z6971 u28 28),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z682,(R Z4733 u76 76),Z682,Z682⟩,⟨Z1765,(R (R Z5477 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u113 Z2530 113),Z6328,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3201,Z7356,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3375,(R Z7640 u28 28),(R u65 Z118 65)⟩,⟨Z922,(R (R (R Z4957 u38 38) u76 76) u102 102),Z922,Z922⟩,⟨Z2065,(R Z5778 u100 100),Z2065,Z2065⟩,⟨(R u113 Z2739 113),Z6575,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3632,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1239,(R (R Z5129 u38 38) u102 102),Z1239,Z1239⟩,⟨(R Z2214 u44 44),Z5939,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u49 Z2917 49),(R (R Z6799 u24 24) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z485,Z3816,Z485,Z485⟩,⟨(R u32 Z1504 32),(R (R (R Z5343 u38 38) u86 86) u102 102),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2386,Z6108,Z2386,Z2386⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R (R Z7083 u24 24) u28 28) u88 88),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨Z708,Z4777,Z708,Z708⟩,⟨Z1817,(R Z5531 u90 90),Z1817,Z1817⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z6371 u24 24) u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3222,Z7458,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z164,Z3439,(R Z7674 u28 28),Z164⟩,⟨(R Z969 u81 81),(R (R Z5017 u76 76) u100 100),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2109,(R (R Z5797 u38 38) u102 102),Z2109,Z2109⟩,⟨(R Z2800 u102 102),Z6623,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z364,Z3668,Z364,Z364⟩,⟨(R Z1311 u28 28),Z5166,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5992,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z2965,Z6839,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z550 79),Z3860,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R Z5378 u86 86) u100 100),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6155,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u108 Z3116 108),(R Z7114 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4828 u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1893 u38 38),(R (R (R Z5558 u38 38) u90 90) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2624 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R (R Z7509 u24 24) u28 28) u88 88),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3252 127),(R (R Z7514 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z732 15),(R Z4861 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1912,(R Z5571 u90 90),Z1912,Z1912⟩,⟨(R u113 Z2636 113),Z6416,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3458,Z7688,(R Z188 u76 76)⟩,⟨(R u82 Z998 82),(R (R (R Z5022 u38 38) u76 76) u102 102),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2121,(R (R Z5802 u38 38) u102 102),Z2121,Z2121⟩,⟨(R (R Z2805 u86 86) u102 102),Z6639,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z380,Z3689,Z380,Z380⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5195 u86 86),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2300,Z6003,Z2300,Z2300⟩,⟨Z2977,Z6846,Z2977,Z2977⟩⟩,⟨⟨(R Z562 u76 76),Z3868,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5383 u38 38) u86 86) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2470,Z6166,Z2470,Z2470⟩,⟨(R u63 Z3126 63),Z7131,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3270 63),(R (R Z7536 u24 24) u88 88),Z35⟩,⟨(R u79 Z754 79),Z4888,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2010,(R Z5665 u100 100),Z2010,Z2010⟩,⟨Z2672,(R Z6479 u28 28),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z226 65),Z3539,Z7739,(R u65 Z226 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5048 u76 76),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2155,Z5819,Z2155,Z2155⟩,⟨(R u127 Z2850 127),Z6706,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3741,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5270 u100 100),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2343,(R (R Z6046 u24 24) u88 88),Z2343,Z2343⟩,⟨Z3012,(R (R (R Z6947 u24 24) u28 28) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z646 79),(R Z4389 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1712,(R Z5414 u86 86),Z1712,Z1712⟩,⟨(R u49 Z2514 49),Z6284,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3183,(R (R Z7309 u24 24) u88 88),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3321,(R (R Z7562 u24 24) u88 88),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u79 Z793 79),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2040,(R (R (R Z5760 u38 38) u100 100) u102 102),Z2040,Z2040⟩,⟨(R u49 Z2705 49),Z6548,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z284,Z3591,Z7817,Z284⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z5086 u86 86),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u108 Z2178 108),Z5864,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2897,(R (R Z6765 u24 24) u88 88),Z2897,Z2897⟩⟩,⟨⟨Z460,Z3769,Z460,Z460⟩,⟨Z1492,(R (R Z5328 u86 86) u90 90),Z1492,Z1492⟩,⟨(R Z2370 u38 38),Z6080,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3057 127),(R Z6978 u28 28),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z691,(R Z4745 u76 76),Z691,Z691⟩,⟨Z1787,Z5484,Z1787,Z1787⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6348,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3211,(R (R Z7400 u24 24) u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3395,(R Z7646 u28 28),(R u65 Z130 65)⟩,⟨Z948,(R (R Z4972 u76 76) u90 90),Z948,Z948⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5785 u100 100),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2753,Z6588,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z334 79),Z3641,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1277,(R Z5150 u100 100),Z1277,Z1277⟩,⟨(R u108 Z2224 108),Z5959,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u49 Z2932 49),(R (R Z6805 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z3827,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u32 Z1512 32),(R (R Z5353 u86 86) u100 100),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R Z2396 u102 102),Z6128,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u108 Z3105 108),(R (R Z7088 u24 24) u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z713,(R (R (R Z4790 u38 38) u86 86) u102 102),Z713,Z713⟩,⟨Z1825,(R (R Z5546 u90 90) u100 100),Z1825,Z1825⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z6380 u24 24) u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3227,(R (R Z7494 u24 24) u88 88),Z3227,Z3227⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3256 127),(R (R Z7519 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R u15 Z739 15),(R Z4867 u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1922 u102 102),(R (R (R Z5608 u38 38) u100 100) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2654,Z6444,Z2654,Z2654⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3467,Z7695,(R (R Z193 u76 76) u100 100)⟩,⟨Z1005,(R (R (R Z5026 u38 38) u76 76) u102 102),Z1005,Z1005⟩,⟨Z2133,(R (R Z5806 u38 38) u102 102),Z2133,Z2133⟩,⟨(R u63 Z2814 63),Z6659,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z392,Z3694,Z392,Z392⟩,⟨Z1371,(R Z5204 u86 86),Z1371,Z1371⟩,⟨Z2314,Z6015,Z2314,Z2314⟩,⟨Z2986,Z6854,Z2986,Z2986⟩⟩,⟨⟨(R Z587 u44 44),Z3876,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u32 (R (R (R Z1628 u24 24) u28 28) u31 31) 32),(R (R (R Z5387 u38 38) u86 86) u102 102),(R u32 (R (R (R Z1628 u24 24) u28 28) u31 31) 32),(R u32 (R (R (R Z1628 u24 24) u28 28) u31 31) 32)⟩,⟨(R u108 Z2491 108),(R (R Z6240 u24 24) u88 88),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u127 Z3151 127),Z7136,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u63 (R u32 Z3274 32) 63),(R (R Z7544 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R u15 Z759 15),Z4894,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2022,(R (R Z5673 u38 38) u102 102),Z2022,Z2022⟩,⟨Z2682,(R Z6492 u28 28),Z2682,Z2682⟩⟩,⟨⟨(R u65 Z237 65),Z3555,Z7753,(R u65 Z237 65)⟩,⟨(R Z1075 u81 81),(R Z5056 u76 76),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u108 Z2164 108),Z5834,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2860,Z6721,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z426 1),Z3747,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z5279 u38 38) u102 102),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2348,(R Z6054 u28 28),Z2348,Z2348⟩,⟨(R Z3016 u90 90),(R (R Z6951 u24 24) u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4604 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1736,(R (R (R Z5464 u38 38) u100 100) u102 102),Z1736,Z1736⟩,⟨(R u49 Z2518 49),(R (R Z6296 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3189,(R (R Z7314 u24 24) u88 88),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3327,(R (R Z7566 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4940 u76 76) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2050,(R Z5770 u100 100),Z2050,Z2050⟩,⟨(R u49 Z2717 49),Z6562,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3614,Z7841,(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1176 u88 88),(R (R (R Z5106 u38 38) u90 90) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2187,Z5872,Z2187,Z2187⟩,⟨(R Z2907 u88 88),Z6790,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z472,Z3793,Z472,Z472⟩,⟨Z1496,(R (R Z5334 u86 86) u90 90),Z1496,Z1496⟩,⟨(R Z2374 u38 38),Z6091,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3068,Z7006,Z3068,Z3068⟩⟩,⟨⟨Z697,(R Z4758 u100 100),Z697,Z697⟩,⟨Z1808,(R (R (R Z5512 u38 38) u90 90) u102 102),Z1808,Z1808⟩,⟨(R u49 Z2544 49),(R (R Z6358 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3215,(R (R Z7407 u24 24) u88 88),Z3215,Z3215⟩⟩⟩,⟨⟨⟨Z149,Z3417,(R Z7651 u28 28),Z149⟩,⟨Z952,(R (R (R Z4982 u38 38) u76 76) u102 102),Z952,Z952⟩,⟨Z2083,(R (R Z5790 u38 38) u102 102),Z2083,Z2083⟩,⟨(R Z2774 u38 38),Z6600,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z343 79),Z3647,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5158 u38 38) u102 102),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2241,(R (R Z5974 u24 24) u88 88),Z2241,Z2241⟩,⟨(R u113 Z2947 113),(R Z6822 u28 28),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z512,Z3831,Z512,Z512⟩,⟨(R u32 Z1516 32),(R Z5359 u86 86),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2401,Z6136,Z2401,Z2401⟩,⟨(R u108 Z3109 108),(R (R Z7093 u24 24) u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z717,(R Z4796 u86 86),Z717,Z717⟩,⟨Z1834,(R (R (R Z5551 u38 38) u90 90) u102 102),Z1834,Z1834⟩,⟨(R u49 Z2596 49),(R (R Z6390 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3234 63),(R (R (R Z7501 u24 24) u28 28) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3260 127),(R (R Z7523 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z744 79),(R (R Z4871 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1989,(R Z5616 u100 100),Z1989,Z1989⟩,⟨Z2661,(R Z6455 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z200 1),Z3506,Z7715,(R u1 Z200 1)⟩,⟨(R u82 Z1012 82),(R Z5035 u76 76),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2141,(R (R Z5810 u38 38) u102 102),Z2141,Z2141⟩,⟨Z2829,Z6668,Z2829,Z2829⟩⟩,⟨⟨Z401,Z3703,Z401,Z401⟩,⟨Z1381,(R Z5222 u90 90),Z1381,Z1381⟩,⟨Z2327,Z6026,Z2327,Z2327⟩,⟨Z2991,Z6880,Z2991,Z2991⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z3881,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5394 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u108 Z2497 108),Z6255,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3162 127),Z7160,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3295 127),(R (R Z7549 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R u15 Z763 15),(R (R Z4905 u76 76) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2028,Z5703,Z2028,Z2028⟩,⟨Z2691,Z6528,Z2691,Z2691⟩⟩,⟨⟨Z247,Z3564,Z7758,Z247⟩,⟨Z1096,(R (R Z5074 u86 86) u90 90),Z1096,Z1096⟩,⟨Z2169,Z5843,Z2169,Z2169⟩,⟨Z2873,(R Z6736 u28 28),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z441 65),Z3759,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1470 u31 31),(R (R Z5283 u38 38) u102 102),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2354,Z6064,Z2354,Z2354⟩,⟨(R u63 Z3025 63),(R (R Z6956 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z671,Z4659,Z671,Z671⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5471 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2526 113),Z6316,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3197,(R (R Z7319 u24 24) u88 88),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3357,(R Z7634 u28 28),(R u65 Z115 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z4945 u76 76) u86 86),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R Z2054 u38 38),(R Z5774 u100 100),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u113 Z2732 113),Z6568,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3618,Z7852,(R u15 Z302 15)⟩,⟨Z1181,(R Z5114 u90 90),Z1181,Z1181⟩,⟨(R Z2210 u44 44),(R Z5907 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z2911 u88 88),(R (R Z6796 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z482,Z3811,Z482,Z482⟩,⟨(R u32 Z1501 32),(R (R Z5339 u86 86) u90 90),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2380,Z6098,Z2380,Z2380⟩,⟨(R Z3092 u44 44),Z7067,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z705,(R Z4768 u86 86),Z705,Z705⟩,⟨(R Z1813 u100 100),(R (R (R Z5523 u38 38) u90 90) u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2568 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3219,(R Z7423 u28 28),Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z160,Z3433,(R Z7670 u28 28),Z160⟩,⟨(R Z965 u81 81),(R (R Z5014 u76 76) u100 100),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2105,(R (R Z5794 u38 38) u102 102),Z2105,Z2105⟩,⟨(R Z2779 u38 38),Z6608,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z353,Z3663,Z353,Z353⟩,⟨Z1298,(R (R Z5162 u38 38) u102 102),Z1298,Z1298⟩,⟨(R u108 Z2280 108),(R Z5984 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u113 Z2956 113),Z6832,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z524 15),Z3848,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1520,(R (R Z5375 u86 86) u100 100),Z1520,Z1520⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6144,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u108 Z3113 108),(R Z7108 u28 28),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z721,(R Z4819 u90 90),Z721,Z721⟩,⟨Z1886,(R (R (R Z5555 u38 38) u90 90) u102 102),Z1886,Z1886⟩,⟨(R u113 Z2621 113),(R (R Z6395 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3239 63),(R (R (R Z7505 u24 24) u28 28) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3266 63),(R (R Z7528 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z748 79),(R (R Z4875 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2004,Z5634,Z2004,Z2004⟩,⟨Z2667,(R Z6460 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z212 1),Z3524,Z7734,(R u1 Z212 1)⟩,⟨Z1025,(R Z5041 u76 76),Z1025,Z1025⟩,⟨Z2145,(R (R Z5814 u38 38) u102 102),Z2145,Z2145⟩,⟨(R u127 Z2841 127),Z6695,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z405 u88 88),Z3722,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1390,(R Z5230 u90 90),Z1390,Z1390⟩,⟨Z2338,Z6032,Z2338,Z2338⟩,⟨Z3002,Z6897,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z622 15),Z3886,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5400 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2509 49),Z6268,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3166 127),Z7171,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3317,(R (R Z7554 u24 24) u88 88),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u15 Z767 15),(R Z4917 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2036,(R (R (R Z5756 u38 38) u100 100) u102 102),Z2036,Z2036⟩,⟨(R Z2698 u100 100),Z6539,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R Z271 u38 38),Z3577,Z7767,(R Z271 u38 38)⟩,⟨Z1129,(R (R (R Z5079 u38 38) u86 86) u102 102),Z1129,Z1129⟩,⟨(R u108 Z2174 108),Z5851,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2886,Z6744,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z450 65),Z3763,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1480,(R (R Z5317 u86 86) u100 100),Z1480,Z1480⟩,⟨Z2361,Z6072,Z2361,Z2361⟩,⟨(R u127 Z3049 127),(R Z6972 u28 28),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z686,(R (R Z4735 u76 76) u86 86),Z686,Z686⟩,⟨Z1770,(R (R Z5478 u38 38) u102 102),Z1770,Z1770⟩,⟨(R u113 Z2531 113),Z6336,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3203,Z7361,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3378,(R Z7641 u28 28),(R u65 Z126 65)⟩,⟨Z937,(R Z4959 u76 76),Z937,Z937⟩,⟨Z2066,(R Z5779 u100 100),Z2066,Z2066⟩,⟨(R u113 Z2743 113),Z6576,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3633,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1259,Z5134,Z1259,Z1259⟩,⟨(R u108 Z2217 108),Z5943,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u49 Z2920 49),(R (R Z6800 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z492,Z3817,Z492,Z492⟩,⟨Z1506,(R Z5344 u86 86),Z1506,Z1506⟩,⟨Z2387,(R (R Z6115 u24 24) u88 88),Z2387,Z2387⟩,⟨(R (R Z3097 u28 28) u44 44),(R (R Z7084 u24 24) u88 88),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨Z709,Z4783,Z709,Z709⟩,⟨Z1819,(R (R (R (R Z5542 u38 38) u90 90) u100 100) u102 102),Z1819,Z1819⟩,⟨(R u113 Z2572 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3223,(R (R (R Z7489 u24 24) u28 28) u88 88),Z3223,Z3223⟩⟩⟩,⟨⟨⟨Z165,Z3451,(R Z7677 u28 28),Z165⟩,⟨Z970,(R (R Z5018 u76 76) u100 100),Z970,Z970⟩,⟨Z2110,(R (R Z5798 u38 38) u102 102),Z2110,Z2110⟩,⟨(R Z2801 u86 86),Z6624,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z366,Z3680,Z366,Z366⟩,⟨(R (R Z1314 u18 18) u28 28),Z5174,(R (R Z1314 u18 18) u28 28),(R (R Z1314 u18 18) u28 28)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z5995,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z2966,Z6841,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z551 79),Z3861,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5379 u86 86) u100 100),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6156,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u108 Z3117 108),(R Z7117 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z727 15),Z4837,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1894 u38 38),(R Z5562 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2632 113),(R (R Z6400 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3248 127),(R (R (R Z7510 u24 24) u28 28) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3253 127),(R (R Z7515 u24 24) u88 88),(R u1 Z6 1)⟩,⟨(R u15 Z734 15),(R Z4862 u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1918 u102 102),(R Z5577 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2645,Z6423,Z2645,Z2645⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3460,Z7690,(R (R Z189 u76 76) u100 100)⟩,⟨(R u82 Z999 82),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2122,(R (R Z5803 u38 38) u102 102),Z2122,Z2122⟩,⟨Z2806,Z6643,Z2806,Z2806⟩⟩,⟨⟨Z383,Z3690,Z383,Z383⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R Z5198 u86 86) u100 100),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2302,Z6004,Z2302,Z2302⟩,⟨Z2978,Z6847,Z2978,Z2978⟩⟩,⟨⟨Z567,Z3873,Z567,Z567⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5384 u38 38) u86 86) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2477 u44 44),Z6168,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3127 63),Z7133,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u63 (R u32 Z3271 32) 63),(R (R Z7537 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R u79 Z755 79),Z4889,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2015,(R Z5668 u100 100),Z2015,Z2015⟩,⟨Z2673,(R Z6483 u28 28),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z227 65),Z3542,Z7740,(R u65 Z227 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5052 u76 76),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2156,Z5824,Z2156,Z2156⟩,⟨(R u127 Z2852 127),Z6710,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3742,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5273 u100 100),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2344,(R (R Z6047 u24 24) u88 88),Z2344,Z2344⟩,⟨(R Z3013 u90 90),(R (R Z6948 u24 24) u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4397 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1733 u38 38),(R Z5417 u86 86),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2515 49),Z6288,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3185,(R (R Z7310 u24 24) u88 88),Z3185,Z3185⟩⟩⟩,⟨⟨⟨Z88,Z3324,(R (R Z7563 u24 24) u88 88),Z88⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4930 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2047,(R Z5761 u100 100),Z2047,Z2047⟩,⟨(R u49 Z2706 49),Z6555,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3593,Z7821,(R Z294 u86 86)⟩,⟨Z1167,(R Z5087 u86 86),Z1167,Z1167⟩,⟨Z2179,Z5866,Z2179,Z2179⟩,⟨Z2899,(R (R Z6779 u24 24) u88 88),Z2899,Z2899⟩⟩,⟨⟨Z462,Z3771,Z462,Z462⟩,⟨Z1493,(R (R (R Z5330 u86 86) u90 90) u100 100),Z1493,Z1493⟩,⟨Z2371,Z6087,Z2371,Z2371⟩,⟨(R u127 Z3061 127),(R Z6981 u28 28),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z692,(R Z4747 u76 76),Z692,Z692⟩,⟨Z1788,Z5486,Z1788,Z1788⟩,⟨Z2541,(R (R Z6350 u24 24) u88 88),Z2541,Z2541⟩,⟨Z3212,(R (R Z7401 u24 24) u88 88),Z3212,Z3212⟩⟩⟩,⟨⟨⟨Z139,Z3397,(R Z7648 u28 28),Z139⟩,⟨Z949,(R (R Z4976 u76 76) u90 90),Z949,Z949⟩,⟨(R Z2080 u102 102),(R Z5786 u100 100),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2755,Z6591,Z2755,Z2755⟩⟩,⟨⟨(R u79 Z335 79),Z3642,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5153 u100 100),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u108 Z2225 108),Z5960,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u113 Z2940 113),(R Z6818 u28 28),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3828,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u32 Z1513 32),(R (R (R Z5354 u38 38) u86 86) u102 102),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2397,Z6131,Z2397,Z2397⟩,⟨Z3106,(R (R Z7089 u24 24) u88 88),Z3106,Z3106⟩⟩,⟨⟨Z714,(R Z4791 u86 86),Z714,Z714⟩,⟨Z1828,(R (R Z5547 u90 90) u100 100),Z1828,Z1828⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z6386 u24 24) u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3228,(R (R Z7498 u24 24) u88 88),Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 Z3257 127),(R (R Z7520 u24 24) u88 88),(R u1 Z15 1)⟩,⟨(R (R u15 Z741 15) u31 31),(R (R Z4868 u38 38) u102 102),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1923,(R Z5610 u100 100),Z1923,Z1923⟩,⟨Z2655,Z6448,Z2655,Z2655⟩⟩,⟨⟨Z194,Z3498,Z7696,Z194⟩,⟨Z1006,(R (R (R Z5027 u38 38) u76 76) u102 102),Z1006,Z1006⟩,⟨Z2134,(R (R Z5807 u38 38) u102 102),Z2134,Z2134⟩,⟨(R u63 Z2815 63),Z6660,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z394,Z3697,Z394,Z394⟩,⟨Z1375,(R Z5206 u86 86),Z1375,Z1375⟩,⟨Z2318,Z6019,Z2318,Z2318⟩,⟨Z2988,Z6866,Z2988,Z2988⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z3878,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u32 (R (R Z1629 u28 28) u31 31) 32),(R (R (R Z5388 u38 38) u86 86) u102 102),(R u32 (R (R Z1629 u28 28) u31 31) 32),(R u32 (R (R Z1629 u28 28) u31 31) 32)⟩,⟨(R u108 Z2492 108),Z6244,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3152 127),Z7154,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3291 127),(R (R Z7545 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R u15 Z760 15),Z4899,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2024,(R (R Z5676 u38 38) u102 102),Z2024,Z2024⟩,⟨Z2684,Z6500,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z238 65),Z3560,Z7755,(R u65 Z238 65)⟩,⟨Z1084,(R Z5057 u86 86),Z1084,Z1084⟩,⟨(R u108 Z2165 108),Z5838,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2862,Z6722,Z2862,Z2862⟩⟩,⟨⟨(R u65 Z434 65),Z3749,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5280 u38 38) u102 102),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2349,(R Z6056 u28 28),Z2349,Z2349⟩,⟨(R Z3017 u90 90),(R (R Z6952 u24 24) u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4617 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1737 u38 38),(R Z5465 u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2520 49),(R Z6304 u28 28),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3194,(R (R Z7316 u24 24) u88 88),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3328,(R Z7567 u28 28),(R u1 Z92 1)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R Z4942 u76 76) u86 86) u100 100),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨(R Z2051 u38 38),(R Z5771 u100 100),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u49 Z2719 49),Z6563,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3615,Z7842,(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1177 u88 88),(R Z5108 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2189,Z5875,Z2189,Z2189⟩,⟨(R Z2908 u88 88),(R (R Z6793 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z475,Z3794,Z475,Z475⟩,⟨Z1497,(R (R Z5335 u86 86) u90 90),Z1497,Z1497⟩,⟨Z2375,Z6092,Z2375,Z2375⟩,⟨Z3071,(R (R Z7054 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨Z702,(R (R Z4759 u38 38) u102 102),Z702,Z702⟩,⟨Z1809,(R Z5514 u90 90),Z1809,Z1809⟩,⟨(R u49 Z2546 49),(R (R Z6360 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3216,(R (R Z7408 u24 24) u88 88),Z3216,Z3216⟩⟩⟩,⟨⟨⟨Z156,Z3418,(R Z7653 u28 28),Z156⟩,⟨Z953,(R Z4990 u76 76),Z953,Z953⟩,⟨Z2084,(R (R Z5791 u38 38) u102 102),Z2084,Z2084⟩,⟨(R Z2776 u38 38),Z6603,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u79 Z344 79),Z3649,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1287 u81 81),(R (R Z5159 u38 38) u102 102),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u108 Z2269 108),(R (R Z5975 u24 24) u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u113 Z2952 113),(R Z6826 u28 28),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z517 15),Z3832,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1517,(R Z5361 u86 86),Z1517,Z1517⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6139,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3110,(R (R Z7094 u24 24) u88 88),Z3110,Z3110⟩⟩,⟨⟨Z718,(R (R Z4804 u38 38) u102 102),Z718,Z718⟩,⟨Z1837,(R (R (R Z5552 u38 38) u90 90) u102 102),Z1837,Z1837⟩,⟨(R u49 Z2597 49),(R (R Z6391 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3235 63),(R (R (R Z7502 u24 24) u28 28) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3261 127),(R (R Z7524 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z745 79),(R (R Z4872 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1990,(R (R Z5619 u38 38) u102 102),Z1990,Z1990⟩,⟨Z2664,(R Z6456 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u1 Z201 1),Z3510,Z7717,(R u1 Z201 1)⟩,⟨Z1016,(R Z5037 u76 76),Z1016,Z1016⟩,⟨Z2142,(R (R Z5811 u38 38) u102 102),Z2142,Z2142⟩,⟨(R u127 Z2834 127),Z6670,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z402 u88 88),Z3713,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1382,(R (R Z5225 u90 90) u100 100),Z1382,Z1382⟩,⟨Z2328,Z6028,Z2328,Z2328⟩,⟨Z2992,Z6881,Z2992,Z2992⟩⟩,⟨⟨Z618,Z3882,Z618,Z618⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5395 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u108 Z2498 108),Z6256,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3163 127),Z7162,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R u127 Z3296 127),(R (R Z7550 u24 24) u88 88),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u32 (R u15 Z764 15) 32),(R (R Z4911 u76 76) u100 100),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z2029,(R (R (R Z5753 u38 38) u100 100) u102 102),Z2029,Z2029⟩,⟨(R Z2694 u100 100),Z6532,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z261,Z3566,Z7763,Z261⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z5075 u86 86),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2171,Z5844,Z2171,Z2171⟩,⟨(R Z2881 u24 24),Z6738,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z446 65),Z3760,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1471 u31 31),(R (R Z5284 u38 38) u102 102),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2355,Z6067,Z2355,Z2355⟩,⟨(R u63 Z3036 63),(R (R Z6957 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z676,Z4697,Z676,Z676⟩,⟨(R Z1762 u100 100),(R (R Z5473 u38 38) u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2527 113),Z6320,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3199,(R Z7332 u28 28),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3359,(R Z7636 u28 28),(R u65 Z116 65)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R Z4948 u76 76) u86 86),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R Z2056 u38 38),(R Z5775 u100 100),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u113 Z2733 113),Z6571,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3619,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1235,(R (R Z5118 u38 38) u102 102),Z1235,Z1235⟩,⟨(R Z2211 u44 44),Z5915,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2912,(R (R Z6797 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨Z483,Z3813,Z483,Z483⟩,⟨(R u32 Z1502 32),(R Z5340 u86 86),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2381,Z6100,Z2381,Z2381⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R Z7068 u24 24) u88 88),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨Z706,(R Z4770 u90 90),Z706,Z706⟩,⟨(R Z1814 u100 100),(R Z5525 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2569 113),(R (R Z6367 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3220,Z7444,Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z161,Z3434,(R Z7671 u28 28),Z161⟩,⟨(R Z966 u81 81),(R (R Z5015 u76 76) u100 100),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2107,(R (R Z5795 u38 38) u102 102),Z2107,Z2107⟩,⟨Z2781,Z6615,Z2781,Z2781⟩⟩,⟨⟨Z354,Z3665,Z354,Z354⟩,⟨Z1307,(R (R Z5163 u38 38) u102 102),Z1307,Z1307⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5988,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u113 Z2958 113),Z6836,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z525 15),Z3854,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1536,(R (R Z5376 u86 86) u100 100),Z1536,Z1536⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6147,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u108 Z3114 108),(R Z7111 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z722,(R Z4823 u90 90),Z722,Z722⟩,⟨Z1891,(R (R (R Z5556 u38 38) u90 90) u102 102),Z1891,Z1891⟩,⟨(R u113 Z2622 113),(R (R Z6396 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3241 63),(R (R (R Z7506 u24 24) u28 28) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u63 Z3267 63),(R (R Z7529 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u79 Z749 79),Z4883,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2006,Z5643,Z2006,Z2006⟩,⟨Z2668,(R Z6466 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z213 1),Z3528,Z7735,(R u1 Z213 1)⟩,⟨Z1046,(R Z5042 u76 76),Z1046,Z1046⟩,⟨Z2146,(R (R Z5815 u38 38) u102 102),Z2146,Z2146⟩,⟨(R u127 Z2846 127),Z6696,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z406,Z3724,Z406,Z406⟩,⟨Z1392,(R (R Z5238 u38 38) u102 102),Z1392,Z1392⟩,⟨Z2339,Z6039,Z2339,Z2339⟩,⟨Z3003,(R (R Z6918 u24 24) u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4257 u86 86) u90 90),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5404 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2510 49),Z6272,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3175,(R (R Z7293 u24 24) u88 88),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3318,(R (R Z7555 u24 24) u88 88),(R u65 Z68 65)⟩,⟨(R u32 (R u15 Z768 15) 32),(R Z4918 u76 76),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2037,(R (R (R Z5757 u38 38) u100 100) u102 102),Z2037,Z2037⟩,⟨(R Z2699 u100 100),Z6540,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R Z272 u38 38),Z3578,Z7768,(R Z272 u38 38)⟩,⟨Z1148,(R Z5080 u86 86),Z1148,Z1148⟩,⟨(R u108 Z2175 108),Z5853,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2888,Z6745,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z452 65),Z3764,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1481,(R (R (R Z5318 u38 38) u86 86) u102 102),Z1481,Z1481⟩,⟨Z2364,Z6075,Z2364,Z2364⟩,⟨(R u127 Z3050 127),(R Z6973 u28 28),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z688,(R (R Z4737 u76 76) u90 90),Z688,Z688⟩,⟨Z1782,(R (R Z5479 u38 38) u102 102),Z1782,Z1782⟩,⟨(R u113 Z2532 113),Z6339,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3208,Z7387,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3380,(R Z7642 u28 28),(R u65 Z127 65)⟩,⟨Z940,(R Z4965 u76 76),Z940,Z940⟩,⟨Z2076,(R Z5781 u100 100),Z2076,Z2076⟩,⟨(R u113 Z2744 113),Z6579,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3635,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1260,Z5135,Z1260,Z1260⟩,⟨(R u108 Z2218 108),Z5954,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u49 Z2921 49),(R (R Z6802 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z503,Z3820,Z503,Z503⟩,⟨Z1507,(R Z5346 u86 86),Z1507,Z1507⟩,⟨Z2390,(R (R Z6116 u24 24) u88 88),Z2390,Z2390⟩,⟨Z3099,(R (R Z7085 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨Z710,(R (R Z4785 u86 86) u90 90),Z710,Z710⟩,⟨Z1821,(R (R Z5543 u90 90) u100 100),Z1821,Z1821⟩,⟨(R u113 Z2573 113),(R (R Z6375 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3224,(R (R Z7490 u24 24) u88 88),Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z167,Z3452,(R Z7683 u28 28),Z167⟩,⟨Z980,(R (R Z5019 u76 76) u100 100),Z980,Z980⟩,⟨Z2113,(R (R Z5799 u38 38) u102 102),Z2113,Z2113⟩,⟨(R (R Z2802 u86 86) u102 102),Z6628,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z371,Z3683,Z371,Z371⟩,⟨Z1341,Z5175,Z1341,Z1341⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z5996,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z2969,Z6842,Z2969,Z2969⟩⟩,⟨⟨(R u79 Z555 79),Z3863,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5380 u86 86) u100 100),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z2454,Z6159,Z2454,Z2454⟩,⟨Z3119,Z7121,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z728 15),(R Z4839 u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1896 u38 38),(R Z5563 u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2633 113),Z6410,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3249 127),(R (R (R Z7511 u24 24) u28 28) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3254 127),(R (R Z7516 u24 24) u88 88),(R u1 Z8 1)⟩,⟨(R u15 Z735 15),(R Z4864 u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1919 u102 102),(R Z5581 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2647,Z6428,Z2647,Z2647⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3463,Z7691,(R (R Z191 u76 76) u100 100)⟩,⟨(R u82 Z1000 82),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2130,(R (R Z5804 u38 38) u102 102),Z2130,Z2130⟩,⟨(R u63 Z2808 63),Z6647,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z386,Z3691,Z386,Z386⟩,⟨Z1369,(R (R (R Z5199 u38 38) u86 86) u102 102),Z1369,Z1369⟩,⟨Z2303,Z6007,Z2303,Z2303⟩,⟨Z2981,Z6849,Z2981,Z2981⟩⟩,⟨⟨Z576,Z3874,Z576,Z576⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5385 u38 38) u86 86) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2478,Z6236,Z2478,Z2478⟩,⟨(R u63 Z3128 63),Z7134,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u63 Z3272 63),(R (R Z7539 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R u79 Z757 79),Z4892,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2016,(R Z5670 u100 100),Z2016,Z2016⟩,⟨Z2678,(R Z6488 u28 28),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z232 65),Z3543,Z7748,(R u65 Z232 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5054 u76 76),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z2157 u44 44),Z5828,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2855,Z6712,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z423 1),Z3745,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5277 u38 38) u102 102),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2345,(R (R Z6048 u24 24) u88 88),Z2345,Z2345⟩,⟨(R Z3014 u90 90),(R (R Z6949 u24 24) u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4553 u38 38) u100 100) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1734 u38 38),(R (R Z5421 u90 90) u100 100),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2516 49),Z6292,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3186,(R (R Z7311 u24 24) u88 88),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3325,(R (R Z7564 u24 24) u88 88),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4936 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2048,(R Z5768 u100 100),Z2048,Z2048⟩,⟨(R u49 Z2707 49),Z6556,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3595,Z7837,(R Z295 u102 102)⟩,⟨Z1168,(R (R Z5093 u38 38) u102 102),Z1168,Z1168⟩,⟨Z2180,Z5867,Z2180,Z2180⟩,⟨Z2902,Z6783,Z2902,Z2902⟩⟩,⟨⟨Z465,Z3773,Z465,Z465⟩,⟨Z1494,(R (R (R (R Z5331 u38 38) u86 86) u90 90) u102 102),Z1494,Z1494⟩,⟨(R Z2372 u38 38),Z6088,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3062 127),Z6992,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z694,(R Z4750 u76 76),Z694,Z694⟩,⟨Z1789,Z5491,Z1789,Z1789⟩,⟨(R u49 Z2542 49),(R (R (R Z6354 u24 24) u28 28) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3213,(R (R Z7403 u24 24) u88 88),Z3213,Z3213⟩⟩⟩,⟨⟨⟨Z141,Z3399,(R Z7649 u28 28),Z141⟩,⟨Z950,(R (R Z4978 u76 76) u90 90),Z950,Z950⟩,⟨(R Z2081 u100 100),(R Z5788 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2757,Z6595,Z2757,Z2757⟩⟩,⟨⟨(R u79 Z340 79),Z3644,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5155 u100 100),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2229,Z5968,Z2229,Z2229⟩,⟨(R u113 Z2943 113),(R Z6819 u28 28),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z510 u90 90),Z3829,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u32 Z1514 32),(R Z5355 u86 86),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R Z2398 u102 102),Z6132,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u108 Z3107 108),(R (R Z7091 u24 24) u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z715,(R Z4794 u86 86),Z715,Z715⟩,⟨Z1830,(R (R Z5548 u90 90) u100 100),Z1830,Z1830⟩,⟨Z2594,(R (R Z6387 u24 24) u88 88),Z2594,Z2594⟩,⟨Z3229,(R (R Z7499 u24 24) u88 88),Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3258 127),(R (R Z7521 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z742 79),(R (R Z4869 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1977,(R Z5611 u100 100),Z1977,Z1977⟩,⟨Z2656,(R Z6450 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u1 Z195 1),Z3500,Z7698,(R u1 Z195 1)⟩,⟨(R u82 Z1010 82),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2135,(R (R Z5808 u38 38) u102 102),Z2135,Z2135⟩,⟨(R u63 Z2820 63),Z6663,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z397,Z3699,Z397,Z397⟩,⟨Z1376,(R Z5207 u86 86),Z1376,Z1376⟩,⟨Z2319,Z6023,Z2319,Z2319⟩,⟨Z2989,Z6870,Z2989,Z2989⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z3879,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),(R (R (R Z5389 u38 38) u86 86) u102 102),(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨(R u108 Z2493 108),(R Z6248 u28 28),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3153 127),Z7155,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3292 127),(R (R Z7546 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R u32 (R u15 Z761 15) 32),Z4902,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z2025,(R (R Z5679 u38 38) u102 102),Z2025,Z2025⟩,⟨Z2686,Z6507,Z2686,Z2686⟩⟩,⟨⟨(R u65 Z239 65),Z3561,Z7756,(R u65 Z239 65)⟩,⟨Z1085,(R (R Z5064 u38 38) u102 102),Z1085,Z1085⟩,⟨(R u108 Z2166 108),Z5839,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2870,Z6728,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z437 65),Z3756,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1447,(R (R Z5281 u38 38) u102 102),Z1447,Z1447⟩,⟨Z2351,Z6062,Z2351,Z2351⟩,⟨Z3018,(R (R Z6953 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z659 79),Z4637,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5466 u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2524 49),Z6311,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3195,(R (R Z7317 u24 24) u88 88),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3351,(R Z7577 u28 28),(R u1 Z103 1)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R (R Z4943 u38 38) u76 76) u86 86) u102 102),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨(R Z2052 u38 38),(R Z5772 u100 100),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u113 Z2727 113),Z6564,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3616,Z7850,(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1179 u88 88),(R Z5111 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2203,Z5879,Z2203,Z2203⟩,⟨(R Z2909 u88 88),(R (R (R Z6794 u24 24) u28 28) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z478,Z3799,Z478,Z478⟩,⟨Z1499,(R (R Z5336 u86 86) u90 90),Z1499,Z1499⟩,⟨Z2377,Z6095,Z2377,Z2377⟩,⟨Z3073,Z7058,Z3073,Z3073⟩⟩,⟨⟨Z703,Z4761,Z703,Z703⟩,⟨Z1810,(R Z5520 u90 90),Z1810,Z1810⟩,⟨(R u49 Z2547 49),(R (R Z6362 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3217,(R (R Z7409 u24 24) u88 88),Z3217,Z3217⟩⟩⟩,⟨⟨⟨Z158,Z3420,(R Z7657 u28 28),Z158⟩,⟨Z960,(R (R (R Z4993 u38 38) u76 76) u102 102),Z960,Z960⟩,⟨Z2096,(R (R Z5792 u38 38) u102 102),Z2096,Z2096⟩,⟨(R Z2777 u38 38),Z6604,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u79 Z346 79),Z3651,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1294,(R (R Z5160 u38 38) u102 102),Z1294,Z1294⟩,⟨(R u108 Z2271 108),(R (R Z5976 u24 24) u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u113 Z2953 113),Z6829,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3842,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1518,(R (R (R (R Z5373 u38 38) u86 86) u100 100) u102 102),Z1518,Z1518⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6140,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u108 Z3111 108),(R Z7095 u28 28),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z719,(R (R Z4816 u90 90) u100 100),Z719,Z719⟩,⟨Z1871,(R (R (R Z5553 u38 38) u90 90) u102 102),Z1871,Z1871⟩,⟨(R u49 Z2598 49),(R (R Z6392 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3237 63),(R (R (R Z7503 u24 24) u28 28) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3263 127),(R (R Z7525 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z746 79),(R (R Z4873 u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2001,(R (R Z5621 u38 38) u102 102),Z2001,Z2001⟩,⟨Z2665,(R Z6458 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z206 1),Z3517,Z7722,(R u1 Z206 1)⟩,⟨(R Z1021 u88 88),(R Z5038 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2143,(R (R Z5812 u38 38) u102 102),Z2143,Z2143⟩,⟨(R u127 Z2837 127),Z6672,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z403 u88 88),Z3716,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1388,(R (R (R Z5226 u38 38) u90 90) u102 102),Z1388,Z1388⟩,⟨Z2329,Z6030,Z2329,Z2329⟩,⟨Z2994,(R (R Z6887 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z620 15),Z3883,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5398 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2500,Z6260,Z2500,Z2500⟩,⟨(R u127 Z3164 127),Z7169,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 Z3298 127),(R (R Z7551 u24 24) u88 88),(R u65 Z65 65)⟩,⟨(R u15 Z765 15),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2030,(R (R (R Z5754 u38 38) u100 100) u102 102),Z2030,Z2030⟩,⟨(R Z2696 u100 100),Z6535,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R Z269 u38 38),Z3572,Z7765,(R Z269 u38 38)⟩,⟨(R Z1100 u24 24),(R Z5076 u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2172,Z5845,Z2172,Z2172⟩,⟨(R Z2883 u24 24),Z6741,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z447 65),Z3761,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1478,(R Z5314 u86 86),Z1478,Z1478⟩,⟨Z2358,Z6068,Z2358,Z2358⟩,⟨(R u63 Z3037 63),(R (R Z6958 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z677,Z4699,Z677,Z677⟩,⟨(R Z1763 u102 102),(R (R Z5474 u38 38) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2528 113),Z6323,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3200,(R Z7334 u28 28),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3372,(R Z7639 u28 28),(R u65 Z117 65)⟩,⟨Z917,(R (R Z4951 u76 76) u86 86),Z917,Z917⟩,⟨Z2064,(R Z5776 u100 100),Z2064,Z2064⟩,⟨(R u113 Z2738 113),Z6572,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3620,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1236,(R Z5128 u100 100),Z1236,Z1236⟩,⟨(R Z2212 u44 44),Z5931,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u49 Z2914 49),(R (R Z6798 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z484,Z3814,Z484,Z484⟩,⟨(R u32 Z1503 32),(R (R Z5342 u86 86) u100 100),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2384,Z6107,Z2384,Z2384⟩,⟨(R (R Z3095 u28 28) u44 44),(R (R Z7082 u24 24) u88 88),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨Z707,(R (R Z4775 u38 38) u102 102),Z707,Z707⟩,⟨(R Z1815 u100 100),(R Z5529 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2570 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3221,Z7450,Z3221,Z3221⟩⟩⟩,⟨⟨⟨Z163,Z3437,(R Z7672 u28 28),Z163⟩,⟨(R Z967 u81 81),(R (R Z5016 u76 76) u100 100),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2108,(R (R Z5796 u38 38) u102 102),Z2108,Z2108⟩,⟨Z2790,Z6619,Z2790,Z2790⟩⟩,⟨⟨Z360,Z3666,Z360,Z360⟩,⟨(R (R Z1309 u18 18) u28 28),(R (R Z5164 u38 38) u102 102),(R (R Z1309 u18 18) u28 28),(R (R Z1309 u18 18) u28 28)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z5991,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z2961,Z6837,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z531 15),Z3858,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R Z5377 u86 86) u100 100),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6148,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3115,(R Z7112 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z723,(R Z4825 u90 90),Z723,Z723⟩,⟨(R Z1892 u38 38),(R (R (R Z5557 u38 38) u90 90) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2623 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3242 63),(R (R (R Z7508 u24 24) u28 28) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u63 (R u32 Z3268 32) 63),(R (R Z7530 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R u79 Z750 79),Z4884,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2007,Z5644,Z2007,Z2007⟩,⟨Z2670,(R Z6467 u28 28),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z221 65),Z3536,Z7737,(R u65 Z221 65)⟩,⟨Z1048,(R Z5046 u76 76),Z1048,Z1048⟩,⟨Z2153,(R (R Z5816 u38 38) u102 102),Z2153,Z2153⟩,⟨(R u127 Z2847 127),Z6700,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3733,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1393,(R (R Z5249 u38 38) u102 102),Z1393,Z1393⟩,⟨Z2340,Z6040,Z2340,Z2340⟩,⟨Z3005,(R (R Z6932 u24 24) u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4259 u86 86) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5412 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2511 49),Z6279,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3177,(R (R Z7307 u24 24) u88 88),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3319,(R (R Z7556 u24 24) u88 88),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u79 Z786 79),(R (R Z4921 u76 76) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2038,(R (R (R Z5758 u38 38) u100 100) u102 102),Z2038,Z2038⟩,⟨Z2700,Z6543,Z2700,Z2700⟩⟩,⟨⟨(R Z273 u38 38),Z3579,Z7779,(R Z273 u38 38)⟩,⟨(R (R Z1150 u24 24) u31 31),(R Z5081 u86 86),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R u108 Z2176 108),Z5855,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2891,Z6746,Z2891,Z2891⟩⟩,⟨⟨Z455,Z3765,Z455,Z455⟩,⟨Z1482,(R Z5323 u86 86),Z1482,Z1482⟩,⟨Z2367,Z6076,Z2367,Z2367⟩,⟨(R u127 Z3051 127),(R Z6975 u28 28),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z689,(R (R (R Z4742 u38 38) u76 76) u102 102),Z689,Z689⟩,⟨Z1783,(R (R Z5480 u38 38) u102 102),Z1783,Z1783⟩,⟨(R u113 Z2534 113),Z6343,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3209,(R (R Z7398 u24 24) u88 88),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3392,(R Z7643 u28 28),(R u65 Z128 65)⟩,⟨Z941,(R (R (R Z4969 u76 76) u90 90) u100 100),Z941,Z941⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5783 u100 100),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u113 Z2745 113),Z6580,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3637,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1273,Z5136,Z1273,Z1273⟩,⟨(R u108 Z2219 108),Z5955,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u49 Z2926 49),(R (R Z6803 u24 24) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3823,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1510,(R Z5348 u86 86),Z1510,Z1510⟩,⟨Z2393,Z6120,Z2393,Z2393⟩,⟨(R u108 Z3100 108),(R (R Z7086 u24 24) u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z711,(R Z4787 u86 86),Z711,Z711⟩,⟨Z1822,(R (R Z5544 u90 90) u100 100),Z1822,Z1822⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z6376 u24 24) u88 88),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3225,(R (R Z7491 u24 24) u88 88),Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z173,Z3454,(R Z7684 u28 28),Z173⟩,⟨(R (R Z995 u24 24) u28 28),(R (R Z5020 u76 76) u100 100),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z2115,(R (R Z5800 u38 38) u102 102),Z2115,Z2115⟩,⟨(R (R Z2803 u86 86) u102 102),Z6631,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R Z377 u24 24),Z3684,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5184,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z5999,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z2972,Z6844,Z2972,Z2972⟩⟩,⟨⟨(R u79 Z556 79),Z3864,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5381 u86 86) u100 100),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2468,Z6163,Z2468,Z2468⟩,⟨Z3124,Z7127,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z730 15),Z4843,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1897,(R Z5568 u90 90),Z1897,Z1897⟩,⟨(R u113 Z2634 113),Z6411,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3250 127),(R (R Z7512 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37981 ok37981)
