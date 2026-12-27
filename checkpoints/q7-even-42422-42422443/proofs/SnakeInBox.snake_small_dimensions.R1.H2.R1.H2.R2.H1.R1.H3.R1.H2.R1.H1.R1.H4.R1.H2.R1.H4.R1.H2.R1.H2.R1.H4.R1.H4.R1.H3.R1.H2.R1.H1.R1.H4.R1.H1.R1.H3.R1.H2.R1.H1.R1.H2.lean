import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s22619 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7896026197850478526480) (lf 57349) (lf 57349)) (node (lf 88859811120682653817520134) (lf 119861129461846) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8929206034056095482002) (lf 1098993770618060882) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16980549853)) (node (node (lf 81000834017453136196747268) (lf 8265123213309972791320) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 32439284441139) (lf 105014501302310) (lf 32439284441139) (lf 32439284441139)) (node (lf 68725718556701) (lf 909804095509397516) (lf 68725718556701) (lf 68725718556701)) (lf 3440927)) (node (node (lf 99516339626131) (lf 1008898681950797864) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 909832138022010900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136355549855912) (lf 93463857414180) (lf 136355549855912) (lf 136355549855912)) (lf 3473755)) (node (node (lf 86322065875085) (lf 12080218164) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940561512599404548) (lf 945860937054306354) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136355885498548) (lf 9002839868166017318962) (lf 136355885498548) (lf 136355885498548)) (lf 1335342))) (node (node (node (lf 1597579) (lf 963849490866470928) (lf 1597579) (lf 1597579)) (node (lf 2751766537) (lf 1080977167783411788) (lf 2751766537) (lf 2751766537)) (node (lf 16577650899) (lf 93461307228168) (lf 16577650899) (lf 16577650899)) (lf 2023663)) (node (node (lf 3154239499) (lf 8855247889082935050268) (lf 3154239499) (lf 3154239499)) (node (lf 8929061900174174208146) (lf 105015708942344) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 778319) (lf 945837291111481364) (lf 778319) (lf 778319)) (lf 3522863)) (node (node (lf 10268893319) (lf 810742496027377708) (lf 10268893319) (lf 10268893319)) (node (lf 101716973658265) (lf 14965768228) (lf 101716973658265) (lf 101716973658265)) (node (lf 16913350828) (lf 5369266212) (lf 16913350828) (lf 16913350828)) (lf 3482023)) (node (node (lf 86441664369572614215221262) (lf 1008905279020630068) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 981897982089117834) (lf 12818350140) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9150697582724241866934) (lf 909828284765208632) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 688195))) (node (node (node (lf 1105927) (lf 9150593946049359642640) (lf 1105927) (lf 1105927)) (node (lf 1053936882281627786) (lf 1080987063388209228) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 104576584825608357357961242) (lf 5369200648) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17248952545)) (node (node (lf 87970662170764) (lf 1080949679992700956) (lf 87970662170764) (lf 87970662170764)) (node (lf 31339638464533) (lf 134148203995144) (lf 31339638464533) (lf 31339638464533)) (node (lf 942183) (lf 7453313349478921994260) (lf 942183) (lf 942183)) (lf 3326269)) (node (node (lf 10330428900450345582600) (lf 927836086473424940) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1126004372998078634) (lf 134148203995172) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990771) (lf 828753595465138214) (lf 1990771) (lf 1990771)) (lf 3506557)) (node (node (lf 1318945) (lf 1008906378532257846) (lf 1318945) (lf 1318945)) (node (lf 100949364644900102929432590) (lf 6375915588) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712114361) (lf 134148203774012) (lf 16712114361) (lf 16712114361)) (lf 1008919577168183374))) (node (node (node (lf 5033517067) (lf 119856968712216) (lf 5033517067) (lf 5033517067)) (node (lf 91277957943849737030778894) (lf 1008926169741606996) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 68725987057755) (lf 76969840771084) (lf 68725987057755) (lf 68725987057755)) (lf 3293453)) (node (node (lf 12013723795) (lf 11274666024) (lf 12013723795) (lf 12013723795)) (node (lf 134152566751380) (lf 1004423672578670604) (lf 134152566751380) (lf 134152566751380)) (node (lf 7986798663) (lf 7748542319452104507412) (lf 7986798663) (lf 7986798663)) (lf 3359055)) (node (node (lf 12550627475) (lf 622638) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 105014769516586) (lf 1564735) (lf 1564735)) (node (lf 66528306159701) (lf 828755793951522858) (lf 66528306159701) (lf 66528306159701)) (lf 810737553325326360)) (node (node (lf 319523) (lf 14630469708) (lf 319523) (lf 319523)) (node (lf 12396716465226540220432) (lf 122609103093830) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16846250171) (lf 1098999263142838340) (lf 16846250171) (lf 16846250171)) (lf 6862945479326081286160)))) (node (node (node (node (lf 155659) (lf 8855274904083629555728) (lf 155659) (lf 155659)) (node (lf 1035927981128999074) (lf 138552827412566) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 64327135158341) (lf 76968229961736) (lf 64327135158341) (lf 64327135158341)) (lf 1056863)) (node (node (lf 86321394720901) (lf 756690504942682140) (lf 86321394720901) (lf 86321394720901)) (node (lf 102816619602099) (lf 12818571332) (lf 102816619602099) (lf 102816619602099)) (node (lf 139103053766813) (lf 1098955282677530636) (lf 139103053766813) (lf 139103053766813)) (lf 3178789)) (node (node (lf 99516339626117) (lf 963862685006069800) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524279136309) (lf 945837291984273428) (lf 66524279136309) (lf 66524279136309)) (node (lf 2056427) (lf 990889780730806308) (lf 2056427) (lf 2056427)) (lf 3408225)) (node (node (lf 121506572181645) (lf 123157382692916) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027664488512300269574) (lf 1099000916571226162) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8121147479) (lf 97861904138290) (lf 8121147479) (lf 8121147479)) (lf 13087703092))) (node (node (node (lf 1089541) (lf 1116971880478769168) (lf 1089541) (lf 1089541)) (node (lf 12349415590) (lf 119852807913548) (lf 12349415590) (lf 12349415590)) (node (lf 1843415) (lf 120952453365768) (lf 1843415) (lf 1843415)) (lf 1958079)) (node (node (lf 9731956871) (lf 113260167282716) (lf 9731956871) (lf 9731956871)) (node (lf 31339638579237) (lf 12818350088) (lf 31339638579237) (lf 31339638579237)) (node (lf 1827023) (lf 747678906567671828) (lf 1827023) (lf 1827023)) (lf 3309875)) (node (node (lf 14429642899) (lf 9297969755648862617644) (lf 14429642899) (lf 14429642899)) (node (lf 1116994424628740264) (lf 12818366500) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 7584210991) (lf 111056043720740) (lf 7584210991) (lf 7584210991)) (lf 3342709)) (node (node (lf 1564833) (lf 8855446060660679245876) (lf 1564833) (lf 1564833)) (node (lf 51132727140427) (lf 111057050353724) (lf 51132727140427) (lf 51132727140427)) (node (lf 1693419988264583224) (lf 1098979471933341752) (lf 1693419988264583224) (lf 1693419988264583224)) (lf 14631067738))) (node (node (node (lf 11208351879) (lf 8855139800492854706200) (lf 11208351879) (lf 11208351879)) (node (lf 4094009387) (lf 1135043453861691468) (lf 4094009387) (lf 4094009387)) (node (lf 138003542139083) (lf 115454224498696) (lf 138003542139083) (lf 138003542139083)) (lf 3195139)) (node (node (lf 10738606222) (lf 981870486714220572) (lf 10738606222) (lf 10738606222)) (node (lf 64325524299813) (lf 122604942032908) (lf 64325524299813) (lf 64325524299813)) (node (lf 1990887) (lf 81368424349716) (lf 1990887) (lf 1990887)) (lf 3195205)) (node (node (lf 10805780629) (lf 8855364991469339918380) (lf 10805780629) (lf 10805780629)) (node (lf 33539064504365) (lf 860288695038050342) (lf 33539064504365) (lf 33539064504365)) (node (lf 7718199347) (lf 91264834306086) (lf 7718199347) (lf 7718199347)) (lf 3408255)) (node (node (lf 2214797329) (lf 12482936890) (lf 2214797329) (lf 2214797329)) (node (lf 1071978770998050958) (lf 122609103093828) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2056315) (lf 1098989367538040892) (lf 2056315) (lf 2056315)) (lf 1117015863829921888))) (node (node (node (lf 11476770955) (lf 927825091357147160) (lf 11476770955) (lf 11476770955)) (node (lf 3154452497) (lf 8855419057754612645974) (lf 3154452497) (lf 3154452497)) (node (lf 51133398294557) (lf 1098955282677268492) (lf 51133398294557) (lf 51133398294557)) (lf 3326229)) (node (node (lf 15944596496403) (lf 9297996775047603634216) (lf 15944596496403) (lf 15944596496403)) (node (lf 65424767508531) (lf 122605478903828) (lf 65424767508531) (lf 65424767508531)) (node (lf 1892519) (lf 8117513229723985657876) (lf 1892519) (lf 1892519)) (lf 3162451)) (node (node (lf 14698373275) (lf 14630469678) (lf 14698373275) (lf 14698373275)) (node (lf 1564859) (lf 945849386612178986) (lf 1564859) (lf 1564859)) (node (lf 66528305913909) (lf 909820588183748650) (lf 66528305913909) (lf 66528305913909)) (lf 10940022812)) (node (node (lf 1400995) (lf 16912449612) (lf 1400995) (lf 1400995)) (node (lf 102157552558725185994768402) (lf 134148203995206) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727329235005) (lf 1098989367538090058) (lf 68727329235005) (lf 68727329235005)) (lf 8264898028930557345808)))) (node (node (node (node (lf 1204357) (lf 117657408552976) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 131956428636256) (lf 1384489) (lf 1384489)) (node (lf 51132995510293) (lf 945832893064773640) (lf 51132995510293) (lf 51132995510293)) (lf 115457138689183988937637950)) (node (node (lf 702640716170477700) (lf 774704903452196892) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133603213615283) (lf 122604941836296) (lf 133603213615283) (lf 133603213615283)) (node (lf 1135030266232520860) (lf 990868890010124300) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3309861)) (node (node (lf 810731505810817156) (lf 9150548923247225389096) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 66524279119913) (lf 1099000914557960212) (lf 66524279119913) (lf 66524279119913)) (node (lf 16846250187) (lf 1098979471933243428) (lf 16846250187) (lf 16846250187)) (lf 3514795)) (node (node (lf 990878240020267148) (lf 927840484519936052) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 50033081294923) (lf 122607895085112) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712130791) (lf 1098976173398556722) (lf 16712130791) (lf 16712130791)) (lf 12483584058))) (node (node (node (lf 4630585349) (lf 1008885487811330064) (lf 4630585349) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 138546787287116) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 2040033) (lf 1098969576328445960) (lf 2040033) (lf 2040033)) (lf 8658067553)) (node (node (lf 927820697673220230) (lf 131951865233436) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 33538661834773) (lf 14965850120) (lf 33538661834773) (lf 33538661834773)) (node (lf 12987084341976450695200) (lf 765693305882492948) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3359031)) (node (node (lf 1253401) (lf 113261241024556) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 14965932068) (lf 1531963) (lf 1531963)) (node (lf 16175194319) (lf 134148203872292) (lf 16175194319) (lf 16175194319)) (lf 3424633)) (node (node (lf 1564827) (lf 12214501430) (lf 1564827) (lf 1564827)) (node (lf 51132458688525) (lf 115461539381308) (lf 51132458688525) (lf 51132458688525)) (node (lf 16712130805) (lf 945857082321141816) (lf 16712130805) (lf 16712130805)) (lf 16107462768))) (node (node (node (lf 79790579942186610048679940) (lf 10200924184) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3020201997) (lf 8043744299713359953998) (lf 3020201997) (lf 3020201997)) (node (lf 9224371956933029675210) (lf 1098999263142838280) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178761)) (node (node (lf 5570207763) (lf 8265105201110486532124) (lf 5570207763) (lf 5570207763)) (node (lf 93091568025198314593222676) (lf 860288693293219852) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1925315) (lf 990873288056471572) (lf 1925315) (lf 1925315)) (lf 3162439)) (node (node (lf 1269787) (lf 9150666019036560490540) (lf 1269787) (lf 1269787)) (node (lf 68723570860061) (lf 909832139229970470) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443662515) (lf 1098969576328691750) (lf 16443662515) (lf 16443662515)) (lf 3539327)) (node (node (lf 10805813393) (lf 138550948364346) (lf 10805813393) (lf 10805813393)) (node (lf 44535523155985) (lf 115455096930372) (lf 44535523155985) (lf 44535523155985)) (node (lf 8255135803) (lf 111056043720772) (lf 8255135803) (lf 8255135803)) (lf 684626313297985552))) (node (node (node (lf 11476885643) (lf 8265069170114444247064) (lf 11476885643) (lf 11476885643)) (node (lf 7583670313) (lf 9298167937122211463254) (lf 7583670313) (lf 7583670313)) (node (lf 53332555767885) (lf 828739301813977100) (lf 53332555767885) (lf 53332555767885)) (lf 3490073)) (node (node (lf 46732801187861) (lf 117659019165736) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957911) (lf 1004400583371014164) (lf 101717107957911) (lf 101717107957911)) (node (lf 16175128745) (lf 91263491948580) (lf 16175128745) (lf 16175128745)) (lf 3424597)) (node (node (lf 33537050976269) (lf 16912449582) (lf 33537050976269) (lf 33537050976269)) (node (lf 581699) (lf 860288695843356722) (lf 581699) (lf 581699)) (node (lf 112434676557187077582389300) (lf 93463857627178) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 94568939110444)) (node (node (lf 88255274378863047984037892) (lf 123159127523406) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 133605361377491) (lf 1004423676739420234) (lf 133605361377491) (lf 133605361377491)) (node (lf 14020102025499227422780) (lf 9003002015344788996178) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 9664053264)))) (node (node (node (node (lf 1204359) (lf 136349106503696) (lf 1204359) (lf 1204359)) (node (lf 3825541159) (lf 138554572243056) (lf 3825541159) (lf 3825541159)) (node (lf 12544308438262509879316) (lf 81368424022024) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2105535)) (node (node (lf 774704907479523460) (lf 98966515908636) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 133603213598867) (lf 14965571592) (lf 133603213598867) (lf 133603213598867)) (node (lf 1826911) (lf 828743699055018004) (lf 1826911) (lf 1826911)) (lf 3227943)) (node (node (lf 3691192343) (lf 8855446054063609479208) (lf 3691192343) (lf 3691192343)) (node (lf 101717107974313) (lf 122607492284452) (lf 101717107974313) (lf 101717107974313)) (node (lf 16980467885) (lf 5369200676) (lf 16980467885) (lf 16980467885)) (lf 3342691)) (node (node (lf 778273) (lf 1080962874132234292) (lf 778273) (lf 778273)) (node (lf 99740291179273090748661770) (lf 945860937456959544) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577880247) (lf 101160438956088) (lf 16577880247) (lf 16577880247)) (lf 1597516))) (node (node (node (lf 4630683653) (lf 9298122862643030704144) (lf 4630683653) (lf 4630683653)) (node (lf 102815948431499) (lf 1135024762163740748) (lf 102815948431499) (lf 102815948431499)) (node (lf 136354475983000) (lf 101160438923272) (lf 136354475983000) (lf 136354475983000)) (lf 17249050873)) (node (node (lf 1140957193) (lf 85767544733724) (lf 1140957193) (lf 1140957193)) (node (lf 64324987412501) (lf 122609640030216) (lf 64324987412501) (lf 64324987412501)) (node (lf 1153045214564941984) (lf 9002812830075578630164) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3277113)) (node (node (lf 10330320810210796666888) (lf 123156845821996) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33539064422427) (lf 120959097602084) (lf 33539064422427) (lf 33539064422427)) (node (lf 1974385) (lf 765703200144965670) (lf 1974385) (lf 1974385)) (lf 3219847)) (node (node (lf 1826967) (lf 136351656640566) (lf 1826967) (lf 1826967)) (node (lf 51132458639373) (lf 122610311200828) (lf 51132458639373) (lf 51132458639373)) (node (lf 17249018101) (lf 4698177596) (lf 17249018101) (lf 17249018101)) (lf 16912769148))) (node (node (node (lf 1138699) (lf 102264782405656) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 8855446074954330406990) (lf 3154468903) (lf 3154468903)) (node (lf 9224371956382669815962) (lf 7748299120674179547148) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293449)) (node (node (lf 10134659219) (lf 8855446047466539712540) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 945860934504169484) (lf 134702591025301) (lf 134702591025301)) (node (lf 1089999768120737954) (lf 990873288056537108) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 3342663)) (node (node (lf 10537361555) (lf 837769590141796398) (lf 10537361555) (lf 10537361555)) (node (lf 11658617006051033448476) (lf 1098983323579875366) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 16846315699) (lf 1098969576328790054) (lf 16846315699) (lf 16846315699)) (lf 13087408144)) (node (node (lf 15100813457) (lf 8265105217603160948794) (lf 15100813457) (lf 15100813457)) (node (lf 62128917192781) (lf 122610311200836) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980598971) (lf 120952453726276) (lf 16980598971) (lf 16980598971)) (lf 85771570872336))) (node (node (node (lf 42334217707533) (lf 1080947480969510936) (lf 42334217707533) (lf 42334217707533)) (node (lf 1369155862459154472) (lf 9298167939321234718810) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 53332555702301) (lf 9002839847275296391180) (lf 53332555702301) (lf 53332555702301)) (lf 3490077)) (node (node (lf 83418980840616371454885892) (lf 136350717116456) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7010591510958326464662) (lf 122605479100436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2040049) (lf 93462515236900) (lf 2040049) (lf 2040049)) (lf 3490135)) (node (node (lf 85837127663781805736280084) (lf 100067638165556) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1728707) (lf 105015306387506) (lf 1728707) (lf 1728707)) (node (lf 139104664576181) (lf 990885382684540970) (lf 139104664576181) (lf 139104664576181)) (lf 11544059948)) (node (node (lf 30239724216359) (lf 14630469716) (lf 30239724216359) (lf 30239724216359)) (node (lf 1089990970954113218) (lf 122610311200848) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 16980599005) (lf 8264952072126085890064))))) (node (node (node (node (node (lf 90117) (lf 8855256889685120040976) (lf 90117) (lf 90117)) (node (lf 100616656707719) (lf 123159664394326) (lf 100616656707719) (lf 100616656707719)) (node (lf 51132995625029) (lf 1098993765584724050) (lf 51132995625029) (lf 51132995625029)) (lf 1153060609606975708)) (node (node (lf 86321394720907) (lf 8855446045267516456984) (lf 86321394720907) (lf 86321394720907)) (node (lf 63225878470707) (lf 105014769737770) (lf 63225878470707) (lf 63225878470707)) (node (lf 68725718491165) (lf 76971183210508) (lf 68725718491165) (lf 68725718491165)) (lf 3473695)) (node (node (lf 86321931657349) (lf 1080956277062467624) (lf 86321931657349) (lf 86321931657349)) (node (lf 1515577) (lf 105013293219860) (lf 1515577) (lf 1515577)) (node (lf 1925227) (lf 828760191729549348) (lf 1925227) (lf 1925227)) (lf 3490139)) (node (node (lf 121506572230805) (lf 113261777895476) (lf 121506572230805) (lf 121506572230805)) (node (lf 11953940565910645915652) (lf 990896933328093234) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 138554908754100) (lf 97861904072754) (lf 138554908754100) (lf 138554908754100)) (lf 1597486))) (node (node (node (lf 1335443) (lf 981863889644388368) (lf 1335443) (lf 1335443)) (node (lf 31338833158153) (lf 1117005965339246668) (lf 31338833158153) (lf 31338833158153)) (node (lf 14430134423) (lf 101158828146696) (lf 14430134423) (lf 14430134423)) (lf 2023647)) (node (node (lf 3154239495) (lf 100066027552796) (lf 3154239495) (lf 3154239495)) (node (lf 8929061901273685835922) (lf 122607894986760) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1843423) (lf 990873288056274964) (lf 1843423) (lf 1843423)) (lf 3244337)) (node (node (lf 12282175639) (lf 7600869300864496861228) (lf 12282175639) (lf 12282175639)) (node (lf 136901614280873) (lf 12818350116) (lf 136901614280873) (lf 136901614280873)) (node (lf 16913399980) (lf 115454224400420) (lf 16913399980) (lf 16913399980)) (lf 3178869)) (node (node (lf 1319067) (lf 1080962874132299828) (lf 1319067) (lf 1319067)) (node (lf 1053955576127045770) (lf 6375899196) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2039929) (lf 101160439021624) (lf 2039929) (lf 2039929)) (lf 1597524))) (node (node (node (lf 2617319431) (lf 9150666003643397701648) (lf 2617319431) (lf 2617319431)) (node (lf 1053944578863022218) (lf 1117015860944044108) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 104576584825608357357895706) (lf 115454224400392) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1157563659344281824)) (node (node (lf 87970662170764) (lf 1134992876326453276) (lf 87970662170764) (lf 87970662170764)) (node (lf 64325255864357) (lf 134155384815624) (lf 64325255864357) (lf 64325255864357)) (node (lf 942187) (lf 828743700665794580) (lf 942187) (lf 942187)) (lf 3350935)) (node (node (lf 10268893333) (lf 1008900880974053420) (lf 10268893333) (lf 10268893333)) (node (lf 1126004372998078618) (lf 134155384815652) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7986913395) (lf 828753596270444582) (lf 7986913395) (lf 7986913395)) (lf 3539325)) (node (node (lf 2214830105) (lf 8265123229802647207990) (lf 2214830105) (lf 2214830105)) (node (lf 131405532717199) (lf 14965850180) (lf 131405532717199) (lf 131405532717199)) (node (lf 2105593) (lf 5369282620) (lf 2105593) (lf 2105593)) (lf 123156241842260))) (node (node (node (lf 80396297311661228071944203) (lf 123155503644696) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 3154485289) (lf 1080987063388209236) (lf 3154485289) (lf 3154485289)) (node (lf 53332555816989) (lf 76970377641996) (lf 53332555816989) (lf 53332555816989)) (lf 3178773)) (node (node (lf 12013756563) (lf 98967321215016) (lf 12013756563) (lf 12013756563)) (node (lf 134152768102548) (lf 1098983321835044876) (lf 134152768102548) (lf 134152768102548)) (node (lf 6912794663) (lf 8117477200926966628372) (lf 6912794663) (lf 6912794663)) (lf 3408207)) (node (node (lf 14698111123) (lf 13825065006) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 93464864260138) (lf 516155) (lf 516155)) (node (lf 68727597867093) (lf 8117396148228301717546) (lf 68727597867093) (lf 68727597867093)) (lf 10939990040)) (node (node (lf 352291) (lf 15033172044) (lf 352291) (lf 352291)) (node (lf 1728595) (lf 115455096930374) (lf 1728595) (lf 1728595)) (node (lf 16846119099) (lf 134148203872326) (lf 16846119099) (lf 16846119099)) (lf 92368640737296)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9664299024) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035920284480454790) (lf 123159932829786) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 46734814781461) (lf 828739301008310280) (lf 46734814781461) (lf 46734814781461)) (lf 1007735)) (node (node (lf 95117487743109) (lf 8264898035527627112476) (lf 95117487743109) (lf 95117487743109)) (node (lf 100617462112403) (lf 115461539487826) (lf 100617462112403) (lf 100617462112403)) (node (lf 139103322218653) (lf 909804095912099852) (lf 139103322218653) (lf 139103322218653)) (lf 3195173)) (node (node (lf 6641530511650192507012) (lf 1116985074618368040) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772715033) (lf 990873288258060308) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925323) (lf 1098976173398310948) (lf 1925323) (lf 1925323)) (lf 3440993)) (node (node (lf 720662262378037388) (lf 131953475846196) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027736546106338197510) (lf 122607895019576) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8121147447) (lf 1098976173398458418) (lf 8121147447) (lf 8121147447)) (lf 12215148598))) (node (node (node (lf 872488965) (lf 8265069165716397735952) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 123151745450060) (lf 1400875) (lf 1400875)) (node (lf 16711950551) (lf 828753594659684360) (lf 16711950551) (lf 16711950551)) (lf 9445859000902036996286)) (node (node (lf 13892722831) (lf 10469670940) (lf 13892722831) (lf 13892722831)) (node (lf 31339638579221) (lf 6375899144) (lf 31339638579221) (lf 31339638579221)) (node (lf 1843297) (lf 7748380189865518874644) (lf 1843297) (lf 1843297)) (lf 3326259)) (node (node (lf 12282159239) (lf 100067101294636) (lf 12282159239) (lf 12282159239)) (node (lf 1116994424628740248) (lf 14965850148) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 7449731119) (lf 1098989367538040868) (lf 7449731119) (lf 7449731119)) (lf 3252619)) (node (node (lf 1826977) (lf 102266795671606) (lf 1826977) (lf 1826977)) (node (lf 44535388921869) (lf 122609103093820) (lf 44535388921869) (lf 44535388921869)) (node (lf 1693423836756623416) (lf 909828285167910968) (lf 1693423836756623416) (lf 1693423836756623416)) (lf 14631329882))) (node (node (node (lf 11208417415) (lf 92369177608216) (lf 11208417415) (lf 11208417415)) (node (lf 3020251149) (lf 963883575726997582) (lf 3020251149) (lf 3020251149)) (node (lf 121510733373595) (lf 120952453726216) (lf 121510733373595) (lf 121510733373595)) (lf 3219847)) (node (node (lf 10738606220) (lf 1008892084881096732) (lf 10738606220) (lf 10738606220)) (node (lf 64325524299797) (lf 860278797688422412) (lf 64325524299797) (lf 64325524299797)) (node (lf 1892547) (lf 81368558567444) (lf 1892547) (lf 1892547)) (lf 3260741)) (node (node (lf 12416393365) (lf 1116987273641623596) (lf 12416393365) (lf 12416393365)) (node (lf 33539064504349) (lf 105014501015590) (lf 33539064504349) (lf 33539064504349)) (node (lf 16577896691) (lf 1098969576328626214) (lf 16577896691) (lf 16577896691)) (lf 3441023)) (node (node (lf 6509830169) (lf 123157785346106) (lf 6509830169) (lf 6509830169)) (node (lf 130856783569038) (lf 12818448452) (lf 130856783569038) (lf 130856783569038)) (node (lf 8389615731) (lf 120952453726268) (lf 8389615731) (lf 8389615731)) (lf 5756068777307456864272))) (node (node (node (lf 13624254603) (lf 963853888912982040) (lf 13624254603) (lf 13624254603)) (node (lf 7583686697) (lf 9150566962934502342742) (lf 7583686697) (lf 7583686697)) (node (lf 68725718605901) (lf 6789149493632830849036) (lf 68725718605901) (lf 68725718605901)) (lf 3375385)) (node (node (lf 29139004497941) (lf 11274911784) (lf 29139004497941) (lf 29139004497941)) (node (lf 30239992635415) (lf 860278798225293332) (lf 30239992635415) (lf 30239992635415)) (node (lf 16040911015) (lf 9002956945263654748180) (lf 16040911015) (lf 16040911015)) (lf 3277139)) (node (node (lf 1286173) (lf 15033172014) (lf 1286173) (lf 1286173)) (node (lf 1564855) (lf 990896932791222314) (lf 1564855) (lf 1564855)) (node (lf 68727329300565) (lf 93463857561642) (lf 68727329300565) (lf 68727329300565)) (lf 13087506460)) (node (node (lf 1466531) (lf 13825114190) (lf 1466531) (lf 1466531)) (node (lf 102158438002440724053245970) (lf 134155384815686) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 14020102025499227619420) (lf 9002956974950468698186) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 9150341744470226436112)))) (node (node (node (node (lf 1335429) (lf 119856431841296) (lf 1335429) (lf 1335429)) (node (lf 2751782949) (lf 136354475212896) (lf 2751782949) (lf 2751782949)) (node (lf 64327672045589) (lf 1098955282677071880) (lf 64327672045589) (lf 64327672045589)) (lf 2105595)) (node (node (lf 774698310208405636) (lf 837755296490569756) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 133602810945683) (lf 105013292728328) (lf 133602810945683) (lf 133602810945683)) (node (lf 1135030266232520860) (lf 1098955282677628940) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3326245)) (node (node (lf 810733704834072708) (lf 9298122875837170237480) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524279119897) (lf 105014500835364) (lf 66524279119897) (lf 66524279119897)) (node (lf 15772246187) (lf 4563894308) (lf 15772246187) (lf 15772246187)) (lf 3539297)) (node (node (lf 990879889489035404) (lf 98961684267060) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 58829174317131) (lf 105015709057080) (lf 58829174317131) (lf 58829174317131)) (node (lf 16712130775) (lf 9003001997752602951730) (lf 16712130775) (lf 16712130775)) (lf 13087752250))) (node (node (node (lf 1409392645) (lf 8043744265628499492880) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267570048622626) (lf 981902372551442508) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1843353) (lf 93462515236872) (lf 1843353) (lf 1843353)) (lf 8658034801)) (node (node (lf 1187857) (lf 136349911810076) (lf 1187857) (lf 1187857)) (node (lf 64325524299827) (lf 122609103093768) (lf 64325524299827) (lf 64325524299827)) (node (lf 106390194929471084095471648) (lf 6789203541226405904404) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3424567)) (node (node (lf 18143619751945) (lf 11543412780) (lf 18143619751945) (lf 18143619751945)) (node (lf 33539064487979) (lf 115461539381284) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040943823) (lf 990907372917112868) (lf 16040943823) (lf 16040943823)) (lf 3449251)) (node (node (lf 1826971) (lf 117659958689846) (lf 1826971) (lf 1826971)) (node (lf 51132727140421) (lf 115455096930364) (lf 51132727140421) (lf 51132727140421)) (node (lf 2040055) (lf 990893079265935416) (lf 2040055) (lf 2040055)) (lf 16107724912))) (node (node (node (lf 9739988966106397196292) (lf 98966247473176) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4094009357) (lf 8265105228598277226574) (lf 4094009357) (lf 4094009357)) (node (lf 8191345281055680184474) (lf 666609714691473420) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3211529)) (node (node (lf 5570224147) (lf 9150548916650155622428) (lf 5570224147) (lf 5570224147)) (node (lf 101716973740181) (lf 105012756185100) (lf 101716973740181) (lf 101716973740181)) (node (lf 1925283) (lf 1098959680723976212) (lf 1925283) (lf 1925283)) (lf 3211591)) (node (node (lf 3959660571) (lf 837768490630152238) (lf 3959660571) (lf 3959660571)) (node (lf 33538661785629) (lf 945860936248999974) (lf 33538661785629) (lf 33538661785629)) (node (lf 16577880275) (lf 8117477210822571278374) (lf 16577880275) (lf 16577880275)) (lf 1597475)) (node (node (lf 15100813469) (lf 963872580610654266) (lf 15100813469) (lf 15100813469)) (node (lf 62128917192783) (lf 122609640030276) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980599027) (lf 990902974870536260) (lf 16980599027) (lf 16980599027)) (lf 684626313834856464))) (node (node (node (lf 13624500363) (lf 8855364980474223640600) (lf 13624500363) (lf 13624500363)) (node (lf 7583670289) (lf 9150666042126304673878) (lf 7583670289) (lf 7583670289)) (node (lf 68725987057749) (lf 7453313345080875483148) (lf 68725987057749) (lf 68725987057749)) (lf 3375389)) (node (node (lf 83417800140907063963435012) (lf 119858042454056) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135802102669491) (lf 860288693830090772) (lf 135802102669491) (lf 135802102669491)) (node (lf 2040039) (lf 91264834125860) (lf 2040039) (lf 2040039)) (lf 3359063)) (node (node (lf 51131384569877) (lf 138546787287086) (lf 51131384569877) (lf 51131384569877)) (node (lf 614467) (lf 1004403883919212594) (lf 614467) (lf 614467)) (node (lf 112434528969722038816768052) (lf 1098971775351947306) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 810742501865848876)) (node (node (lf 88255274414891845003001860) (lf 131955220676686) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 120410953375891) (lf 1098989367538212938) (lf 120410953375891) (lf 120410953375891)) (lf 14020088513050675216444) (lf 98965710602256)))) (node (node (node (node (lf 1597575) (lf 138548129792016) (lf 1597575) (lf 1597575)) (node (lf 2751782921) (lf 113255335444556) (lf 2751782921) (lf 2751782921)) (node (lf 65426781003847) (lf 945837291111350280) (lf 65426781003847) (lf 65426781003847)) (lf 2056439)) (node (node (lf 1171471) (lf 810733699934355484) (lf 1171471) (lf 1171471)) (node (lf 6863008549520194945170) (lf 105014500835336) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 794719) (lf 81367887282196) (lf 794719) (lf 794719)) (lf 3162411)) (node (node (lf 5838675991) (lf 9298275998224501112872) (lf 5838675991) (lf 5838675991)) (node (lf 101717107974297) (lf 105015708942372) (lf 101717107974297) (lf 101717107974297)) (node (lf 16980517037) (lf 120952453562404) (lf 16980517037) (lf 16980517037)) (lf 3285391)) (node (node (lf 221207) (lf 1135006070465986612) (lf 221207) (lf 221207)) (node (lf 129207314800843) (lf 1004418177973239864) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781975) (lf 945857082320977976) (lf 16577781975) (lf 16577781975)) (lf 13825761358))) (node (node (node (lf 4630814725) (lf 8265123208911926280208) (lf 4630814725) (lf 4630814725)) (node (lf 129205167038635) (lf 1008926169741606988) (lf 129205167038635) (lf 129205167038635)) (node (lf 1794139) (lf 4563894280) (lf 1794139) (lf 1794139)) (lf 17249050865)) (node (node (lf 44531361882121) (lf 963856087936237596) (lf 44531361882121) (lf 44531361882121)) (node (lf 33538930286629) (lf 120959097602056) (lf 33538930286629) (lf 33538930286629)) (node (lf 843877) (lf 828743699323617300) (lf 843877) (lf 843877)) (lf 3359035)) (node (node (lf 10330428900450345598996) (lf 131952938975276) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 94905178124558541550665754) (lf 120952655151140) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1657395039200723024) (lf 8117333095634495160358) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 3375485)) (node (node (lf 1564815) (lf 138550679928886) (lf 1564815) (lf 1564815)) (node (lf 12249052440094493409292) (lf 134153237332028) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 17249018101) (lf 111055641018428) (lf 17249018101) (lf 17249018101)) (lf 16913031292))) (node (node (node (lf 2885787659) (lf 10201169944) (lf 2885787659) (lf 2885787659)) (node (lf 3154468879) (lf 981902372551442516) (lf 3154468879) (lf 3154468879)) (node (lf 1810525) (lf 9002677717688710758412) (lf 1810525) (lf 1810525)) (lf 3326217)) (node (node (lf 10403094675) (lf 9298167905236374257692) (lf 10403094675) (lf 10403094675)) (node (lf 101167217918100) (lf 945832893937762316) (lf 101167217918100) (lf 101167217918100)) (node (lf 7852564549) (lf 1098959680724041748) (lf 7852564549) (lf 7852564549)) (lf 3162443)) (node (node (lf 10537361547) (lf 12214255662) (lf 10537361547) (lf 10537361547)) (node (lf 11658900734477227950124) (lf 860285396771553322) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 16309182643) (lf 9002956955159259398182) (lf 16309182643) (lf 16309182643)) (lf 1008895936393117712)) (node (node (lf 1008894837687255184) (lf 13825065036) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 53331750395921) (lf 134153237332036) (lf 53331750395921) (lf 53331750395921)) (node (lf 16846315739) (lf 134148203872324) (lf 16846315739) (lf 16846315739)) (lf 702640711807500304))) (node (node (node (lf 42334217805837) (lf 8043744270026546003992) (lf 42334217805837) (lf 42334217805837)) (node (lf 11216124825265393434640) (lf 9150666047623862812768) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 68725987057693) (lf 76970377838604) (lf 68725987057693) (lf 68725987057693)) (lf 3522845)) (node (node (lf 83418980840616371656237060) (lf 138549740404776) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9076653869361651925158) (lf 105013293121556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16712081577) (lf 93463052107812) (lf 16712081577) (lf 16712081577)) (lf 3539287)) (node (node (lf 85837127663781805736280076) (lf 102266661453876) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 55531042086981) (lf 97862910771250) (lf 55531042086981) (lf 55531042086981)) (node (lf 139104933028021) (lf 1098971775352045610) (lf 139104933028021) (lf 139104933028021)) (lf 13087637548)) (node (node (lf 30239724199943) (lf 16107044948) (lf 30239724199943) (lf 30239724199943)) (node (lf 981902380672499858) (lf 134155384815696) (lf 981902380672499858) (lf 981902380672499858)) (lf 17249050869) (lf 8855247882485865283600))))) (node (node (node (node (node (lf 155653) (lf 102264245534736) (lf 155653) (lf 155653)) (node (lf 127005875314855) (lf 131955757547606) (lf 127005875314855) (lf 127005875314855)) (node (lf 64327672045651) (lf 1098999268176199772) (lf 64327672045651) (lf 64327672045651)) (lf 1056891)) (node (node (lf 95117487743115) (lf 92369446043676) (lf 95117487743115) (lf 95117487743115)) (node (lf 92487031301390908245950482) (lf 105015306608690) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 139103322218715) (lf 945832893065232396) (lf 139103322218715) (lf 139103322218715)) (lf 3490079)) (node (node (lf 99516339658901) (lf 8265069178910537269288) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772813353) (lf 122605479264276) (lf 31339772813353) (lf 31339772813353)) (node (lf 7181262891) (lf 97860561813540) (lf 7181262891) (lf 7181262891)) (lf 3318163)) (node (node (lf 88521223348365) (lf 12080283700) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926681115943859833552900) (lf 990889780932476978) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 138555110105268) (lf 990889780730888242) (lf 138555110105268) (lf 138555110105268)) (lf 123156241842222))) (node (node (node (lf 1597587) (lf 1008885487811264528) (lf 1597587) (lf 1597587)) (node (lf 3825541129) (lf 1135020364117164108) (lf 3825541129) (lf 3825541129)) (node (lf 16577650839) (lf 4026826760) (lf 16577650839) (lf 16577650839)) (lf 2023615)) (node (node (lf 5301985295) (lf 102265050841116) (lf 5301985295) (lf 5301985295)) (node (lf 1482805) (lf 12818284552) (lf 1482805) (lf 1482805)) (node (lf 1827035) (lf 1098959680723779604) (lf 1827035) (lf 1827035)) (lf 3162419)) (node (node (lf 14429659287) (lf 810742496564248620) (lf 14429659287) (lf 14429659287)) (node (lf 136901614182553) (lf 6375899172) (lf 136901614182553) (lf 136901614182553)) (node (lf 1957999) (lf 120952453627940) (lf 1957999) (lf 1957999)) (lf 3277173)) (node (node (lf 1319063) (lf 8043744285419708792884) (lf 1319063) (lf 1319063)) (node (lf 1053962173196812426) (lf 14965833788) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1693423836756623476) (lf 945857082321043512) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 14362632278))) (node (node (node (lf 4764803079) (lf 85772107743256) (lf 4764803079) (lf 4764803079)) (node (lf 1417261) (lf 1135030259721961548) (lf 1417261) (lf 1417261)) (node (lf 104576584825607806998102042) (lf 120952453627912) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3162371)) (node (node (lf 9731948684) (lf 8265069172313467502620) (lf 9731948684) (lf 9731948684)) (node (lf 64325255864341) (lf 860268902083624972) (lf 64325255864341) (lf 64325255864341)) (node (lf 106994141370981130044981282) (lf 7748461254658811691028) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3547567)) (node (node (lf 12416393367) (lf 1080958476085723180) (lf 12416393367) (lf 12416393367)) (node (lf 1126004372998013082) (lf 860280998456541222) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7852679251) (lf 91264028999718) (lf 7852679251) (lf 7852679251)) (lf 3359103)) (node (node (lf 2214830097) (lf 12482871354) (lf 2214830097) (lf 2214830097)) (node (lf 130856783569098) (lf 111063492804676) (lf 130856783569098) (lf 130856783569098)) (node (lf 17249018041) (lf 111056043720764) (lf 17249018041) (lf 17249018041)) (lf 1008923975214694486))) (node (node (node (lf 9597722763) (lf 131951596797976) (lf 9597722763) (lf 9597722763)) (node (lf 3154485265) (lf 1117015860944044116) (lf 3154485265) (lf 3154485265)) (node (lf 51133398294605) (lf 909804095509135372) (lf 51133398294605) (lf 51133398294605)) (lf 3277077)) (node (node (lf 14161436819) (lf 100066832859176) (lf 14161436819) (lf 14161436819)) (node (lf 1499191) (lf 1098955282677751820) (lf 1499191) (lf 1499191)) (node (lf 1958119) (lf 990873288056635412) (lf 1958119) (lf 1958119)) (lf 3457359)) (node (node (lf 12550627467) (lf 688174) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 93464864358442) (lf 516151) (lf 516151)) (node (lf 68727597867061) (lf 93463052255274) (lf 68727597867061) (lf 68727597867061)) (lf 13087473688)) (node (node (lf 417827) (lf 16107044940) (lf 417827) (lf 417827)) (node (lf 50033618231379) (lf 122609640030278) (lf 50033618231379) (lf 50033618231379)) (node (lf 2072701) (lf 945866977925791818) (lf 2072701) (lf 2072701)) (lf 756683907336044560)))) (node (node (node (node (lf 1106053) (lf 113259361976336) (lf 1106053) (lf 1106053)) (node (lf 8486322021408760414342) (lf 131956025983066) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 64327135158293) (lf 76969840574472) (lf 64327135158293) (lf 64327135158293)) (lf 1007711)) (node (node (lf 95118293082253) (lf 6641602571436743295004) (lf 95118293082253) (lf 95118293082253)) (node (lf 133602945179827) (lf 120959097626716) (lf 133602945179827) (lf 133602945179827)) (node (lf 138553499295962) (lf 8117477196528920117260) (lf 138553499295962) (lf 138553499295962)) (lf 3227941)) (node (node (lf 702645114753925252) (lf 1134999473396285480) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524279136297) (lf 1098983322371915796) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925291) (lf 101159096746020) (lf 1925291) (lf 1925291)) (lf 3473761)) (node (node (lf 990879889489084564) (lf 136351522422836) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12027736550504384708614) (lf 105015709040696) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986667575) (lf 1098976173398474802) (lf 7986667575) (lf 7986667575)) (lf 13087719478))) (node (node (node (lf 1409359877) (lf 8855364976076177129488) (lf 1409359877) (lf 1409359877)) (node (lf 32438747504683) (lf 131948912214092) (lf 32438747504683) (lf 32438747504683)) (node (lf 2040023) (lf 91264834125832) (lf 2040023) (lf 2040023)) (lf 2105473)) (node (node (lf 13892706443) (lf 117658213859356) (lf 13892706443) (lf 13892706443)) (node (lf 64325255864371) (lf 14965833736) (lf 64325255864371) (lf 64325255864371)) (node (lf 12987084341976450695248) (lf 9002758786880050085908) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3391797)) (node (node (lf 14429642887) (lf 102266124582956) (lf 14429642887) (lf 14429642887)) (node (lf 1116994424628641944) (lf 111063492804644) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 16175194347) (lf 115454224498724) (lf 16175194347) (lf 16175194347)) (lf 3375481)) (node (node (lf 1269911) (lf 12214435894) (lf 1269911) (lf 1269911)) (node (lf 51132458688581) (lf 12818448444) (lf 51132458688581) (lf 51132458688581)) (node (lf 1693423836756607032) (lf 8117477220718175928376) (lf 1693423836756607032) (lf 1693423836756607032)) (lf 15033720928))) (node (node (node (lf 91269532598407) (lf 94568200896536) (lf 91269532598407) (lf 91269532598407)) (node (lf 33538124898341) (lf 1008919572671791182) (lf 33538124898341) (lf 33538124898341)) (node (lf 138003407855819) (lf 990907372917112840) (lf 138003407855819) (lf 138003407855819)) (lf 3285391)) (node (node (lf 1204243) (lf 1080949679992766492) (lf 1204243) (lf 1204243)) (node (lf 64324987297813) (lf 860280996711710732) (lf 64324987297813) (lf 64324987297813)) (node (lf 1892515) (lf 909808493555843092) (lf 1892515) (lf 1892515)) (lf 3293509)) (node (node (lf 12416458905) (lf 1135001672419541036) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860085) (lf 105014501081126) (lf 68723570860085) (lf 68723570860085)) (node (lf 16846332147) (lf 91264834371622) (lf 16846332147) (lf 16846332147)) (lf 3473791)) (node (node (lf 6509830161) (lf 131953878499386) (lf 6509830161) (lf 6509830161)) (node (lf 53331750412365) (lf 14965932100) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389615707) (lf 134148203872316) (lf 8389615707) (lf 8389615707)) (lf 6641512492847125954576))) (node (node (node (lf 11476787339) (lf 1008889885857775640) (lf 11476787339) (lf 11476787339)) (node (lf 7583686673) (lf 9298140915524447191126) (lf 7583686673) (lf 7583686673)) (node (lf 51133398229021) (lf 765688906493804556) (lf 51133398229021) (lf 51133398229021)) (lf 3408153)) (node (node (lf 46731190542357) (lf 113260972589096) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407855638) (lf 860280997248581652) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577781927) (lf 9003001981259928535060) (lf 16577781927) (lf 16577781927)) (lf 3293523)) (node (node (lf 33537051025429) (lf 16107044910) (lf 33537051025429) (lf 33537051025429)) (node (lf 1597507) (lf 990885382885965866) (lf 1597507) (lf 1597507)) (node (lf 68727329169461) (lf 990885382684377130) (lf 68727329169461) (lf 68727329169461)) (lf 11275624488)) (node (node (lf 88253503491431971867082756) (lf 117661569302606) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 102158438020455122562727954) (lf 122609103142986) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 14020102025499227619388) (lf 990907372917112912) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 9297915697060171284496)))) (node (node (node (node (lf 1597573) (lf 123154966773776) (lf 1597573) (lf 1597573)) (node (lf 31338833174565) (lf 138553498501216) (lf 31338833174565) (lf 31338833174565)) (node (lf 64327135043605) (lf 828743699054886920) (lf 64327135043605) (lf 64327135043605)) (lf 2105591)) (node (node (lf 774704907479523466) (lf 10469359644) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 133603213631667) (lf 122605478772744) (lf 133603213631667) (lf 133603213631667)) (node (lf 138553297944732) (lf 9002956940865608237068) (lf 138553297944732) (lf 138553297944732)) (lf 3162407)) (node (node (lf 810733705035423876) (lf 8265123222106065813544) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 66524279021593) (lf 105014769303588) (lf 66524279021593) (lf 66524279021593)) (node (lf 16980517099) (lf 4698112036) (lf 16980517099) (lf 16980517099)) (lf 3162467)) (node (node (lf 270363) (lf 963869282075770932) (lf 270363) (lf 270363)) (node (lf 50032947060747) (lf 122607895101496) (lf 50032947060747) (lf 50032947060747)) (node (lf 16712130743) (lf 101159633649720) (lf 16712130743) (lf 16712130743)) (lf 1008908582051905594))) (node (node (node (lf 2483134469) (lf 8265105194513416765456) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 1008923970718318668) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16711950489) (lf 1098976173398310920) (lf 16711950489) (lf 16711950489)) (lf 8658034785)) (node (node (lf 1140973581) (lf 138548935098396) (lf 1140973581) (lf 1140973581)) (node (lf 29140480991253) (lf 115461539381256) (lf 29140480991253) (lf 29140480991253)) (node (lf 12987084341976450596896) (lf 801722101559345172) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3506487)) (node (node (lf 31337759285257) (lf 117659287601196) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064487963) (lf 115455096930340) (lf 33539064487963) (lf 33539064487963)) (node (lf 16040911055) (lf 1098993765584617508) (lf 16040911055) (lf 16040911055)) (lf 3506553)) (node (node (lf 1237135) (lf 123157516910646) (lf 1237135) (lf 1237135)) (node (lf 44535388872717) (lf 120959097602108) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712130745) (lf 1098979471933440056) (lf 16712130745) (lf 16712130745)) (lf 16644333688))) (node (node (node (lf 9740061023700435124228) (lf 8855247886883911794712) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11611234445) (lf 9150548944137946316878) (lf 11611234445) (lf 11611234445)) (node (lf 9224371956933029675162) (lf 666609715228344332) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227913)) (node (node (lf 5570256915) (lf 8265123215508996046876) (lf 5570256915) (lf 5570256915)) (node (lf 134702591025331) (lf 105012756250636) (lf 134702591025331) (lf 134702591025331)) (node (lf 1990851) (lf 81369229721620) (lf 1990851) (lf 1990851)) (lf 3260743)) (node (node (lf 6107144219) (lf 12080021550) (lf 6107144219) (lf 6107144219)) (node (lf 68723570810909) (lf 990896932522786854) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577880243) (lf 945847186716491814) (lf 16577880243) (lf 16577880243)) (lf 123156241842243)) (node (node (lf 10805780625) (lf 1116994970222952506) (lf 10805780625) (lf 10805780625)) (node (lf 53331750412305) (lf 120959097602116) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980599019) (lf 1098989367538040900) (lf 16980599019) (lf 16980599019)) (lf 6198808649475800924176))) (node (node (node (lf 1155085) (lf 963853888913047576) (lf 1155085) (lf 1155085)) (node (lf 7583637521) (lf 8855446081551400173658) (lf 7583637521) (lf 7583637521)) (node (lf 53332555767837) (lf 828739302619283468) (lf 53332555767837) (lf 53332555767837)) (lf 3391773)) (node (node (lf 83418980732527781374738436) (lf 123156577386536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107859607) (lf 1004403881905946644) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711999657) (lf 990883183660941348) (lf 16711999657) (lf 16711999657)) (lf 3408215)) (node (node (lf 85835946946058649289785356) (lf 1008923970718318638) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 680003) (lf 105015306321970) (lf 680003) (lf 680003)) (node (lf 112434676543674628493180980) (lf 909820588586516522) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 878300894926897196)) (node (node (lf 88255274414894044026257412) (lf 138552290541646) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 133605092909203) (lf 122609640030288) (lf 133605092909203) (lf 133605092909203)) (lf 14020102025498824769596) (lf 810727102864588816)))) (node (node (node (node (lf 1204363) (lf 927820693310636048) (lf 1204363) (lf 1204363)) (node (lf 31338833174537) (lf 963883575726948428) (lf 31338833174537) (lf 31338833174537)) (node (lf 47834326425623) (lf 1098959680723648520) (lf 47834326425623) (lf 47834326425623)) (lf 2056431)) (node (node (lf 3154255887) (lf 810733700471226396) (lf 3154255887) (lf 3154255887)) (node (lf 8929061901273753084066) (lf 105014769303560) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 778331) (lf 81368424153108) (lf 778331) (lf 778331)) (lf 3244331)) (node (node (lf 5838921751) (lf 11543101484) (lf 5838921751) (lf 5838921751)) (node (lf 101717107875993) (lf 122607894986788) (lf 101717107875993) (lf 101717107875993)) (node (lf 16913400042) (lf 134148203708452) (lf 16913400042) (lf 16913400042)) (lf 3441009)) (node (node (lf 778267) (lf 8265069185507607035956) (lf 778267) (lf 778267)) (node (lf 120410416439435) (lf 1098983324787834936) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577781943) (lf 990893079265771576) (lf 16577781943) (lf 16577781943)) (lf 13826023502))) (node (node (node (lf 10000375941) (lf 8855419019271705673744) (lf 10000375941) (lf 10000375941)) (node (lf 837764100167843978) (lf 1117012562409111628) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 51133398278219) (lf 4698112008) (lf 51133398278219) (lf 51133398278219)) (lf 17249050849)) (node (node (lf 5435957261) (lf 981870486714155036) (lf 5435957261) (lf 5435957261)) (node (lf 33538930286613) (lf 122610311200776) (lf 33538930286613) (lf 33538930286613)) (node (lf 942181) (lf 828743699860488212) (lf 942181) (lf 942181)) (lf 3506491)) (node (node (lf 10330428896601853558792) (lf 136350985551916) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94905178124558541550600218) (lf 122610311200804) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1974511) (lf 801731997163995174) (lf 1974511) (lf 1974511)) (lf 3391869)) (node (node (lf 1826959) (lf 1008906378532192310) (lf 1826959) (lf 1826959)) (node (lf 44535523139655) (lf 134155384815676) (lf 44535523139655) (lf 44535523139655)) (node (lf 2040053) (lf 5369266236) (lf 2040053) (lf 2040053)) (lf 117658683621452))) (node (node (node (lf 5033271307) (lf 113259898847256) (lf 5033271307) (lf 5033271307)) (node (lf 3154436111) (lf 1008923970718318676) (lf 3154436111) (lf 3154436111)) (node (lf 53332555817045) (lf 765688905285795852) (lf 53332555817045) (lf 53332555817045)) (lf 3457291)) (node (node (lf 12013707411) (lf 94569274638376) (lf 12013707411) (lf 12013707411)) (node (lf 134152768102578) (lf 990896930777956364) (lf 134152768102578) (lf 134152768102578)) (node (lf 7852564517) (lf 1098959680724058132) (lf 7852564517) (lf 7852564517)) (lf 3195211)) (node (node (lf 12550643867) (lf 12482723886) (lf 12550643867) (lf 12550643867)) (node (lf 95509714816837451367415836) (lf 860288695306485802) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9224480056519836713138) (lf 801734196187250730) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1080953530431176720)) (node (node (lf 1335331) (lf 688204) (lf 1335331) (lf 1335331)) (node (lf 62127843418129) (lf 134148203995204) (lf 62127843418129) (lf 62127843418129)) (node (lf 16846315707) (lf 990907372917112900) (lf 16846315707) (lf 16846315707)) (lf 702640712344371216))) (node (node (node (lf 80999653353768227677749252) (lf 9150548914451132366872) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1369155862324903952) (lf 105012756471820) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 68725718556749) (lf 76971183144972) (lf 68725718556749) (lf 68725718556749)) (lf 3359007)) (node (node (lf 86321931657363) (lf 927833887450169384) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925142) (lf 81370236354580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1974441) (lf 93463186325540) (lf 1974441) (lf 1974441)) (lf 3359067)) (node (node (lf 85837127663780156267462668) (lf 837768491838160948) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 46734412128261) (lf 122607492431922) (lf 46734412128261) (lf 46734412128261)) (node (lf 138555110105330) (lf 828760191998033970) (lf 138555110105330) (lf 138555110105330)) (lf 1135001675037114412)) (node (node (lf 56628540203047) (lf 16643981396) (lf 56628540203047) (lf 56628540203047)) (node (lf 1089988771729391762) (lf 990907379560972370) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 141304224719069) (lf 100065222246416))))) (node (node (node (node (node (lf 155655) (lf 837748700628860944) (lf 155655) (lf 155655)) (node (lf 819747502366670982) (lf 136353804124246) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 51132995624981) (lf 1098999263142862940) (lf 51132995624981) (lf 51132995624981)) (lf 1056887)) (node (node (lf 95118293049483) (lf 756690504405811228) (lf 95118293049483) (lf 95118293049483)) (node (lf 92487031319405306755432466) (lf 12818571324) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 123709890977949) (lf 990868890010025996) (lf 123709890977949) (lf 123709890977949)) (lf 3522847)) (node (node (lf 99516071190661) (lf 8855364989270316662824) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772813337) (lf 945860935041040404) (lf 31339772813337) (lf 31339772813337)) (node (lf 1958123) (lf 97861903990820) (lf 1958123) (lf 1958123)) (lf 3375457)) (node (node (lf 121506840682637) (lf 117659824472116) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736550504854511682) (lf 1098983324385181746) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 2023543) (lf 1098976173398392882) (lf 2023543) (lf 2023543)) (lf 12080930868))) (node (node (node (lf 7158066364012550996100) (lf 1080943082922934288) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 117653516222540) (lf 12416524455) (lf 12416524455)) (node (lf 1108007568553951382) (lf 5369004040) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1958111)) (node (node (lf 9731956875) (lf 10469605404) (lf 9731956875) (lf 9731956875)) (node (lf 33538930286643) (lf 14965768200) (lf 33538930286643) (lf 33538930286643)) (node (lf 1827031) (lf 747678906030800916) (lf 1827031) (lf 1827031)) (lf 3227955)) (node (node (lf 12282159251) (lf 8264952087519248678956) (lf 12282159251) (lf 12282159251)) (node (lf 833265998702641304) (lf 14965833764) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 7584211023) (lf 134148203773988) (lf 7584211023) (lf 7584211023)) (lf 3309941)) (node (node (lf 1319055) (lf 8265123228703135580212) (lf 1319055) (lf 1319055)) (node (lf 44535388921925) (lf 111063492804668) (lf 44535388921925) (lf 44535388921925)) (node (lf 13872528070710259515448) (lf 990893079265837112) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 14362894422))) (node (node (node (lf 4765048839) (lf 702645109854011416) (lf 4765048839) (lf 4765048839)) (node (lf 3020251173) (lf 1117024657037197388) (lf 3020251173) (lf 3020251173)) (node (lf 121510733439179) (lf 134148203773960) (lf 121510733439179) (lf 121510733439179)) (lf 3187075)) (node (node (lf 87970662170764) (lf 8855364982673246896156) (lf 87970662170764) (lf 87970662170764)) (node (lf 33538661720085) (lf 105012755988492) (lf 33538661720085) (lf 33538661720085)) (node (lf 1925351) (lf 9002839851673342902292) (lf 1925351) (lf 1925351)) (lf 3178821)) (node (node (lf 101715631349909) (lf 8265069181109560524844) (lf 101715631349909) (lf 101715631349909)) (node (lf 9224227823600260169882) (lf 860285396503117862) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852679219) (lf 909818389160493094) (lf 7852679219) (lf 7852679219)) (lf 3383707)) (node (node (lf 6509830173) (lf 113262180548666) (lf 6509830173) (lf 6509830173)) (node (lf 122059683872910) (lf 111057050353732) (lf 122059683872910) (lf 122059683872910)) (node (lf 2039993) (lf 990902974870536252) (lf 2039993) (lf 2039993)) (lf 1080987066810892384))) (node (node (node (lf 10403029131) (lf 136349643374616) (lf 10403029131) (lf 10403029131)) (node (lf 7583686701) (lf 8265123247394833252438) (lf 7583686701) (lf 7583686701)) (node (lf 68725718605909) (lf 76971182948364) (lf 68725718605909) (lf 68725718605909)) (lf 3293461)) (node (node (lf 1220629) (lf 102265856147496) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 105013292859412) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023655) (lf 1098959680724140052) (lf 2023655) (lf 2023655)) (lf 3211601)) (node (node (lf 14698111115) (lf 14362001454) (lf 14698111115) (lf 14698111115)) (node (lf 516143) (lf 945860936517435434) (lf 516143) (lf 516143)) (node (lf 66528306045013) (lf 93463186473002) (lf 66528306045013) (lf 66528306045013)) (lf 1008895936929988632)) (node (node (lf 1368227) (lf 16643981388) (lf 1368227) (lf 1368227)) (node (lf 102158438020456222141603906) (lf 122610311200838) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 70926889558077) (lf 990902974870585418) (lf 70926889558077) (lf 70926889558077)) (lf 7600815242275805528080)))) (node (node (node (node (lf 1138821) (lf 9664364560) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 138553095848026) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 64327672045637) (lf 76970377445384) (lf 64327672045637) (lf 64327672045637)) (lf 974943)) (node (node (lf 95118293049477) (lf 94568469331996) (lf 95118293049477) (lf 95118293049477)) (node (lf 102816485367955) (lf 105012755791880) (lf 102816485367955) (lf 102816485367955)) (node (lf 123160135155868) (lf 945832893065330700) (lf 123160135155868) (lf 123160135155868)) (lf 3260709)) (node (node (lf 810733705035423890) (lf 8265105207707556298792) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 66524279136281) (lf 1098959680724262932) (lf 66524279136281) (lf 66524279136281)) (node (lf 16040943787) (lf 101160438923300) (lf 16040943787) (lf 16040943787)) (lf 3490145)) (node (node (lf 990879889489084556) (lf 138550545711156) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1663051) (lf 101161445654584) (lf 1663051) (lf 1663051)) (node (lf 16712130803) (lf 990889780731052082) (lf 16712130803) (lf 16712130803)) (lf 1008906383028650038))) (node (node (node (lf 2483101701) (lf 963849490866536464) (lf 2483101701) (lf 2483101701)) (node (lf 58827831894059) (lf 136347495596108) (lf 58827831894059) (lf 58827831894059)) (node (lf 1761433) (lf 990883183660941320) (lf 1761433) (lf 1761433)) (lf 8658067577)) (node (node (lf 13892706439) (lf 123155772080156) (lf 13892706439) (lf 13892706439)) (node (lf 33538661834789) (lf 6375915528) (lf 33538661834789) (lf 33538661834789)) (node (lf 12986944728738600452128) (lf 765693304540315668) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3424565)) (node (node (lf 14429905047) (lf 11543347244) (lf 14429905047) (lf 14429905047)) (node (lf 1116994424494424216) (lf 122609103093796) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 16175194343) (lf 120952453726244) (lf 16175194343) (lf 16175194343)) (lf 3408249)) (node (node (lf 1269903) (lf 113261912113206) (lf 1269903) (lf 1269903)) (node (lf 42336231399437) (lf 6375997500) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130805) (lf 9002920936257845018680) (lf 16712130805) (lf 16712130805)) (lf 15033983072))) (node (node (node (lf 22541666230281) (lf 837753097467314200) (lf 22541666230281) (lf 22541666230281)) (node (lf 4094009381) (lf 1080977167783460942) (lf 4094009381) (lf 4094009381)) (node (lf 120410684874907) (lf 1098993765584617480) (lf 120410684874907) (lf 120410684874907)) (lf 3293443)) (node (node (lf 3422724115) (lf 1134992876326518812) (lf 3422724115) (lf 3422724115)) (node (lf 93091568025198314593337364) (lf 860285394758287372) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1990891) (lf 81369229656084) (lf 1990891) (lf 1990891)) (lf 3342661)) (node (node (lf 828750302635278484) (lf 8855446056262632734764) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 33539064438813) (lf 91265841004582) (lf 33539064438813) (lf 33539064438813)) (node (lf 16443662547) (lf 945847186716393510) (lf 16443662547) (lf 16443662547)) (lf 3506559)) (node (node (lf 10805813401) (lf 136351925076026) (lf 10805813401) (lf 10805813401)) (node (lf 62127843434573) (lf 115461539381316) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389615675) (lf 1098999263142838332) (lf 8389615675) (lf 8389615675)) (lf 83572547584016))) (node (node (node (lf 13624270987) (lf 1080947480969445400) (lf 13624270987) (lf 13624270987)) (node (lf 3020234769) (lf 8855446079352376918102) (lf 3020234769) (lf 3020234769)) (node (lf 68725718605853) (lf 828739301277106188) (lf 68725718605853) (lf 68725718605853)) (lf 3424537)) (node (node (lf 46732801155093) (lf 11274977320) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407757334) (lf 860285395295158292) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1974503) (lf 828753594659684388) (lf 1974503) (lf 1974503)) (lf 3342675)) (node (node (lf 33537319477269) (lf 16643981358) (lf 33537319477269) (lf 33537319477269)) (node (lf 565315) (lf 1098983323848310826) (lf 565315) (lf 565315)) (node (lf 112434676557187077582389332) (lf 1098971775351881770) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 13087604776)) (node (node (lf 88255274414894044227608610) (lf 119860592590926) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 102158438020456222074355730) (lf 990902975072010314) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 114852675792889672658288700) (lf 1098999263142838352) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 94567664025616)))) (node (node (node (node (lf 1138823) (lf 131951059927056) (lf 1138823) (lf 1138823)) (node (lf 22542605918217) (lf 136355548954736) (lf 22542605918217) (lf 22542605918217)) (node (lf 12544200348022960848916) (lf 81367887151112) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 2105583)) (node (node (lf 774704907278172292) (lf 85767544487964) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 133602945163411) (lf 12818087944) (lf 133602945163411) (lf 133602945163411)) (node (lf 138553499295900) (lf 801722100888141844) (lf 138553499295900) (lf 138553499295900)) (lf 3211559)) (node (node (lf 1237015) (lf 9298140890235679752232) (lf 1237015) (lf 1237015)) (node (lf 11511308765289616048152) (lf 105015306240036) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16175161517) (lf 111055640952868) (lf 16175161517) (lf 16175161517)) (lf 3309923)) (node (node (lf 270359) (lf 1008905279020564532) (lf 270359) (lf 270359)) (node (lf 58829040082955) (lf 105015709139000) (lf 58829040082955) (lf 58829040082955)) (node (lf 16577880279) (lf 909828284765143096) (lf 16577880279) (lf 16577880279)) (lf 1335372))) (node (node (node (lf 2483200005) (lf 9150548910053085855760) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532266470469812234) (lf 1117010363385823308) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 2039961) (lf 101159633616904) (lf 2039961) (lf 2039961)) (lf 8657969249)) (node (node (lf 1140973577) (lf 927827290380402716) (lf 1140973577) (lf 1140973577)) (node (lf 64324987412517) (lf 115455096930312) (lf 64324987412517) (lf 64324987412517)) (node (lf 17248821469) (lf 801722102901522452) (lf 17248821469) (lf 17248821469)) (lf 3522871)) (node (node (lf 84626873552489231146975240) (lf 119858310889516) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 67624059232307) (lf 122609640030244) (lf 67624059232307) (lf 67624059232307)) (node (lf 1080995317913796814) (lf 1098999263142838308) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3187075)) (node (node (lf 1564823) (lf 131953610063926) (lf 1564823) (lf 1564823)) (node (lf 51132727140365) (lf 120952655151164) (lf 51132727140365) (lf 51132727140365)) (node (lf 16712130745) (lf 9002956965054864048184) (lf 16712130745) (lf 16712130745)) (lf 16644595832))) (node (node (node (lf 9740061028098481635332) (lf 100065759117336) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11611226252) (lf 9298122896727891165262) (lf 11611226252) (lf 11611226252)) (node (lf 9224371956933029609626) (lf 666609716033650700) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260681)) (node (node (lf 5570453523) (lf 9298140883638609985564) (lf 5570453523) (lf 5570453523)) (node (lf 134702322573461) (lf 76972189843468) (lf 134702322573461) (lf 134702322573461)) (node (lf 1990819) (lf 945837291111743508) (lf 1990819) (lf 1990819)) (lf 3293511)) (node (node (lf 6107389979) (lf 98961684070446) (lf 6107389979) (lf 6107389979)) (node (lf 68723570745373) (lf 990883183862710310) (lf 68723570745373) (lf 68723570745373)) (node (lf 16846315731) (lf 990883183661285414) (lf 16846315731) (lf 16846315731)) (lf 10939924496)) (node (node (lf 15100813465) (lf 1008908577555513402) (lf 15100813465) (lf 15100813465)) (node (lf 62127843434513) (lf 120952655151172) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980599003) (lf 115454224498756) (lf 16980599003) (lf 16980599003)) (lf 6641530507245635469328))) (node (node (node (lf 42333143965709) (lf 1008889885857841176) (lf 42333143965709) (lf 42333143965709)) (node (lf 1369119578441187344) (lf 9150593986731289870426) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 68725987057741) (lf 8117396131735627300876) (lf 68725987057741) (lf 68725987057741)) (lf 3440925)) (node (node (lf 83418980840614172431630340) (lf 131952670539816) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135801968418983) (lf 105013293056020) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892521) (lf 828755793682972708) (lf 1892521) (lf 1892521)) (lf 3424599)) (node (node (lf 85837127537679366701088780) (lf 1008926169741606958) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1663171) (lf 122607492366386) (lf 1663171) (lf 1663171)) (node (lf 139104933028083) (lf 945849385739747370) (lf 139104933028083) (lf 139104933028083)) (lf 819749701120606252)) (node (node (lf 1368103) (lf 14362001492) (lf 1368103) (lf 1368103)) (node (lf 133605361344659) (lf 120959097602128) (lf 133605361344659) (lf 133605361344659)) (lf 16980599029) (lf 810727103401459728)))) (node (node (node (node (lf 1335435) (lf 79170474967056) (lf 1335435) (lf 1335435)) (node (lf 3825541157) (lf 1008919572671742028) (lf 3825541157) (lf 3825541157)) (node (lf 12618104422856248672278) (lf 91262015537160) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2056383)) (node (node (lf 5301739535) (lf 8264952078723155656732) (lf 5301739535) (lf 5301739535)) (node (lf 8929043885775664726162) (lf 105015306240008) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778327) (lf 81369229459476) (lf 778327) (lf 778327)) (lf 3359023)) (node (node (lf 10268893331) (lf 98967589650476) (lf 10268893331) (lf 10268893331)) (node (lf 136901614297257) (lf 12818284580) (lf 136901614297257) (lf 136901614297257)) (node (lf 16108044460) (lf 111055641018404) (lf 16108044460) (lf 16108044460)) (lf 3457393)) (node (node (lf 778263) (lf 8855364995867386429492) (lf 778263) (lf 778263)) (node (lf 1053962173398212802) (lf 1099000916973879352) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577650871) (lf 1098979471933276216) (lf 16577650871) (lf 16577650871)) (lf 1335380))) (node (node (node (lf 9933258885) (lf 8855446040869469945872) (lf 9933258885) (lf 9933258885)) (node (lf 1053944578930204834) (lf 1135026961187029068) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 104575551798932480008470554) (lf 111055640952840) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 17249018081)) (node (node (lf 5435957257) (lf 1008892084881031196) (lf 5435957257) (lf 5435957257)) (node (lf 64325524332597) (lf 134153237331976) (lf 64325524332597) (lf 64325524332597)) (node (lf 827459) (lf 828743699994705940) (lf 827459) (lf 827459)) (lf 3277117)) (node (node (lf 10330428900450345598984) (lf 138550008840236) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 855786745484361882) (lf 134153237332004) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2105585) (lf 8117369124431514189862) (lf 2105585) (lf 2105585)) (lf 3416479)) (node (node (lf 8191210140627507527822) (lf 1116992771199696950) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 100949364644900102929465358) (lf 12818366532) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712114361) (lf 120952453627964) (lf 16712114361) (lf 16712114361)) (lf 123156241842252))) (node (node (node (lf 5033287691) (lf 10201235480) (lf 5033287691) (lf 5033287691)) (node (lf 7449468967) (lf 1117010363385823316) (lf 7449468967) (lf 7449468967)) (node (lf 53332555817037) (lf 828739301008506892) (lf 53332555817037) (lf 53332555817037)) (lf 3244301)) (node (node (lf 14161191059) (lf 837761893560336424) (lf 14161191059) (lf 14161191059)) (node (lf 1098979476296319124) (lf 990868890211549196) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6778560549) (lf 909808493958610964) (lf 6778560549) (lf 6778560549)) (lf 3391821)) (node (node (lf 14698127515) (lf 102260219002926) (lf 14698127515) (lf 14698127515)) (node (lf 11658900734476825231388) (lf 105014769451050) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 2007157) (lf 8117369126630537445418) (lf 2007157) (lf 2007157)) (lf 774708756306296856)) (node (node (lf 303139) (lf 14362001484) (lf 303139) (lf 303139)) (node (lf 62128917192721) (lf 134155384815684) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846250203) (lf 1098993765584617540) (lf 16846250203) (lf 16846250203)) (lf 6641584550441164013584))) (node (node (node (lf 81000834017446539126980612) (lf 9298122867041077215256) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 12818571300) (lf 1466419) (lf 1466419)) (node (lf 51132995575837) (lf 1098955282677465100) (lf 51132995575837) (lf 51132995575837)) (lf 3408159)) (node (node (lf 99516071190675) (lf 92364614500392) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651826838) (lf 122605479182356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2039977) (lf 909820588183601188) (lf 2039977) (lf 2039977)) (lf 3391835)) (node (node (lf 85837127663781805736230924) (lf 837768492375031860) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11953940565911115702338) (lf 122607492530226) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1135043461982863540) (lf 828760193340211250) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 1135014320024813612)) (node (node (lf 88859811084653856798556166) (lf 16912449620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1089990970752647314) (lf 990907373118521426) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 17249050845) (lf 819734302119346192))))))
set_option maxRecDepth 524288 in
private def p22619 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ba2308c74d0c211d163a886108e331d2430847178e9e184238ac74b0c211a1e3a28610898b1c5426246858e321312341c7170989068634281a08d031a0c0d0467d8d0e068232ec6810341193e33e81a080c71974031400b8c9e002a324c64900151916322800a86770d8c19d433d86c60cf2222c49d0889110624e8440883f127c20f43c189420f021f6c37507d93a4624d84b0895b126c25644af893612ba720c4a51c8132861b48ca0822b129408a4e7583d239d2651c3691945383e2828e0e9c8b0ddc7224e4d8ab6393271ac3771c6938c61b18e309c770ddc71d438d86e20e3206dc36901b5380e2448e02847b07a411e424183d2090211fc1e9047d1146252845087430ddc1d0439f86ee0e7a700c1eb1c010f1e25483c6878b12a41e243cb89520f2a17dc36b05f50bfe1b582fe86030dac18043f986f20fe21a3c369068d0d061b48340867f0da419f420d83ce0832104c1e70411083e0f3820e853707ac14d429f83d60a7a200c37908010fee1bc83fa840f079c1034427894e109a17cc36b05f10bf61b582fc854707ac151429d83d60a72150c1eb0541090e0f4824287470ddc1d143a586ee0e921ffc37907fd1166252845888ab129422a4453894a114a22bc4a508ad12e625184b89cdb0de4736419383d6064a70cc36b1c313a1e74380c89d1f04ec746c70b0cdf1ccc337467f8cfe068237cc7110df11ace39986b29d1707540644e898ae61c9e1c186cd0e4d32b606789b8995332a46564e878092082a742c51509b139060b381148ba707ac2ec85d305450e0e1b783829a9f0f647204cab8bae122430143fd86f20ff2654cca9195610546a74ca9881a10246544ddd881a3772741c167014e06fa389c63508ea23940e3871302f219ee362867a9d03055c2e883e5088139fe0ea814e994317641a04c9d9942348c64e84071a4912d624d84b49cfb14bc29684d89cf70dac09182f89cf3071c23a8e77893618d425885a51be31c2c398c7330e61239624d81c708ea12c242bc85710960c3c4724857862a0c3442b4de193f628141f28a0c9ab713a42804c4d99da37842058df093730dbc01c80f7189a0e0a1fec55b07f9219e4dc8866939f273c4594d5182b6021c0c54cad995a356c2058d5087fb03941fe443f82aa0f9421f4e7586ee144c26c49cf939e24f21a1c369068539ce0d181ad029d26e647c830b137139c60d581b9029d39be25384a3087139b625284a707f139ae27684eb0c550a160f282849cd3073c0a74e679032285c136896e939f0d3c4e74ca38bb20d0a650ce671942100c6514e678822102c6994e2d8c7638b2732c37907f9196638286589cc7079c2748208868b0da41a24e6186d217641a24e5f82ba063a72ec62f0aca17ba6e9c3b7076a0eac6e94e5b817a02fc6054307860e396c4bc830f1319396e18388529c1f078c03082368d9b1c143664c5181a200dc166840d1c26383c07b46678e0a199a626c6cf0cd31b0c3344c45989a31442048c449cb303c40bc46eb811a021c3758049004d395e1da80bb1049395634d86888d4b026431c862a8b6b16d42e2862a846b018411a40cb8e6e1a92062c0cb034e0312729c26b0fe1394626c85770a39393e6ec84db1bdd3936072840085db0d941764e4b80620e040298e498ca61b22723c03107010a5e0138121052e0bf2722c06b0741390e2538e05004e05640df4e4187be0f4c40e469f8e8e1a7a71fc49b096605dc71ec7090ceb1cfc33a40998baa174c26c4095812a003c04c420b83ce082a71dc06b074538e62df85009c6f05542214e3580d60e92719c50b0a3d1c3e388870e9c6317440ab833a9c5f0da42f08e2d8a5a18aa715c4a506d2178c31541938ab6039414f41918322068c0c9438d89c6011c1c64e29842e389e0f88e2580aa388e34586538e72194a710c5d90c55387e37987470cd538760b580f89c37077c164824d03e9193632687250ae938662cf812f05f9385e29f853d0c55385620680d101f1384e26e82cd03e938460e381a1096219f43a387069c1f1a3c332c71b0cc916e62d785b90c55383608d85891c1704fc2d58e098ce21c4439a45c386ca04642c582ef0b561ac43a3872c822b175c22a410f822a004408745b38b66170c3154dff80d6142c1d184a90796185c30e853d0c0614726fac3770a2601cc1d140db8bc20d0206cc0db01b206fa375c181030a021c0df80d903ce02440138181030a37d236dc1eb05ae37fa36bc1230636053a1e4c4a907911b4e38286d68da31cdc36d46478c8e1b4234dc7370d35192e32586dc8d4f1934375464b8c961b4a34bc7390d2d1a5639b86948d3b1a9c395869c9c0f037c0894e05825204b401341218256049c013411f8242047c0134e038bae057c22a4e0185a6037414f43059c0226e418288f89c030c2418888e4860f0c1c189830910ad0c1e4dc830710cd37fe06e8551053d35fe0d281ad031d0ab61568dff1afe0acc6da4dff857e0a9c6c842ad9b0636641568dcc9bfb079c00d84cb041d37ee0d381af031d07c60ef81f09afb079c2648295041d340e6818d7d1bf634741548d869a07340c15f82a70576342a6fdc2ad058634126fcc7b30eb209b43c14d7d9a0635f26c0c0dd004e13541504d039b020acc1648d029b0334441578d809afb34346be82b71b3d37de0248df5809606fa6f9c03d0225) (q (ReplayFast.packedGroup 6 0x2a6c0178b4b06160a94540836903760d840d4836b044207b434686a316a22b2c06080b90fc620143fe87f104fa08a419b852906420c8c3e788190b163c0c31986b696a30c2c1528b13153600bc11081ed0d1e1afc344869b169606ec0d4803d1e5e2d1419983591c1e05ac5a8806b01920242797cb4b04aa0da44968f351e5d3d1640c826512dd3cd61b48f349e8710545a64f41968a3abe1b48eae9e7f154414e430b86162c4a799c33312f53c9e32f868c86173c9c5a3830b056a2bac1548b49056e2d64794c36b02961704195430b969a3ccc1858a9b005e084426f81f30d22199c1b585c7065604c40a58aeb1e5203dc205841516a62d642a785809e7b06246f94f3b8c02161279cc54f1e6f18042c14f3580d208f2799c22906153cc606f81109e5700ec5a64f27861608441b4836b053a0a6c0c98ee30aa203345a98aeb16b21034166803709ba07cc348868f0cce1c6c07b8f2b0262168c195830716910c2e5898f2706d60c2c4bc4f2f86662d12796c4df16993cae1b4836b053a15042a8857316b13ca61b4836b019a033c14d8b4686170c2c2e38f2886173cac5a4830b086e3ca2185c8e30616214a794cf2b06d626341948b49061a238a793cf27168e0dac7944f2b9e4e2d1c1b58b131e530aa415b8b4916b217041944f2786d20dac14e8ee30aa22bac5ac82cd16253c961b185cf0d0d0dfe01d837f1e473aa40f843f587ea109a75ac5591d693c862e785f09e3f330c6da82cd1a1d3c7601b81ec838b01dc0e2817a9e37190478cc1d909713b9e0e6809f1dce12d278bc02f044613741618f1580ae388c0f94d818c623602789c0a70152009a788c1530b9e0cea787c45f07220f346f34f0d88f605ea785c11b0b12107a784c4831d113c1e13f855f05c1184629d871f0c213c1626f83829d130d447444f03861e04642c582ee9e03071c23a85631ced3bfe09784269dfb072c09f4efb8b12169a77cc47708f2117c46b4ef7801a005c04b4ef5890e12e2779c0af0ea13bc60ae83448bc317742f084d89dbf047476f4eef854a3b8c6814eed83a23a0a523c50d0481210e120806d00d2031a420ca471082210c1ec882894f705746514a4794f60f6c1ef8a4694f729ec1ee8a428cef15442c041378916074c72f40b7823a16340d086b505d902d60a98363038a02dc0ba80b5017219743378136816f19dc339866f0c9e02dc09b4eeb81d6070c0bc4ee98b9a17c276cced902f13b9e1df8ee58dca1c32771c0dd053536067488d810bdd1ade35b87449c2318c47084ee186f20ddc2294edf8b1a0bb276ec6130c2e115c0d783c89db719ec0bd4ed98cf21af2744c1530b9e3a240bd4ed78cde197276ac14b021d3b4e0d784569bf737ec0614eb183a63ac275bc3691d6d3b460a584389d9f36047484ecd835e0322746c1c701da3a344724ecb82be121c0c74ec982d20d0a763c0ed02ed3b1675483829c3718f470d4ec38de61c1c25a4e438112390a19ec1530679056e0ac815b004d0cf61a8833c9d831bfc3714ebf82ba398275ec4b51d1b3a340a04ebb8b2e18aa75cc3910a560efa75bc5dd06863ad62aa862a9d6717841a2433d8b9e0cf2758c64109713abe286823e9d5b040c07e80269d57054c0bd86750e1212ba754c6930d9d3a660ea8e991d4f06d40a74ea58ba20e442214ea381160312750c12105fd3a7e2f184589d3b022c04280269d37125c22b4e9983aa030274bc12305f93a5601e80909d2702a4064467f8cea19fa744c5f10cf719ec3a14e8381560322740c12305fd394e05583ca9c2338441c34e4b89d2082a70dc1d3091612e209cce1b0271391e0af84569c7f06bc0614e3782a605ea716c17b1c7a0e1a714c5d708ad386e33a866c888305542e683e50881384e35386ca9a430ebc6904e118be23606392870898a302b40df48678d0e1c1a42bc1a10e2d1d4629883ca8e9f136c744474d8b9a12ca3a5c63108f63a423a4c6bb06751d1e072855b05411cfe006801902251bae01e86ea852f0dac14b473d8936384239cc1c71c7d1cde1b78e4a8e6700bc714443f893a10fa258c6350961170e18785c28e5707ac6c04721894a3a0a388c49d1d0117562ea8e2c8e0b215c433427584ea394a381c1df18a11b161b78e46846b141411a44b3893a38da1ccc0371c2508ce26e8e1a83db077c0f641e383c608ca11bc1e3046d0e1e24d84b286e30dc41c342ef86ca0bba100c1e1040107fe0f081fe850f0dcc1cc426186ce09820f9c1df03e507be0ef81ee8463078c11841f583be07d20f2c1e5050d0e061b7838086ff0dbc1bf438586de0e121f5c37507d50e261b8838887170dc41c543e786ea0f9a1f7c37507dd0fa61ba83e88887127422143bf89420efa33ec6c50cf91ade36286b68d431b1435041a18e22068233cc7110cf11b0e38887028ce31c4433846c18d861b02349c6c30d25196e361865a8d571b0c355400b8e0a002a330c7050cc11bb638286ec80c71c84031471f8e421c7a372c7210dc91bc639986f08d5f1ccc35746f78e661bda392c73f0e791bfe39f86fe8dbf1cfc36f46ad8e7e1ab2343c7470d0d193e3a3864e8dfb1d1c37e46f38e8e1bca370c7470dc11aee3a386ba8d631d1c358471b8e361c9235fc71b0d7d1ae638d86b88d471cac351465f8e56197a373c7390dcd131639b84c48c8b1cdc32246e98e6e) (ReplayFast.packedGroup 6 0x2b8c08681110312301416e840305552a3e1b586db026213a4107801900820034731821100aa0e0c36280bf017204340b58a8f159e2dd40c4835f08fa2e0a547c36b09d2083c0068131003204345d6816b06b20d7c19985e508fa2a3c5b5818915992a3e1b584e9041e005c1b48243099e1c0e2de857c8d8303cc02d8f7106d613a41078019002e0034731821106d22efc5918aa917b600bc36d8b7905521b040f686910d1e196435f8f53026216f4086816b17420d641af83330bca2d842be84cf048503ce02d8f7106d613a410780411cc608440798b2315522bec01781350582015c329868b03da1b061228247047a2d8211bc0d1055503ce1b58e63044e13a410780190082084407984df007608dc54986c103e61a4432c87028d830a941548f4715dd08de01d84df058207cc34886cd0706102c11b82ab86d20dac5a282a30aa2300211bc4df05823d3c0db81a9029e0dac16d8abf0b7a0c1a079c36b1cc606dc0d48227029e08445948a9715ce2cfc01881351ea6195c33280f3046e03dc2058b330b7a2d1416d8306846f0a941558f47162d03ce06780d1162e2d14599405b9ee20dac274820f002e01040068e630422016c07984db046e2ca454b8ae7006204d420a8f531c920e0a11bc4db058600ec0f986910cb21b0411b81350e07015405f8b028d83136c01d82c303e61a4432c8057046f2a4c20a8f7281e72c8c5548afb09ba0b0c017813503e61a44333865900a202cc05c8ad501260244122816b0e0603cc5e780cf168a2de202dcf7106d613a410780170082003473182110d822c8c55484dd058600bc0f986910cb2016c02a80b301722b540c4809080b71374554802f058607cc34786bf0d22196400c8017008200345ea805b046e01440598093012209140b58f75174108de5ea82c3046e2e841278f74846f04c411b405b89ba2aa401782c303e61a443308659003201040068ad504a202e4028813100b608dc03e405b80b601745b08f2d17891b062af836b09d2083c00c8017008200347318211044e2a3c360840f08122ce455d8bfd168a3c5c09882dd02211b0626d8f7300620e0c7bd86cf01661a4c3608f811f060b0c0f94f8381722b1a7c0c55f06d20dac0498091048a05ac0f88eef163e2ce47bac5e906bd3dce26d8f73152d2a3e26d836b09d2083c00c8017008200347318211044e2a3c7ba8189012e024412280b31ef62a5c7bfc03b1efb3b140f84f7b80623dea7bac4db1eea2a5c563803101723dee1c18e4900a93dd626d8f7385863d3601d8f48951f136c2af836906d610247b98eef1eea00ec0f986910cb23d3455a8a8f168a094416e891f1ef3095c7bbc50d04853d3602b813102220b745a28f4d15b13dd60dd81a901822a5c5998ac7168a02e416e87f29ee710242af8189021a044c09882dd168a2ccc78b8ab49ee30dac7318227171a0dac731822715422c6c01d821109d2083c02084df1ee607c47b886909ee70914123823d16b93dc632c80551edf02fc5cb4f6d826226e2369c6d30d053dae49e8b47861e24aa11ec36906d608fc5a3823c8cbb1acc32e4f69898e14727b3c2e31ec20b727b2c57d1ec7133c28e4f6186d20dac06e82a29ebf046c77d8f5d9c1204ea7adc26d12c93d662858e3a887b0eb421e89e09eaf06240864f55801a0442656c41519593d4e02280569ea3170479d4f4f806e04d41118f149e9b02e402a4f3386d23cca2c1c4c90b053d2e267857e9e933b140f94b4d86d20dac103820900322d327a3c36906d63d0e14e829b099200641074f3f86d20dac5ed8f3f16f13d0603482429e5f1a4436683809e5b0da4795c51300e6090a5acc66701f12d56282828696a709b44b04b51937e0c3c4f3481d877a20725a6c4c905452d2e35386d49693128405281a0968f131c589c017041d2a6e2858e349503005c04847a19d8a07d22f3c4471c690c2e300857c850b15040f2427d882a0e0a11bc16b0219028e0a5832c80172c4c005827d048a3aba005cb131e5a2c4c11b803706160a940fa86910d1e1afc1428b591536002c5a380a306be2d2a051cb4b02e618045aa400b8cce179c589803703be0c2c1528a8106d20d841b580f701f2070c4ff89c912ca26c43d0857b02a604644fe8f030d6a068405180a100152a6e589830b054a08dc01b81f50d22199c2f385e5168e2a6c07c4b47846e0a145ac85bd0afa153c5a9840b16992a6e1b489c906a22d2a2f3c0d1019e2d4c5a28b46850b2c4c18582a5046e00dc0fa868f0e361a4433386890196179c5a380cf0a8e0a147a18575162600dc18582a50ae603dc31785c28bcf2c4c18582a5046e00dc0fa868f0e361a44333836906d62a6c5a28b4b16a6385420687030aea15cc2f383510b8626aa5a2c36906d62bae072855b05452b2e285851c95370da41b585410a8a0a8c0728b52846f08dc575427d848e2d1211bcb1306160a941b4836b16962a6c11b8b4705a60b5c06e8b4916b20a8c26e854104fa3cac0fa868f0e362b2c5a885729e573cac589427d86d20dac06e82a30ab62d4c18582d704fa2d625a8c30b06d20dac2b189c913620d4418788ab020a217a565c36906d60374151855b16a61504589830b05ae2d6426e82a50aea09f62048b4c846f2d2c54d827c8007000c00282370d3a079254dcb13048a09347a046b7942e0c3c4db427d9626))) (q (ReplayFast.packedGroup 6 0x85401b8237049a3c74348866700be101c3818bd480bf03dc09a8aa880af2d14005805704f200ec13e80f515b22b14205805f15c60dd407d8ad080bf09e402b827d01ea2b145a28ad90816034453e803b059a151422181f300be1a4434786670e3603dc361857281eb03d415540fb81f60c5a07ac00b01ea168c1af83eb042608021f5c2c701f60dd45dd4201968a08047a6435f80760da41b58415059a110c0f986910d1e199c38d85730a820a8c0668e1d0265080620585bd180103d65a280f50816104420a8c0117fa154418540f5807603d42218a9d040108f600b80928403110c01d80fb1e9104ce008801d012103ee1b4836b054a0b0414e8551173903d601d836b06ea03ec11b80f5065a0ca409882a501ee1994347823d03e903d611b83750076002c1088abf008604cc07a81f1048a091c79a8b6e81eb0dbc00581e106d20dac34486910c8a199c02c80f701ea0a940b5829b00220242099c03b06d604c419582a51e9103ee181803b168a09fc005836906c20dac16680fb098215042a2854305462a2c0668bb106be08440f98ab50d121a4402186950cce08040ff80f701f20464176825d026605b432e435f86d63db419640fb860600ec5a2800b06d60d7c196813104260b341b481f307d61a443478bb10cce1c6c07d8575072b0d44473435f859a00ec1088f48855700ec1b78b45001607841b4836b160e0aac5798375161a10242a2835f05460a7406682a50b8e13d410881f315261a2434880430dd2191436683ed070a10ec1ca8a9b160113d601d800b06d60cb40988a930086085c78a435f968a2c1c1558af306ea2c3420484cf01e62bb401d800b0426091c7be42ab968a2c1c01d800b042a2bdc15d81f30d221b341558b0d08120e0a155c00b042a00ec57b82bb03e61a3c35f836906d615441518011003a093c2de8af7012205ac1af85e50af909f613c803b00ae2d1400584f50606085413e8b07158a2a3c58682ab081215140f9868f0e3615cc2d18303036e06a41b582e3029e0c1a547c00b042a02cc01d836906d6154414e82a503e62bdc34686a3049e2a3c394c64b15d909f600584f5042a09e401d8b45058207cc34886cd04fa1ca4205841118022ff42a887028e53002c01d821505823d2211bc0cd046d1b0e1b5830f136113d613c8057088602cc01d8b450d861ca427a8415153b0b347a443eb859a07cc34486e901a2017c2a2849f07d513d61ba80b3168a002c60084f5157d1ca60058b99154213d620584f48e071804381405f859a017c0f946c395e62a4c5a28b0706ea2c3420480b3001613d60218f7a8887084c005437586d20dac2a882d5053909e602b8ad504f22bea02fc545081a03441ba800b03c20d8434486910d1e1ba4333871b07d60fb470a80f70ae615d42c4811b0b9a11bc0aa81c30c5e16ac706873500861b0c0d0864500be110a13cc2790c962d8213cc00b042600dc5a28bcf04f209140f886890dd21a6c06881e10c5206ec12c8235178a13d4206854507da10ec1e58e4489eb0ddc5a281eb0c3e06c45ed85511536142c22a84d911c2180427a857c84f3002c79a8b61048e1ca202bc00b06d20dac36d8f611dc6133c15282d300ae2b545c68ba1007a03cc10a8b61049a07bc344868d0d361a8c0798b61001609e40598a8f84b209da13cc0f316c2002c0f0861904b208d413c8bc50a722a6c035851d19560242394c2591239015e1b583691dc60a94005803b00ae1ca43498a7f842607ca02bc03b06d60da477182d3054a1b6c5a2800b00ae2b645718ad108120c5a35cc00b04b2259218bc2151e9109e612c827881e70da47a04057807a00ec1b583691dc60b4c15280dd0db62d1454781f300ae1a3c35c80f314fe2a74204840f062e2ff254eca7f00762a3c0f9868f0d7200f46008403180a0c5e0c4810d02620c5a53fc03b151e3d22079c36b06d23b8c16982a51ec2150413f80f314fe15ca547c00b042a085c55040578b4600ec1b583691dc60b4c15286db168a002c0fb81f30d221964366838314fe2a3c0218057026208a43824a8f956a102455f4a7f86d60da477182d3168a09fc07986c188122e6232bc25916c1192e1b4850d1e810d66132896c850f192c14342e984da2142155c2c3059a2bca11ec24f177503ce1b58b9d0db62dc202dc3691ef1010679781f28017002c7b8805b01e61b04020803b00622a5a020c36b09d2083c00b800d1cc608f459f86db162e2c7c15382ab008202cc048818906b2258413684fd13c901061b58e6309d2083c0068b1f152e005c020821100aa195c35f82e90c2306a40dd80c886b30dac6fe81e70c3e06c459c83ad165a2a6c2858455066f153c26c42e98122024c405816b031209141af8b3908fa203a155ca9714fe0da40dd836103520dac0608f83158e1ff43f8880510160ba427e84ff066e0ed473388170c6614a4308423d847a0a9415d82a91e8e2dd211ec4df06d6398c10881f3055609141278247047a2d7a155c68f0d7e1a44366865906d613a410780411cc6084415580570d1e1afc1b584e9041e005c7318abf0db62a7c2de8aa506b22a74199835b09fa17947b2435986d23dda155c13105562afc1b586db153e13a41078019002e00345528369021a05ac1ac83331eee2a72155c13106d613a41078019008200347318211044e2a3c02a83830172) (q (ReplayFast.packedGroup 6 0x3c2a260c2d5053d0e6626088ca846b1a1477d41df83be0e6472a8234912f0f3c482489381ba044a439c0bf1ef521be25184a701ce39c421c4869899e1482034c50d04aa01a4120484f8b821b0a154c84f05520aec5bb484f97160abc5b94733849e2e92394c1890946129424741bd837a06ac064472780861cca38bc0dd02150e2e1de838a8e2b2734136895c8e07179424846c3829639ba35cc14b16391a6606e82a085af154406e82d70541080626f82008d2f12942548e448d0b1cc438a46558caa01521c5c04709c60e2a340cdf10b5519de08d81cb0c623a3c748464d8c9a1b2a289c6010ced06ce25181ab036612942894401894e129425483a1073e007426784008cef128c252848c8cd30f341e9886e8ccb21a41ec887289eb129c25284f48cc70c04195465f85fa0bfc146820509b1195632f86548cbb129c25285028c9304c473745738a9e39b2289c18b091d140e06f83fa89eb0de472644c5894a12a4261c50b073d13064678461119112fe2f1816906890fb623b85a71be23a421f5c49b08e6158c25883979be2169a1c2c63b1c410dbe18e82fe86c3068c71f435f848a14821aec2cb02e2385218bc5d708a10bae286851e8557166c26c429d8a160e8a142c51307490a0e246815f092d09ee0af845884f31a5c324424d8b3e3bfa100c03b03e9028606b82af03ca02840fa41e385ae19da0b9c1ff04f61a8c34c416f807a044c0b6c01d012d04d610981f081f30b6479440f58e5a16aa049c01d01250286065868880c7015c01b80631742028456940f396921c5a050caf70076137c5ba82b501421a2434886cd0c962d7c34d800b03c2091c12c8235174e142c1c1840b08222ec42f38bb480c7015c01b806315aa2b3c562803b09be0abc06780f503ea1a24348868f0d26032c33386bf02da0b6c17080f303ca15042e0830b0afa2b742f2817306b903ce067813501f2102c2088ad901e62b7209ac333159a033c1b7836b02e60d4456e8601137625c4141800b03c20da409a416d819e0dbc02f891f02de0ccc0b68acc82df0dbc00581e106d2254c0fd864500b2016a0b6c00b03c20da41418955026b07f40fd86850c8a140c02c824281eb09141268eaf1599018e02b803700c603d401b8b79055e002c1b4864b053a2d8207acafb16f20b6c17080f5055e192c5b0824d0666033c00583690426096478e88df0d120c8c06582850af903d657d800b06d206a40d8864b0c022d845ea818d066605cc15540638076137c07a82a505b60b8405086910cce018c577813502da102c2088b8101e62e0a0b6caef00160da42e0816d0c0215f42a78b8101a2096407c895f06a225ca0b6caef001606a40d88b83031a05cc12c8896826b192c5ad40638076137c15280a10d12032c34d8063026a05b4122824d1e6a2bb20b6c729066609e40f182310986002600481e4826b00ec26f82a501421a24065869b0016033c09a824d06660794261825903c504d6325841108162d9c5b580f38a9e18042e0857c814329fc0054063854a137c01d800b040204d453f80cf054a0dbc00581e106c20dac34486910cce1b3407c838502de05b418b89b112ca0bac14181fd03f613143228503072e0284079806315061a0218bc3691391080600583690c96080457640f586d203d418b8aef055e25fc1998728862f0b1c4c240f581ea2bbc20a8b8708162e042a784111e6e2e0a07ac0f50e52102c20a84110c962dbc5b38f3916d508de2e0858481eb0abc7994057806e2c5c5918ac700ae03d411b8ae7163e0ac400583690c962c5414ec333053908de01b8b23158e015c07a8b1f16362c5c18b82b3046d0c5e1b48b1f006e2c5c5918ac700ae03d43258b150666002c14ec25912a508de7948b3e81eb2c5c11b8ae701ea2c6c16c8b3f053a2c7c09ac33300160da409a429d807a10242078b331672037c0a58f56846f0a9458f8b1b162e06a40d880e705c208dc0b5818d0b82180401c80cf0c962c542be83330a82153c0f28b330d52102c5ac4237963e08dc07a800b06d20ccc14e82ab84b2224a14ec3331636002c1b480ed04f2213c19088df04fb086c54b427984b2002a11bcb1f00160da43258b1504030ccc09ac25912bd03ee393857480af015c563405f86d625e202bcb170c962c5400582e706d20dac58f8333135500de5a2803716462b1c599805f00ae2cfc16b8ae70816192c07d40f786a2272202bc037158e015c07ac64b1629015e01b8b451666151402b8ac700be0a94591840901ea3d84573836906d60a8c06681350aea15cc31780390016187c0d88201153610ec22a83ed08b61bbc33480f901ee070c744825912b9080659984090a8a04d42ba80390c3e06c422c82010d960e0a100c5e50072199435380f907da05ac2378495167104d601c84090e4d03ee35c8b1481eb2d1426780f3162a2ccc20486b880bf2d141b4836b05363b8c14e801d0aa20da42678243162a2cfc5998b2315ce102c0058b1f059609644ab4057806e015c26d8b2280af00dc5a2836906d62c8c59f855105460a7416b80cd16662b9c2058039097a12fc00581e106d20dac2a8829d054a2c7c563864b162a015c33186e907da10ec54d8b2d00c219140218a9680af03e40b98703167100de5a2827f0016015c26f84dd15aa2f3c79f8bdb054a0b5416b85510c962e345d08afb16c2) (ReplayFast.packedGroup 6 0x24d41f88bfc96d73d5c74c8f911276247c495853116d63e2e7c589309f233d5c31a8e990c3a24ec3bc877b123e223c2968e7d01d63e3c4838479125d3e3e1a58af312593e360978f229f170f3449747718ee23ddc18c8aa49f132c046cf4f8785fa0bec095820a95e70a54579494b82ba252a7c2c60b0e123e0e39285ea9f03252c1a0816504813c467ab893b1cb314b42904923836a0322490c0eb1eb908d61b385cf0b1208d23bfc923079a24823bec77d0efe1362494c933125224aa05ac34b0169252e296861d06860d140f582910482008473e49298232181a354c5891e49172e268853681d3054c1a58e58805b072c24d858b02320d943198f1108f63a4438587070cde1acc792868702760bb478185cb01d200b40f2804300aa19643544925924a252c4944f7d807a042a7bdc15d05120d0a7bbc1e703d60bea788c3551e21241e0e18e910e161c243378675120e04ea788c47b0aca3c447484441893e18742928481088224dc7ba892d05123b227bacf250b9e0d4439d85ee8883127c22085cd0e331bfc38c4f7389ca140276ccad306a2054c76c4f6d8ad216a27abc5391e9f141c28f49058a6a24127a4c1530cf93d1e2b48cc69e8312d42d6870a9e730a441a14f35825e3cd41264efb86aa223a3bac0f100ee316a2d6c7310b5a157c77d47738eea1dcc26c4f3781de15a472a4f358ab60c02799cf2904993cbe01e810c9e5307ac1bc855b09b13c8e14682fc8b5b163408e861d0c421bdc35985ac9d1f0a3474b4607839603b474788e481eb1bcc07a45ad883e3b7c1f1827f0ab916a62d686070b513a2674489709e3b259413188ee9e2f2054132896a816302c40df4749838e1f621cbc6350ad211c41cb41958e7606543a4490d8ad215944864c3184260884618494b8ad2252a78ac6350aca12b4788c70b0e121cc439285a70c163972786c11913593b9649c8931125e24dc0e58e4d1dca2b8a77fce6508b13bd649f897104c623ea524ca490ad2266a773cadd1d833b045714ee388b206b42134edb8cf605e2744ce8912dd3b5e2b6898c8beb18bc2fa85ac9d9f003400b81d1012d3b2e4b5826311e926ee1e689ba9d873b3c7904ebd9096098c4284eb991f2098c4b74ea58626238a74cc84d0626247a1cbc397095924962b2856312493a262b189649ce320341e6880a983f122472345f5983e17d272acf5d0b4d2bbe189863515dd393631a84b49c9311d40e483130c6a388405c8e8c9c4303ac18986351c422cca71ece3d1c921fbc13187f09c931f8c71ece3d04de09a448e4e3d91ba09944704b2d825e0c0254fc4ab07b62a7a4d1c7311659233671e8dfa9143047420f4891919a224445048cd81d603b44d1489181de2332446ce4911222232724c0eb01da2492577c353039612d4384867501d62ccc577819b017205d242fc85f1a62327c15c8d069c7f04643198efd0ce21cd458a4e37885224d2710c19b0e71387623c8dfa9c2b328c701c1ad060137f608c82ec9bf7071c1a78e369be3115c22881631cc9307e392872e8a7718cc29d4c05890a115a5fec48f0c052f562458602977f21941338850975b162c18785aa974f18dc38684b4974b02ac7454b879dae04ea5c1c16902c20ffa09fc13f1c12169a58fc12f05fd2c1e01d81f28e3f09cc38f41978076065a38fcb1f1275065e7918abe82ff055476d8ee882fb20fc38f414182fa06540bf413d8282065c09e491981e21c4a483c19b02f10d663fe83090fe509ce1ac827304ce1fc2481c90712062462106c04b041908661128219183d20fe583883e96e3279450883cd13e5240e1e68902907f2dc447b42f580960bd2416c82d107e0f3441343eb8b160faa5b5c1cb16d50d661ac881696d7162c08c863516d52dc6131896c96d712d4385866f0d661cc4176813b0572169a5afc62f0aca169a5adc62f16b3162c08c8856969318d40e584b485eb0bd41064b45886610c41954b3f861224aa599ce8f09692cb62c585a69653037414f494d836a0302433ce910ba2219a4a5c925129a15944a54b1f923a09b43f74b178d0212d2448c0ef11212c562c585aa961b00c402a8e490d891c760ae83428a7714ec2d587310e391c7e586893a8e1b1c3438f853a961b2374135891c942f286450b856513152c1e133827111c12c0e48f8b01925a0d3449f435791f60d5c4424af78d0e1cb42d34af386820d0c03882408dd7079c37540a18a92028205bc49f016d2bbe0e58ebc852f135414b43eb8c5e0faa576c3d51dcd2b9e0e38f0c870b13944b9435d86d20e12019c03306b92b8e0528eb895bb055c752444188d2110221fc469087d12c624d84b095b318d42e14abf89be2afa4afc12b12bd0dbe091836e87eb165c1fa4ad386a23c42567c1d31de92b360e98eca958f02ac3a84ac5894a380a55fc03b07012aee3c887b906a21da255ac24f048e35aa552c76d04c61de254fc8fd07aa240206cc0d902252a760e88dfa95271394273862a951f154416a858085db162c1764a7f890e3ac24ddc3871dca0f024d5c15f08a925fe310861d0aba39f24b9c50709b1257e10182fe92af074405481be90bf217c15a82cd1b21217e67382b7196d214e4ab8853130a03ac42f485381e203b44294957908a226407788aa920b14cc26c48df8aa215f2467c1cf1d320224041811f029d1a1631a81cb1d86)))) (q (q (ReplayFast.packedGroup 6 0x1ab6189863506a603ac483847910150b4607581c30b4e395439a872f033619e4356817504a20b423a2c4791c590fae0e683ea8c0f18d430346818a1e08fa303c1cb08ea1a0407688e50c0e094c384819b0cea05da39ecf0b07c604546f04713823616241898f368df73d742d546f78c5e070c076856312fd1abe0e189208d03181c0cd86808d430a4438e402d805a38fa340c0ed0e25174672685890d010c4617686b50d621c3c338872d096204ec20985a6832b0a347c340b5832a13e405a41959eae24ea05ac195086602d20cac93d1272065405a8f4f062224ca2d6c0ff029d11060f38228862318d424d852f0a6214b430e85250c4224743bc877b12620d9c26c83111256162c2d683030882223c4a58105119e24b43f78aed095a0e3c38386871e4a174449f8c1f126d110631087790a5e14b43bd84d9062224ac48e8531126202941b3863508ea1df449681530e7a047422045ad8c421de4297852d0ef61364188892b0b1624741b38531126218d424d861d0c2e14942d6894b125a1a8449f85791956180c49b845b0e3224ba350c5630df516b631087790a5e14b43bd84d9062224ac31a888f11ca1c2c2d68441885e24d2188c31b1d1d06560ca8938859f0fc42ae4195923e0b3c05a8f4f126614bc298852d0c420c441818b3f1eee3a5c48e877b126209fc79484d9052a24b40ca8ac5126e24bc22e8add079a3b020cac92d0ad224fc58084730b9e39740ca8d8086230c4405a8f4f12660b3c2b4853112621104495858b125e0f341cb44ad839a0f5425a44418ef214bc296877b09b214c43108123063a0bf47948551052a3e24562839f160636ba188cf4f12660b3c2988441062224ac7c5858b072e24ba220c933062218d429785310a5a187448e87790ef624c426c8f8b088224bc2388397095a162438389350dc224a4571893688830c4477a84731e2a2bcc58042cf816a3d3c4998441059e247a2f7c4bf091d0b3e297852d0c3a18841678303167e3a5c7bb895f0ef6223c1b784d91f1e35f448c815312590b3e167888f0ad218d42f788e4859f14bc296861d0c42048c18e82fd1eee09fc44785690c6a03c4472870b0ef61abc26c8f8f059d110648f83110882223a2f7c70b134624aa220c5690c6a2dac47243118622237205ac0b5109908d631785631ee902d649e80b50dee3d5c30e85250c4208d41818313061e24ec495891d0ef21dec499891f0a623dec1b38e7d126224bc4968f23051a12840528117025e0bec49a81f70b12386c49f862f08fa110438c81c9126e1fbc2438f1a88830d9c317856308fa173c79287450e761a8433e85ef0672098211ac6f7016a3d3c11a852d1e36122c29042358dee02d47a785310882252c70d89331c7a149449f85630fde24c425082350df718bc48e892d12560d9c2e7858b15ed08d618c85630a4a24c449784a107a236d42be85511c3218bc48e8935046a24b2220c6f7016a386c48f8933124a24fc3f781c90c5e03bc7af8e36824f13242678536816b18743108f4f0a62110405a812706062d1c7bb891d0ef6223c4988e7d06ce02940e184a10af20a347918e190aba045c0d6893507c6328c785892d1e921bea093c4411e9e049c3b8888e8e33128456e85d10e311dc6298893301da3302093cf4f088202d4446888f0dee24cc31087711e3612140ec81c301da14bc30e86210ef61dcc73e83190af20a34743855d060204bc093488d9e9e14c4499888f01da2234660c1c3123a24c44958367014a128408c813b0cd61ac432782ed02a2054c13f8ca31259223671e83190c421dc449981c301da1dce30e86210ef639f42bc8f23051a045c097855d027624d41f18ec8816b223c446810f1d32110437b8f4f0a6214b405a832b0ee63c6c242839f19822c0e498892f072224da3b9c0b5065622340878e990fde330c05f8c14816b043c74c84410dee3d3c05a888d1e3612142968531073e18743bc877b1262247c49789371cfa0e447c78ccc816b22347a7891f0fde187429687790ef639f4298893109422bcc49680b5023638da220cf4f0a5e14b430e86210ee62c0c1818b47123a1de43bd888f126624fc1b38e7d0ac618bc791812f126a16242204b03911e38c430e8f4f0a5a14bc3b98b030c421dc40e1893f126618bc07685631ebe1dec49a8f8d1cf938c6447861d0dee3d3c296852f0ee638c40ec8ee516072c0c0768932960724fc499862f03862c0a772ce31038614bc310877106323bd4743862f1266158c3bd8e7d051a0c040768f5f025e24d2718c1c31c7a0c6449f862f126603b4581c56312fe24aa3bec52d0c3a0a447c047739d32043c4468585124a334c6638b0306562bcc3b98efb0ef925fe08c858b1ca91bde426893d0dee24e2222c39102ae1744718844507c609fc4bf4ec99c3e3c2a37bcf110dee3b247a7852f0a6214b430b8ee4824f049c1fd4ee5923a1de43bd8931125e13641e6857919563b927c9c1e305f93e4630e86170c053b2678886f71d323d5c49d87790ef6247c73e89330c6a072c2b480ef1ebe24d4494893708ba3a445b5c70b0e6216a2494c3f115891bde7888b6b0dee3dac4944bfd85223b22494c6351252223a37bcf570c421dc431a861d0c4224ec3bd888f1cfa15e4146855d07c624cc5fe88e506061c2c70c86f71e1624d25fec88f0c3a185c49986070236) (q (ReplayFast.packedGroup 6 0x9a05bc923174d026e18181c11cce026c18e842f0866205431a8801199a259c1ed83df0b1216ac39a8a2d11821c3c472409b8382399c04d822706061394292862105d20cac28380b70392388407a896702363834660813b0ce21cd41f5c5a90ad227ea07ac32b025e09347948662816f37e43108757070a3cd46ba409b860613940e082110c3a185c292862106420c641748df91cce141c29b80f503920fac21489670266328c28e89050af2180c24283fb153615741e3827f0522026c70689cd116202dc4db4e0d8b120724319853b017e38321f5c2e9039237e430e86170a4a20541f58635162e328c48285790c06116c748870b0e622c544db40f58a0e37e4174861d0c2e38dc2148ca30a3a24142bc8603090a03d271bc9a31bf2187430b8525102a0fac4928757120a15e4301845b1d221c2c3988b150ff938c637b8964934718cc40b43eb85d2205401689a307d500b617488170fb21ff4016881a9c5b02bc702804c9c43262c13689549c3b18bc50c4dfb92ce16242d587350e1e12d46f0c3db07be27926d7c7b104da1e026bec8110b12205c40587f307b20e5a0efc25903bd03d640b8633101e204440983e501e935d6408858902361abe40b86330fb21fcc35785aa9aaf259c4084ccd900221964918816902b219440a4b1787be2e9a4b3c96704da2812508c635039638342c480bf162d248e1ec880a90cb248c50842e990ca0ba43e7492384da25aa400c6351002073425a870b0e6216ac58a8922900318d440087350e1e1d2425a48018b562c542c48800998304c44294ca38026007c04849a384da268a540c00d1501314e30e86211dc502de1b280b682e7011c0b94bd588f63b0a5dfc579051a0b725b8c07112412d1e26684d30a6d0706314861d0c4e188470b81c0967f22bc4e5835114291df623189e08383141c27285371d06076474181c10156031447985250c421df421384cb078e2a6c1f88385167e2bde57b87b0967f1ec45d387ac961b36441578d30960734646c182b71b991df63be843895ef1eb41ec879695e7037c08644cb86ee132c577c0ab078d2bb64c589cd069622c255ac635142123161e788c4953f0e9c58640f58b1203d478549db989634bc3938d569347286445889b70dee27ea4a6c0a90099252e022893f805e389a49dc6b710c924d60178e2503d924a60258772924b071c0e58844924716244d946a9893e1aa2331c2270cc5248628782428183074404680c0825702a4095804c920f28644588351139923fe4af829691e7069449148cf90c6070c457477d8efa1dc65d28770919b139429b488d96e222344f883cf13c522361e983d913b5172e241846f1475132e26585ca8ee718a430e86270c2e1dca05bc153016d210e3148627101b019c03281be8fcf2a7c3f383cd0fc901e603c877d02f91fbe23c88fe8efb187431486270c42385a03cc0b509fa01e413947739cd6083a2d6c11f0b5a009a03cc079174a13f43b8c4e50edf141c29b4607820e041404b4397872e203a1f5c7f112e2256c1f58964895b060404b4079816a01e45df8079016a13f475e443f83463b32168c289194601ee0d682fc80f33d3c03c80b509fa3ae203cc0791cb201ec25681d10a5a14c405a82d104c6210c27e88ed1d9623ac1e6860a832b1ebc3cc83cd0f3901ee72c852f0a6202d4168826300f2188427e8aa51e3a2214476876f1cfa01ec765860706060c4c382819511c501ee07681c304c63c6c242845b11d623cc03d8155072205dc33986fd087e10a447846ad807a025c340c01d0219182e55a8d19049234022eac56919a512c67bb878a888b18bc23b8e9085a30b447ab896c85a325bc72c807905a22254222896b095b122c78d444592c225940e5853112c60f3472687070dfa1c2c3988471088a25541898f6c888b1e0c3c08e7d0a62258c30b894b0af225746558add12d10b460e18531016a1e043c1896312c239f403d844512d63c6c22d848512ca25a40768155072205dc33986fd15ba12cc4ae86050c161df44aa831306a615a4168444580f61e0c3c08e7d0a62258c0e183cd08f23934710870912aa19d43be8dfb12b9027e0d2894c80f302d403c87cf04ca214203cc079016a39641394079816a187429282730a623d1425885d512c61e043c18e7d013e3c5c31a84ad15da1c2433a844512aa1df44ae8961071e01e41c88969183e387444a44458c6a1494298896315da0e3c1ea861d15de225460f89690722258204fc7810f0639f42988963013e072430e86170d0225542bc896107a201e42228bd5112911163c087831cfa1df44ae83630af22584298896309421874292834f02a6259407681750ce61aec37086fd0c9e11141df811b12d20e3c4b3848507e21142340c6811c362252340c96100f20a940b5835301d602540878c528bab1fc4258c0b51e8a09cc30e861704ca1d5c3ac8e7d096220542ea87f30af21df44028681045a1ab45ea87d88d5b202c05a816b069e025403d8c6c8bab175470d87d88bab03ac1a9816b054a043c0b5880b012a01ec62944b1816a09943ab82730eb239f4298880d0c4218a431385d50c2e12c43f985790efa2014340822d0d5a1f64655880b1ce2204c1cf83911ae91ab60e58531101639c423c807b119a3932258c6ad0fb2203c18981cb0c6a15a438988111252204c22e8b6b0961) (ReplayFast.packedGroup 6 0x3db4407412f813600b40e08e6700f61f3c09e8815159a1fcc40d812f100a0d3440d88130aca202c23585f4825f00b40e08e6700f61f3c17487f3025e198c6fc861d02ba3bc41a181e9052a0e1209ec7f302ea0ba2097c81b0c3a162c5af872d0d62075c6fe407b838201e401682e91bf2399c04d825703d20ffc05b866300f620540e9813709162dc40c740b786322efc1c2407b8396126c4d18df90c3a185c29283650b1601ec1c285790d4232ac301812f101101ee0e580b6805b00b404d81c100f2185c7338df905d20cf403d825b1c42055408789fb100605e407589e500ee04f462b41798626205455a8e8d017e39220aac1c105d20cf403c809b005a37e412d8e21100603ac087826d12c2210c03b8c5680f70704174833d1cce00b404d807b1c4205543b785651006043c2c289fb0eea27920aace671c4209b43b788030aca043c2c28f5b0eea258203dc31900f605e43b78907100627340e08e67039218bc4b681550d7a19e40e2848313c907160a981c513c905e618c807b0392070473385250c6609b43b7880312ba3d6c24080ed02a60d4476c817904fe19cc70c86a91aad0cf60e08079013600b46fc825b05d21fcc3e7869f1cce268c38e87d91cce268c40a880f11ca15a45b5425b8c420c6412b8f7700f6141c121800f003a0fb41c2415582a6173c1b185250c422b4c19e827f04b6386417e8d57022e127c2c48856805b00b40e08e6705d2198c2d4815503920464187861d100627944fd807708fe03b409d866b0cda1ac433a8dfd1d8e09fc0a88153068627320aac80304da18cc0e48119061e187430b84b112c23d6c03b847f01da04ec4bf866d0abe19d43018ec7090a05544b444b1861e12c22d4c1c1005a399c4d1866305d20c3c35785a90fb21a7c08c830f06ca187430b880f01da04ec4bf866b0abe1ac43018f03090a09744338813093a193a357c1c10fe100b603c809b04ae07a428381c1042214942728e671bf2205417489250c6a1364331830f0b16046458a87350e5a1c3c33886b11c9a3bf409d8dfd017e039c13f802d0d5e1ff62bc82e08cc7198c3fe48b586960d3445a495b890e391a433c81302aa1f6239ec3d114b104f64218313017e072440180eb027a19ac33686f30cea219c25c842903461cf46ab486788b612140bb81551419210e13683dd12c120f61638ce68e3b203c389884287db0a341f6469f83861f622d2c10d05c114ee3968b5e896309b43b78e3110050ffe283851c87db043416d42619eb627ea0ebc27f05021c744024175839618d440d880b0aca111423b8f8507d904be22d88671079026e097809b0382188427e8df91cce0ffc710853b06120c4c174866312be0dbc0fb817503ae20520bace211cce01e46fc831305d2188418484b10cc6048c4ad880300ea149431a81cd12e225b46f0809d085e355c2c484b50e161c1c38487310d3e19d42d28261058a0afc50b822b02ea05440a98e61139925c6710831305d210bc6ab83df04da073431a8589096a1c2c39885a50ad2259229dc4fd07fe0704733853b12e210cc40a497189fa07346f085d1124710bc4b345d18c6a174229dc12f09fa0ffc71081c11cce37e404d82e90a76141c28e8e1b1032328c1c2880301d632ec64c82af059232cc2a88cc6903304cc7be453b89fa0ba471084e5102a28444b385070a6e206429281c9162e18d40e489b70b16046479b89fa87ff070427e8df9025e026c03c86210fe60ffc1ac87cf1eee257c0918e9703ae205c40a895b0a761f62408c42f102114ee3108f77070a071c03a8295101620141ec847906963aaa1ffc1c109fa399c1ff8433102a10bc6ab85890a4a205c491853a92b7021c7568e6887ff070427e8e67025e0ba41ff85070a3a386c2148d74908710a440843ff81360ffc27e84e50a0e14dc21c88199c321ade2998f3287ff070427e82e9013613941ff86b710290ffe27e8525039602dc40b41d78c42257c7bb81231d2e075c421814f007a0374756811281cb03941ff47cf8fe6206418987ce8cc7198c4db435986b22062097c09b025e08a40f381c109fa37e4272862112b63a3c1c2495b841e24a400680170eba0242458ce670c6a22c40e68967100616243b7847b1d221c2c39885a51d12158c13689fa916320442c4881b101e3c043ec475d820a39a2097c09b038213f46fc875d025d200e458826d112901ee30e8621051201ec1a1475d8c423ddc2838385177e1472097c1c1025e026c3ae476f943209b44b8475d89fa139435bc5070a3a386c5408685841e08a2097c09b0382188427e8df91cce0ba440a875d0d6e3ddc6f083850c423c8c146812f12ce162431a81cb0c3a188472686850e160f8c398855d0abe169235bc75d038213f41748e6701361dbc18786630d6d1dbe27e82e9102a37e427286211422259c11481e7041e24a402484270ede24141e383f115351d760e084fd1cce026c3ae86211eee070427e8df9070a18847918801825e10e23aec4fd05d220540e58525045202dc0fb8ad910051bde40c87cf061e1ff2331c26d12b5026e27e809a8b531ff440d880f0dee1f6207ac1a30971026e18181c11cce026c190842f0866205431a8d7d039a37ea04dc1c100f2026c6fc8087011e089c272852505d2141c28e85371c3620540e5843901ea36bc05b875c81eb0e147028e2d07ea))) (q (ReplayFast.packedGroup 6 0x9142f38b3b0f422eda2f3c50b048a179c50c8b350f430b243d04ab58a3e1484298863b0bae18ac155c597055528c6263851e8dbb1b9c36e4a2f8032043250ccba90bce2eca50bc49d0936122470d8a3a87d310241c18e1307cf127424f854507cd034650c8a17161e127424f8bdd00720ed41d983a715ca301c5f9850b0bce300c068840b07d21a9c365838309be2d02015c0bb005528b6032806b079128665ee8a19157e2d0250cc4a1093e1b1c3238ac117d201141c44a1797ba128424f8b4109be2b045f480450712191c36386c5076a0ecc1d38ae5180e2fcc01e818900d6088450b413589be04d2015c02b00a9285e0178097012209140598e26850b18dc1c340938a2e1362039c073050900460088092942337dc10749b98ac63b5a4dac5570aa618aa4d1c5970c56155c2134973880a348a4b8c4091a6525a651889930aca28ba4b3c54d0a9618aa4afc5d9068d107e076813b1c3e107a2c8c5910b1e13624aec51909b12516279809892372e5c56883b5171924361fb845891ef246c47b426184c2203a485c90d12151fce71087f29237238413687e292172634485856d1235250e091814e8ee7386c41d83d91045014605c82510ee601422dac4c70a1216d428048a99152271c1a889f4872b22141ca88fa928318dc3188a188d530624354469f83921a7a49ac633156924a62eb8c04924b16647914923861e37f2490c59f1e6924662f18bfc8d43177435049038bae307a1fac59f163d04a609483f491fb0ddc6ff48e58c020b8a467caa50f0123364a0894307a62512458c61d0c42109c0d68454912f0eb4645486788da11e4530404189be00ec0204865881a321242bcc67074e31923d0c03b0f412046481881107b2225a421c0ed07220f94670412b82560312386c6370e1a0e1a408c90107a623f2404c043126920160308b5490073aa410045a5802616923f8c40f0806313a275ca2d14560f4c50d412b8996146c09544cb825613e403c41c1823e39fa095c1c1025615ec7b9412b9e9e132c17182dd01ba02340458507021a2e9421b812b09d614da3b9ce2303d91cae10084df00763b12389c2211269132e0e0877309961c4c39585351c711cae3958f4e8eeb09ac3c0477389d61dc62e385008e9f32f4663840919891d16186892a8e77034420589b88e5b08047548abe8e5704ac046808b086e171c32fc2e3067a0b72095c4cb011a022c09582e305ba03740f58f131d160432095c771011a021404581c10c42169419681210cbe0a2c0958e9c8e3b10243a7471580621d3a389c127168e0e1235ec6bd082a102c6db46bd9b5210346d246af8d5e306460d840918391abe35784150816313a357cc47081a310a292c2170a491aa601e8af282db00440b646738a8a15d232fc2dd06020cb22d2c02303d616922d4c6270cbe16a4613465f843a088c67946279a86343c10b8c388beb14cc71a8aee8b5308546164525808600bc71281f28a1f00e420a874e81cb156c0724419883222ba0e0c4ff038112d67b5884c8963071c755441993960d3c49c43ed924a233a1f5c34f13890f8e009801f012d0e5e674840919b10dbe26f8196867b0374086433b86323ddc32f417982f20ecc1d48dba82f3371c1d38dbe82eb01d412b41739db617c204dc4e302e500b601684330a7a026a09ec3091369026e283802d038218847338df9102a18d419d809b063a0dbc0918e9712be3ddc102853702f20cf4710817512e637842a883970e2a200c0a9834b027a2d4c4f241759c4220540e68e6702ea1dba0e2c3af1b5505e6283809b005a18841b782050a6e0c747bb895f1d2e048c19d81c11cce20546fc8805067a05e43f9881b12e615440e283978c5218743138617039e39a430181030e56060c628433d838200b404d862106de081418e8f771bf2141c74784d881370cec0e0802d102a399c331833d013638846f08309039a18d425a87150e160a043598edf12450cf60e0833b1cce026c1ac880b0fe6198c2c5833d1029026e016809b00f20c841148773002e248412b433b838200b46fc862106760c7474b82951eee0e1219dc507119a01e404d802d038237e440a83970cc6399c19d8e21061207342838535025e378426c89230c6a3d021cbc1c1005a37e404d80790c3a1884190812f070a1a84148822905ba24a42bc854f084e22c219dc1c11cce198c2c5881506761fcc1ac880b067b21941cb433b838200b473386630b1637e404d80790c3a0c8409783850d420a443ec82dd101e157c73c425b8ede0d5440141758e2a0d342e7817504c1075e31486270a1e090c5b8806d037d066e176819b067507163ec834b02a624644074179838200b440287f3102a399c1a685cf02f21cec72e8473101d05e64028635093614947928589102104f60e6813c82eb158c2398d8082ab10a44f6413d80ee1d1209bce5b18ea02e461c412f83d2095a05bc81b06aa1fca03dc747049900b629e809b038201e40168e6705d201ec1ff8137039218846f08e4d0e161cc405b8e2106260fac18981c91bc2393438586f10c6a09b47ad89610ad203bc38984711666259c20c811707c6109a05bc6351bf2095c0f480b7175a198a03dc079005a026c0e0812f00f604de40a81d3026e122c0c78b7104ad01ee0e088170382202c0e08e6700f61f3c17487f307b2072c726870b0e62) (q (ReplayFast.packedGroup 6 0x1d441e5842309ae1f1c2c083dd02561d6a211c001084608bc2a7838e8847175c00081ad0846180422a440d800210b43a88f6487e7135c2be43e984660f221f3c53507950e7e24e849b085210b43a883cb12ee29d4135802d12290e3e1bb87a0800b058c0134001893a126c002800114150e261e283c70c4203d60da84268003000407a8389078a0f1c30e81af08b10e2607a8001078a000407a8aef06f2001424d853107120fc448287c70eb60f743df4389893e126c537849f09362bbc41a83dd14690dc62eb845885570f141e3861d1da506760b48e9e81eb0014068c49b094227c2002c4310852127424f8a0108520004068849f01ea00140ce40f58c7a03d2002c001000a0aac5e383b317dd0aae1d383a917ad001621480d1000a121400083c5046714c41ff419d946e28e42b18a2681eb121407a89288273314c1e240538bb6177c26c40078a620f22000c0070852000424d89e28003001c00080d10932126c02983b3076e2b5c0358a8915360a7409c8421089a385c47e80ab102904e65e8840507ce1ba43918b251746137420285e9059219ca029c001000e0ddc0688bd7076a2b7c2858a9b1c7604e454d850b01a2136c0008a8d000e0e3c24c8bff084211340298e17007a147c58584150bcd04e65468499093610241f387c30dde2ad43498255176e2cec5b6803b0465014e2858e3b15360ddc24d83f307e22b0403481e70f0a2db412c8b56800f00041bb80d1093a127c24d819d000e28d453387c507360e7452e8053055604e45858bd717fe0ed41fe844f01be2b7c034803d004e3bcc5b68b85093e126c28e895f13b20ccc5db42ab8936127c52e83b3076e11fc23e840515ae23445388bd100d23afc1fe8b63174627641998b7a800f127c4ef8431033a034424e849f000e190431e837107120aac5354389893e158c5044371893a127c52d82ab87361472003c49f13ee000425c81d31e3210cc218819d01a2127c02982ab106e234c1ee847f14e613f400342ab8972069424e849f0ac615a41b8887b055621fa1b8c377093a127c0158303062a0c3c3d28987140226cc478839b124a0cec2ce84d8833b000406884a1093a127c24d8a5114a6067452a8a4b0ac6295c31e82ab8bae180a0cec49f093612842188a52827310245eb4053882a104c5eb402b8c1e06640cf86090df5000601580d1085600140008ac709f213f409c849f093629744178a5f121210cc0298874827313f427c8005158e127c24d813912ea20d4134890e8273111c224845b093e12dc2198485090e10d41cf80070ac6244c43f8053809e0c541554007833a06640cf849f11a621f448880ed00ee05dc0278138800b128424f849b14a610c42428a4b14aa158c52b400181a210ac223838f0942127c1cd800117a22adc5f184db006201141c486d90c8e1a4c3638381076a2b6c0348a1916d208cc59a400181a210ac1cd844900560ddc24e8499093e15141b880010db21b5432d86a707ce0fbc204840d000a001c06680d715122aac57e8b7b017e014c02a813107d213cc54984b708710fa610881eb1556136428083e90b8e2d3c10e8b8e87d31404104820b086e0a347aa43719782112c55740018942127c1b883890976000402283e91555112e01884db07d110ae01580d10942127424f849b146629445338acd086229ac2b1856914da26942258a6907ba20cc055842a889700ac24f849d094229443a8806f074b142c1d244359072158c41b439f86ee128424c849f143a1ef45138a3911760e6c2b1856d146e26542c8843510d603b41cf8905079606ec315439f8332127c2ae827f05223b644e9402b81a2142c015839f074a01bc24e849b085210b43a88a61091e28ec2468a77079629d42b483dd0ee604ac4d342ab8c1e06640cf86091c1508be310842683fb0c3c70c89c2805710a40fe839d01a2142c0158449088e08bc20a840916122a2c1bb84990936112c56d83b50f7e0aac70b851d0bfe285c3158427024a043c0958e57156d112e0c4803d092e0244055842f021e10ae09583ca845f00ac24d8a2b076a08bc24d836914fa192c01b838d95062a144eb8333150d08be1bb850b09361f0c01580d114560ed40fe84db088e116c1c78499045e2b6c2f38ab4845f0ddc285802b089203441f386e90e46151424d87c30556136c24c8e170a3a17942ff856f152618ac2d1802d0a0107f6068850b0056112422383770942126424d83a31c7610ac00f83b514fa2b6c15584091c2e14742428a4c805710a401541dd801e1a02015c44701a2077401581fd085500ae0ee84471436142c1bb839d085a0344250849d093e2f445e08545081a2aac57e804507121b6436a865b0d4e0fbc06b8b7b03d60aac21381b51c0a0f2c01e8f7315ae084401541fd8a160ddc250849b1c761f0452c83dd10560aac04f842683bb286c224850b01a210bc2168a230896112422383770c12127c24d824d0ea206d421385970b3639d426c81dd03d61f243aa87670f0a1e3c1a385670ac2170c5b18bc10f2a07f41c6822f0da5288e54483770942126424d87c10556385a50dc447085210b424d80d10c1229942178877049a27042e1849f17a22f041f38b4b071910ae250849b143e12142158a1b144a158c5114acd893a127c52d4ac1920a0f141e5806b015e009a0b9c0ed02e51e8628584d88bcf) (ReplayFast.packedGroup 6 0x3de224fc289065d126622f847908e22322227c5070a1218aa226c119061e3bf2225c0a50a5626ea058c80d0161112668188e2888f137c7bf44359122212407888548857040417044278aee1362206c9a907b61fea1f4c35513a10f9e4b28269101d09d613a896d04d2205a1e1c0ab014e0e8a1cec54703c90e6e04381dc84e3010455f827110050e3626f8f4c800f02ac0034389838e118c1c3430d861a25e21bac59f1659017612c805c866f0adc16482cd19690c2e18582b5058e361a185ccd3055e32e2184c2a512150aae6e784151b7d05fe237817e80f701ec70c4285913222d4452427d83862d6a13cc4a71d7509de75a82a281d311fc074423383a20632118c365023219f2117c22f110621b41e78870845f19a4332422b84fa002a0fec1ad068507ee2cc82ff06020a3419741f58bba3ce207ac34d01e9071635e874e833f25a44dc8a4883371e643cb8026833306646908d2883330eac1da8d1e832f134c290417182e231c463a83a718e505c60b88da3075636820b8c3b50389059e475896104d6279203ec3f305b900d601a81f51e4e01f20aac51d019f131c280408189a6147203fc4d10a39017613c81fe80a307e44d6403386a22712004cba100123abc5b0815504922472004cba106d22c8c00481550a1a09541218ad500fe00cc15282c9055e3cfa019cb23006a00740058213048a07b434486910cce19840198b79019e01740b581dd02622aa4021805080bb2c8c01a836902aa3cac5e2805d032e0202067c36902aa3cac5e2805d06e6002c0f081a906d62bec6a88171019e19140fd88a280670da41b58aeb06ea066c5e78bdb00662bea03fc00902aa095456a824500162c8c109803517422e3415d81ed0d2219841b481551e562f1402e816700fe065e1d58bca8013002c5918213048a2e841b4800916c2143412a824315aa00d40cf8199171a0aec0cb419f83522bec6a881711129066600e819b03322de20cdc36906d60b4c14d419995aa002c1098035055e065e0f681670d1a1a8c13b400980162c8c109824506d20dac115825700ea00dc0318b7906660abc4ac895305ce2e3416c8bdb09ba151c0f786890d36032c004823082cf02f45e541558cae002a09cc139167904fe1ec894682732f6409f813902aa2fe209ccabd09be04e4110819682ab129425483a71c8a2fc209fcabd15c200d409c8221017213145f8805d027e055403f413f827e19520aac3ab17f104fe0228be68273093c5dc412587b20a1207ac3090502162c2e7853b0d621aec0cd40d18dfe1bd2061c1d1011a063a000c0c30002128424f815481870004068400582ce0012027c053071e115a000c001009e16ec07a80c30c7615f2061c001009e16ec09280c30bfa190a061c0c3009e000476e85fb1595030e117804f027204fc24e849b093e299c18186170c2a10bc061888101ca07f209fc139009e185c000855f0c1e12740cc819f0c12127c24d822f14ce10bc1e58881015604fc05f883a845f04e4027863d0b4603d42be80008273013c09c849d093e126c533863f14d504e6214804f0002127424d85bb14ed03d602786170c2a00042a780f501860fa207ac04f0c26185c000854f01ea11540d783ca824b013c30b83c50c8218f456540f5893e126c07a8a03096e013a07ac04f0002153c30b8615018703d41e5404f800208cc09c854f07120c2c027849d093629841ce80010272153c26b84d5055608cc185804f0abe0664304849b14560cdc3148531078608bc531824d02520694096812507ba270443b8831085a2994061830f1c863a744bf84971196132c07589a0866f152c2a884990936259c7158f2d071904e6119830b009e126c19b81390f8624141e2839b09b2166c20683e682730de41bb8138866f0c2c027849d09362982155c49d0616126c155804f14c10aae1558233066e06bc1e1840d0c36108422a4337866e18741e5433789320004119833707ce0c2c027849b0f860e3a19bc54f08aa06b40d8822f12cd0c2e2148233809e127c4fb404f809e0cdc000830b0c3a08cc25c81a307d23b8422a854f1cca008c48243e9893a127c500430b866e08cc25c81a7079508ce1198601000108ce24f8233009e2822119c337009e0fa41198acf093e22b2119c0010616168c2be854b0a9e15342a088df0b0a0a9424e8499093e08cc3158a8b150a035c1f786ef0d5607941a88a8687d31274027849f1466000418585a30afa152c2a68499084e14c431581bb15120fa454d83b514f9109e7b28000884715342a789aa873f05a42f1834286170c2c19bc04f093e126c501430b809e10c424f8a06809f0c2c0278429093a126c2168a76809f126c24e8337061610a4055883b085e00042af860f093a06640cf86090936220402789c3061e02fc09f404f8b46157c126854f01ca160470c8303063204fc027891486170cdc1cf840d08420e7c19b840d0b26186c0dd84990002259c0d7830b08a910360dd81b5093218ac213844d07890e7e3108337036a109c000854f06f202ac21485330a6a126c1cf8531093624143e383dd0eb50e7e3df84d8866f00042af860f0c1a0664304849b07ce0e7c214840d085e10b41e383cb06ee0e6c3df886d14860cdc12688b1137a116c187897f0b4e03b439788bf0e4a2b142f58a44881b10b42068429073e0f9c000849b078e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ee403e862f03421ed203ec7b9025e03d43d480b1046201f43c582810f0e055c24e807503d63ba43a087430cf202743b4817f0282070c073876306420b6a04ec12f0f020234040875703f20274190815f0ec502c6235879680fb07ac05882ed063201f2058c1eb03ce02c207ac1eb03ce03d43c5825f05da02c618f80b085db1e1c3dc878109ae079c0f487b50afe159413ecd4b04b235ba12fc1eb03ce1e2c18c80b100f903d60d080f484631e040f581e703d2357412c8d3c8343134c27d851c81eb1ee40f587b501ea1e1c03e87b901ea1e1c09783210ec606840e481c30eae02343b441a18f7218bc097807503421d5c04687971e121da20d0c12f0f7202cc0d08ca3010208c43cb400180022eba0d0c62f0b9e1d042f685630f3d000e0f48779025e1ee40ba878106ce000c3c88abb0b9e0d3404680810f0e1d5c0fc8797013a0c0c190832306321d8c3da878b02320724317858b03421ea411886b505de0bb412f8259066a2d640008b6484630724387844514fe1eb20d0c58b02320d9c24e815703422d6435a825f05dd000e3dc817504221e041b381eb03d20cc40b48341067e0de403f8a9b0f5217240a8878b0ed2127423783550f0e1254001825f04b209746af82e71ac60c84191876304fa1ed2001c1eb03ce07a46a98cf51a761414707869b0d1207bc0f684bd000634fa0fcc1eb05ba13ec1f941758f022a940ba87810eda1da4134812f011a1d5a0bac1f902ea054c3c8417583f205ac55d87b9067205d43a087910f5a173c318823082eb19e40fc816b15761ee419c88cf03d21eb40ba8ae686731e0455287b903f21e441c1833906fd0e0e0e184330ec50dfe3cb8f090c5e10c43da41f98f7207ac0f4833f02ba1da43c081eb03d20cfc0ae876d06f21e2c0fc81690ef21ea4237825702d21ea43c081e7153612546a9826904d61d5c3d880070f2e0e443cd437983d6079c0f48341067e186c70140d181a21c421bbc1e906da0dc6630824b19f10db6123825118d905fe0f4825700ea05fa1b1cdcf1a360adc6c2433980ea04ba03fc1eb03d201fa19bc08d025d08d615c8d0482d305a411a4317802a031474580a91d390c4600a83610112056a0e0c01503810bee2c581190cde1acc398813b1246169c0738f068513137c292406b80d63a5213dce1b0af909d6234848108ea29e2120c351131d08d60f581e90bc60d1a118c47b0be107f6651812e83cb09d447b41a388b2114c2eb8496833b136c1c1411d8b1a04720cdc6d1100906560e586350b16046418841878c36180a0bbc3630c66149c38c415f839208c208ec3e5114103ce1e6801a81d300b41e240d78a5603ca052c549014903561e985270e19034e1d78dc88187137c58340b18b2a0bea052c0d70666079434e8e0e80ff057419f402589be0dfa010c28905f60be430d81fc8037117c77340158162009400d8021002a029403f819a814b0ddc577407f81aa1ebc24d807f0f761e0c1b3837706f21e740ca852b014a030c3d5819d158a0c5c06987930ed6116c3d181510346071c257870b0e0e1c2437886e10c9e19d41e083bf01d21e240af87a70236107408e87650f1a1b5c0738177075e105a0afc379049a10bc25040c381aa06543ce87af016201fc3dd87830042134422f839115c63b9c37186e10f261bfc38381870ed63afc0ae82410186057c3d14187896618141c4415f86ee37441bc8de50876035403f87bb08120f94205848f1bd21e9c66f8a7b085a078a06ac0b100fe1eec012801506ee0de419b87990f5610cc21487a315de386c3b2810d0f4e1e74421876a816302c46fc40d386ee0de41b840b180fe1eec28d856680ff01fc3d984870162177c0ca40b1890e1ebc3cc807f0f6608d43b580b10ada1eac1bb85df1e1e1e72058c4870bca02c421d848c816308d43b587ab0f460ddc1bc827b0c3a121c3d7879907a21e0c3a983c50f3a02c406981cd018a1d62069c0a50a5611dc318849b06ce0db41bc838708961c1c38486e10d0e1c941df84e10bd60e4c2a1856b0d061bb40698dd7075e323a069c41b07de034c06a864e81631e0c11a876b06ee0de413d861d078a1e7405287a30c3e06743c9802109a2090c0af84a5090e1ebc3cc84770c62126c1e88367003601d40c3818909aa02343ac80b1039a045c1c38e110e0e1c2432786df06720eec6bb840b1961135626885e50a4101fe2f2853900fd121e2f2807f046a1dac3d18799090e1eac2f284d506ee0de42ef879d072210a421887a70f6e15f41f285631bd512863c681190ec90f461bb83790b9e15ba11ac5310b2614c42f2807f0bbe1e741e887a306f20ddc0ce87930f0614ac25087990906165c11a45318bca01fc1bb85310f5e071c318879909061e0c1bb83790f3a06541c387070e121b843928ae30f5606742bb879287a31eac3cc848302d617943c183910e9a1c043728ae307a20f3c3ac87b3092a3c6a2efc3770a610cde242831686170cdc18545cd82320d9433f8eea862f0ddc1bc83168b2f0de42c585890f1a09343d34487890e15b22c9c4310f6d15de1a88f208adf1e4c2e6819d0f5514c629883c48adb057c77045678eb21dec132878282b30564080818c8ac336d469882bb1b9914ee29d82c9061514ee29d8ca50566325a29dc2b10596342a299c5ff0bf218aa265c96104d2202a263c18b02ba) (q (ReplayFast.packedGroup 6 0x1a3c38d838d09be1294251833b027212342f284a901f610540de81311cde168c27f84f90ae220442a08e6d17e906f60f180c30d2219640178f5317ca197457f41b9894a128c19d8139091a17940d981ab0176088c01781e3094e2f7c19c84dd03e61a4434786590e3615c42d1843902623d4c5e140fb8a8a03ea0d9c33b0a2604e205dc0bb0366168c0f18b270b7a2d0c1c4850e836702ec2d18a9903c60aa42de8b43164e0e24204871481772a640d58303067604e40dc84a3094a2cac02281b315d20aa47378131164e2cc405d8b430c023cec3ae8490817700c40f1833b0272128c252840909b6067405d86cb15921c6c0c487030ce506ce0d5830310dd06ae0de81ab067604e42e386c3036502ee05d83b50e6d080655683bf152a09bc54c81e3154e09c4348824f040109c601d86cd1e0909be20a840b158615cc55c41bd835606f45988bcd09be171c3618b050c92078c39d8bf50ae613d45fd82a716fd06f60de869715662cbc0f18be1008a02fc389824f175506f60de8aad164e2f0c02281e3017e1ccc38941bd83c60e9c0de8a991562137c01d83bd0702010436786c90d261b9c100827104de0f820dec1bd017e0e9c2548373103a2caa1b9c3a703c6088402042a9966e197457441ab85522a8c58e8b9101ce06ac5cf841503c608841c642a9963a2a8c01784a3094e0aa421c813117222e541b982211ea50dce0f186530d16088406142a995ea19745cd802f03c6168c2de8b9f1722151438e41e195862ae42048aac80bb0dcc0f0806100b90a9e26d83ba83c70a9c0f183910b7e0aa45478b1885530a9c0f185bf07220a941548a8f058e213c57842a7854e2d0c5de82c71622078c0a585c71cdd0a9e0f184a3094e0a9c59082cd15f2171c76842a785920b2c0f182a70946129c1c185c70871078e15381e3173e2e2c1648b1c83c706ac153839103c62dca1c8c2a507220abc15382b316860f4458e4391854e0a941c882b917162ef41e8c33b1ea204e21e0c2e901de09821c8c27f07820e4459043c195f20a9c4278b8a877f0cec3948138855316042a88b7683c716f40f142a785520c0c0dc86230b7a06ac7c982a685530aa45a182bf16410aa616182bb17790a9e18186db05522c641538b2087770ae46564393843621ca1c8c391177a0abc5c440a38b8e028a1c8c2b705922dda1c4c5450a8e2cdc27a8b18835706e40d585bd029e39ba1c2c14b0b8e0cba1c1c6b915d10cee19d8383070a11744ee438586761294514833b094a11744f043838946278a1bfc3791186118445e437988c611ec51f43778efa22f422e88b8869b133c28f433b898a0cec1d483ad17990cee5e483b317d908f6006823c867315142a38bd309ea2df219bc4851e310cd62c688a0864b3a1c767820a81f7137c01d840901f50c7e0f581e70eee39ec3af42ef86ea0caa176c1cf1ce6062a11ac2351a390b6e0578026835b073c0d6818b052f020c044811e8283023c04381408503019c25640d181a2047200ac015084d013e00a804e84fb00544ae4053802a014a002c0150009056e00a815a84cb00544a2425f802a1642118c0151d41024e00a80928457005419d41fd802a16b20fcc015120907be00a838483d3005478941a1802a3ab20cbc0150bc105fe00a8e9c82f700547424175802a1baa0b4c0150d49055e00a8e508133005404c4121802a048208fc015023d050600a8e04804f00540134135802a136207ac1c701e904be01d8134813b135c04e401f89ae007a092c4430455042e0b1890c81eb18c45ea40b18bea394a04ec59911fd008e29a86b6803f166414b401b88fe219a009c0af0099000e01180130006006c70d8af70f5a1e5c56383cd0f35006e04e8023002607ac0f480031942007c2698e1b02ae2b1c1d189030f221e043cb87ad0f36006c3d4409d80460cdc009407f81560f22011c75700461e0409782650ef101f65a4830f05f61c2a011c7810eae09b43d840138ed203d40fe8003021618f40f581e919423c643008013028205a416e4013800603d4085863d1e32180409282450bca008c009823100fe02c426e809d0a8e07bc347871b0aea10cc08685a500fa03b43b04125824a03d20b4c1eb05c2052c2d2415f899a10c428040f581ea1de20abc4d30a3d03d600183e303d607a465080f50f2105063c8834b0f0d042e08587810f5a1ec40ab85290f2e05041ec870c821704bc0854157838e1da20a0c76908f21e5a092c125025f146c001410b82161de4124824700fd04963ba87b082171eb40a0800303d607a4085812f00ea146c3b487b10f2e054c0e3863708f20f6409287390e12039c33a817b069635e43c3860105c1042e0858778828307ac0f4800319421e42085c1eb03d2000c650879103d21da41a78cf9048a0f8c1b640f5869e0dda001c003048a065a03fc78103ce07a403f40b18f02079c0f4827c813b08c43c081e703d20adc03fccf904b233c203ec78103ce07a46578259194d000e0ba81eb03d21ee43bc800300fa1e440b4833f06f201fc3d481510f161da424e80b1013a03d419083230ec61ed40e1862f02fd03d63b487810046079c009878705da0c943b1810b038603ac2e6825d194d02763dc812f00fa1e440b487a9016201fc3b481eb03d20d042e48075013a0684176409d83d60b6c16e80e70abe050433d85f280fb) (ReplayFast.packedGroup 6 0xe02248c00701690876138858081af054c06b42178202042401342158016085c10e8215152d121e3a2893c842f002c550821716350c5649e8315109908260fb8209037b002c0de434f93920d3c455447b9bb2374c643446f865e0bcc2be82e0871733e468c8d150716345a235cc3d188230fc1c58c328623000c188818c88bb0d3c44c43f788ee11721dbc027053a042a00ec01d053906660cc83f718c50ece47683cd11e90ea61db83a907663202234c377147628ac23488be86ef12641bb446388c61184480446388c6221c238888888c711d43f74461922a11b4445445f84e215f222ec48311150fde0cc8856861b0fdc08a4305860a0c321f0c45d11ad0ef617f849f06010e2e1de83e10dba2012143c3a700c3141403083bd050e0e2a1b9c36b026a0a640f08f86861b0dcc186898c88af1d7404b444f89ce1682226c1d503fa39fa225c27103c20b821f1c51501320f42162c85b058a2d420ffc1ff07c60b0c673444585320bf2221c2991d2d10ee0a5832a836f0a64180414f835206dc0a7443584de08a2213c221043633d21a3c1f31c7106ae0cb81ab05e60d1a20ec1e91d150b7e0f082de882f18cc2d5441184e215fa137c4e904dd07f608381fc86bf010428f4281807a0a020d5c369027206ac1af440b874e323204bc2a9012d1006448843510f10f4614c8138875b05b47be4393942a27a44fa8f0f141d0dc6208838286db0e0c20a8c4c86bf177409a427984f2166c09a413d827a284a167c053059d0d5e205841519290b3662a8c5b08123162162c30f13590a662ce85990269073e6a783db1059062e0e7818a8513050c0a480c284e704040f442679b2a365c1d38d9884c728344e689b701a22812129c3f508710946020835d0a41092e2d0835c849331f405e80b9188108fe0fb800b03c20bdc0208134808705e40218dbc83ff0f8c64f41e39b3e0b3465d404382f2010a0cdc299026905ee1e88dcc8087372c1d68dc4806317ec138402f80060d5a003c1e3006223cc06284ef09f213f4017817b000601a4305804303fe001c0cd41ff9eb2142c5d2813503f60cb2021c1e300620314034860b09fa392c024824a806300bc41f823f00d200c4124860b19f601a41228e3319fe0e9c4f2826712c100c601781e3047e01a4122817b044e08440598c2519e233e412c8d191a26010c01880550ca2196c34a86cf03fe12ec36283a71c66345a11fc427047d093e71e84fd0e3d092e034802f107e1d447ac819b8336091c1248cfd077a33fa123cd17077a345211fc3710492094c62e419b84c623b2017c17b033608fc108822709fa09cc0598069048e093c122860b186634e4017804300aa196c3678d65157e0e9c7198d68847f066c1228e3d107e13e475c806909de13e40598247049e09143058c33064a34e46b28221005e010c02a865b0d9e137c1448393157e0a942b483b31ade3cec6b6419b849e09141b68a470a1a01c411f80c51c7a066c38f422d824e07ba0cdc53d083905ee0bd819a837f01a406241ad858a34720cdc245045a06fc27f807904a206b461280b319f2092c63084011a32345472980451eb2345c1de8d130062015432883a7033506fe0df822c84a306b4123822d080213f427f82731866091403c836d0c16359426f80b31ca6359c7ac8045153e35a2116c251035a33e420b883f0802000c277843f11c208b44738357832e0d12128c1ad0802091c1b6860b082e20fc5638d671eb223b41de8d68835b06b427f81ad03c60924127817b04a6317427e824500f2340467e8e531eb233fc1de896304ce27ca0d6c83f09f2093c124817b03c60944610843f044a06b44428357069e398447341e3882e06fe27e827282f7000c1228eaf0a1a08fc213817b06be176412f81b282f70914213850d047e291c038824500f2000c1af863b03c606fc273817a884f0914175441d800613c429f81bf0269105e1228e3c84a30944127824904a633dc0348c5e835b06b420b80031d72074406280890106048417c80c903d2037414589431d4a3af220dc0dd004d105e0e884e91d0d06b600183730e0a04140d68e688803094410f822518490946686824704a235840348c6e87e70fcc20087cd01e21f2a200c0ed01de1f5a1f9c7d30fee03ac3ee43ef84be04ac0b440c7835206ec06343e385820b14698426384c6258a1e8c2cd199d0a7e0f0829e877f014c22b420184023bda1ddc1a71d4d0e5e25f80e4846b0c2c11a8c9a8723012c02480c2827f0f3c09f438d803a04420c0c0d90302030a1c4cbbb056e2dd21c1c383071233ac2078cd68713100c2028cda87070e5c67643818c6a2eb4704844c86ff0e8c1d0851108a90dce18288e280830104227435d808214ca19dc0410b6509de0208276867301044d142a980822032153c041136909c6020896684df01045084223808216d206cc04101b10806020895683e7010454941e380820d720f0c0411d6906fe0208eb6837b01047354175808205d20b4c04102d106e602085b88367010470b41ab808238ba09cc0410c55030e02081be81773be41bf4041818604e405d81ab043e030c55681b30176078c020838d075e07842008ab28273080454840c3836606ac05d8223005e078c0dc80c30d22196409c81bd02623d4c5f541bd894612a473784ff09f220445fd413983c606ac05d82230186))) (q (ReplayFast.packedGroup 6 0x14f400184a901260aa40f0827105ba1122254c4fd062d129e0c48e94816f02dc3ec44a58032081a203c8a3108a0c3c45942a9803206ec10a8b970ea209e211dc40708bd08c60478087046102461548090805f000c0fa802f047604d2251c10102e9125661b821b1a8108660c48094841706ac105821885ff0a6417f4325864a36ca1c8c2c91b3107e60fc807e85430e4472541e383c63432061c0c305410f861ee83d90ff10ac616382b11a0d0ee60fc83c484eb09d423983e0862b0c544c240f7915603dc4ff42b59b060ad466743b1859220f20bdc17b1a310d161ee873c848f091c1a283b907610d0e25b8343092912866ec872d1a5d006e00d88ca893f0f3c526449d93da27bc4d780d1138d0a1e1ec83cf133903c63968d2d081234c2030c0f10e5a36e46dd8d4500c23592078cd1519f2344c67882871a2d03be07880ef108d08d629d8234875736ec6de83ab18f50ee61dc889688270f6459f417d879a2522070c01902f9030e07080c287af0064291438380321074291434380a604e2128c2510706104c1a1426b91c6262c1358954824f049c13843d587aa0f5a24dccf306de353224ccf4b0a390ec664183b11ba10f566a7882707aa28821e9c99113320f4c4cb42b385660b2468341b593520f344cf4169800605a20d3c3c7078a069c0da81d68917033c28f448786d61654020447b93321fd41ef899688df18e430143d186d60f42235c48f068a126400d88ae88c3146414c841c87d311c41f4441f9bae10146ed441d82560d72203c36907290f5e4128a1f07ae29021cfc073073e3caa1fbc4c90a010f9e2d885bb0767010428e43a982560ffa1c9c2570a1a14721c5c8c1116e0f4c45f435f8bf60d7a1bac37508710de614c8230832b0c3c0ca411b8386046a116c53d04590dc623c8378838f071c3a5436d8aa2130219bc63d066d04be003812e8217176c08543678a2a000c09a41bd83ee06f208dc11b083d088e28382228637001c4974317803238f213cc7e711e901464b0805111d503d64cd897d132e03d444d425993ce27a42b189dc840f132c47541ff858e0b24663419b82c2066a091c3e711dd03ce0ff8f1e80d3368c66184151b690066034851b003207647498f1b00d213bc56380c5011a12540348019018a022c479861103b2000c0498053040d038e16482b31a11006627c80e301e6048c034827909fa000c18b80190a2e0a64725830081e709e403480c504aa10fc19f808509fa038c04580030242145c14c8ac7053a0d5419783030a36023403a836b016614e429e853f036613bc24b80530126112c19c80e706362cfc12c8ef911520e4c0798f0f0cee280218dc31b00860e2a06bca15142618bc06b431b91d60c6c47d4355888a079c17c40d787da218c501896b1426272c4f888af142a162408d836701ad0d161238de719220ebc6ec42478752091a1a1c40706e2377a18dc3f711ea0ecc47384b111090c564ff8355115509e6071806903d60dac29e853f03c20c52060cf79014e0302118cf77046103ce430885910c62144079885c81c713f413c80e28337000c0cd834481c713e403480c50116021418d800308c20d0a061c0e301850d0e20e8069018a0954731808d06362b1c7ac88eb068612fc24b836d1b5a369c1d38db2883b0314034800309f2022c042831b083a11863828305062e047c07f8e7e883b0c6c73181aa8687099c1ca8b3f068616a2205c9e70aca27a21f4cdd919ca10546f743e38672024a1b6c0bb08c10d0e1e688a8864b31dc1d58dac863f22bc4c4834b13950c6e27e8069018a000c03a85c70a7a14fc051832905ca0c562778092851f0a3c19f430b83ba3de206bc5cf01ad0b96031844a833708ec0cd8342848309044bd4281916a0fa213cc51b00d101c6038824284b32714453835113d10946626836d1bba0e0a123c47b1ba6102a10fc47113fd081e39083b68137096404d41fb9f1624e2098c279027101a627e8068816b0d4407a40799a0e34b46948d01014a3462034c069000e2372034c21100f207540348215026213a405a894303f60a041b041fb83aa07ea098c06900f2085427c8131000e06ac24382e5063e07540628e8b077623cc74982a9007a106c17c41ab8416308c10d8cee816b079c03c8211040e003400c841c80d3001c05a843f09de01e40ea8433018a084410f831b06d613e474180070a7e01a47ac88cf126206ac1f184110a4201041798385048e217c48f424784a22c041858246843f13e4108832909de01e40ea80c5024a23cc154853f0a7a13e4303842f043e06cc02085210006026210fc1250896113a105c2130442087c61541fb8722082a03cc315042201e4062846b0a5e0c9403c84f9062a23cc0fd846b8c760dac277800307c50c5618a80c511e614bc27c807904220c940fdc52f0a5a1884108830103f607ac09a438b871608842354427884e30bc1098c28862b001c27c8315018a01e41b5843f042214fc29088690a160104284859f09163c6c22f846f02da3bfc24a446f8b3e2b3c0c483f908de126a245c0790a7e0dac29080410b3e13e421c4381839617420efcd6b1b8a352468c8dcd03be333a128c77f124d01e627c807904221c1400383811e3619042148611018a094422785530a9621a424586ad065a126e0e28932870313e4003884d125624f449c8ad90436) (q (ReplayFast.packedGroup 6 0x8e40a8e671aae0e04174400583ca13fc1138211000a17640018519048a13dc13e800f004609541b68e61068212fc0d781651e520e9474a83c7091e006c0e7825107b5008e28c8003000a13dc13e85d90336095c11c8003044e003c1b48e67005a198c01880230fe60cac0a58145007e05ec0138013039d008e49a8815064207d448c83ed05d206bc039807d0792073a007c299052a3852002c1e5001e0c740e282a5000a206427f8227004602e4547828481730a9411a87470809008e001851905320dac27f860106ba08d40bd81cf004610e2002c00f038a095c18e81db054a000c27b827d044e1464087803f022600141408f2b00e20efc0bc801b13ba03bc6684005854a043c00180b902f6006c2a780048227095c001851905320dac300835d046a0bc40eb400f89fe0714152800309ee09f40078075026637cc14d8063046a042e0168030801f095c00781cf1e56069a007c1c509fe003c00184f704fa0844122810b02f62a3c2a782b1193a0ad416382af196d042e27f82a50875003e12b82a5000613dc13e85190c02123c7958f79068a042c0078193022608d20e2c1c506321fca0e2c7f3000613dc13e81c504aa04cc2bc83211e5e1ff42aa82cd04360982166c07502663cbc03184ff07f5071612b800309ee09f42bc832109fe09141ab8f91030e10e40e287fd15d63cac128824713b9071600182d303ba0b3c1cf81c500360f14166435784ae000c27b827d064213fc28c848f08720fc41a2cf2b00e2068a158c34505620d9a05ccce501720fca1a8c35106ad096e0e5807c8173324405c8c4a829f1abc05c814e81a7034c6e040b7821e1fcc05b83c104c2175473340b78fe6096c05b440d874e345a126c61104991016128826087f700b41ae43f9883a17fc12443eb85a60f86170814b05d90c26159837306110f7e2fb85fb0af206f21eac1f70016128a1bbc2350fe50c5e195802d07a10c56128898485b717ec093858080370ddc18b801a849b0e6c20e85b70659035e21c8285049a0caa05dc0bb01ad073e1ea81cf05b50bbe18a8241067e0942154c27d01321572142c2ef08710a0618f8aed07b20f7a037c06f05390446154811102420374180426784ce349a120c24105020a12120c24105090d1666a8447193d0b6e1a2882b079e20b2144c413120d02b605682da81eb0a2407a404980920f2a1b6cca11cc205841b643df863e2bb41ef880a87b737642238d2e830f18540c343b5897210e200ec3f91cca00746f841bd837a09f21c6c4970506062e0a5818a81a7034c63f425384a62c0a154c00f07190936154824c8763275451b8a3d01a226fa1d7c7ff100e208c068882084f30dd403c844704f10e6e1b58460814b377c6ea8d8b014a35ca133c26718d10e5e0f9850086f3026430143679b7a111c68c419f833e0d9a002c5d71c8204542288121000a004c14e43759a321cac6de43679a3a0dbc6e0429f86ce0a7c4b98d2686e711f423f846511ad0d9e69b89711a490d8e3f88c43080a311a1abc9a1113a11e44c9401b86ee006c234433f897e039419f435186a211c423a889a86a3227c23f8996867f0d0419f855717050aae1558cd0862f11a4232847f11a90c266f68def08123762176c37506590b7e46d846711a900360068a2e859b0f5425042b3894203c420f421b85a6086c12842a981ca12fc3a340e381c60d8a14fc40f080634d2144c99b11360d444be427b9b7a09e66b88d891ba202946eb4267875e34aa129c2b31619038e0718d37055e364a124c61b0c421894098421b872e2baa10ac21508f507161d2846a82f707140bd421587c210320e2c3b11a620b2c64f41a1834239a20d5c95512de0c4c428402f80a61162008c011086e00ba0c2c1ab05d9053e166835710ca322209ec3eb114d026e28d831680db04f44c4406b826637ca033c06d0511019612480bd017e3032017c0110032082c114802f038a019c1828065026e026c3f287eb0fbe14f429f851b08221fb42b2818480cf000c740859909ce024a032c1c5005e08a410580110032000c0a7803d0a7a14fc28d8517040e238c032808701fa0de42c283091a062e7414f406580323a54035806700ca099c1ca83690511053e00881c5005e08a410580190006053c0d5813311c614f429f851b0a2e104411a829f012b0a64740402f8452082c0088095020a071428d802f003210cc24b88eb0fc6221447a807708f20f6c648402f803207140088095020a08a4105806b1d2a019c29e8a2d0032000c28d843309de125c13c83bf005e118c1ca8dca812b00440a781c50a7e14f400184ef012a024a0e2c229062d025604a82de8357023c043811f1cd106166da8c79076a36a2008c4fd09f2094c00887050a7a190400c800309de0dcc28b8e3c802313e400c80110435026e09b821512361f9204ac53d04e20d9c22f401189de094c29e86410032000c29c81ab085209ec008824501260954091809b03c20a9c16e81850389004600c8095002229fc75883fb03120714091427b8a7a190429c827b048a146c12a845f0137002c5508b5d1ede026c5c9427b8032025470d886904f506161cd84a7021e061425c425389f2094a096c12d0025094e27e82a904a61c1210dc137040e1f8c24a821b076a189a10dcc0b043631aa224c7e90faa1fb405a87e0855313f40d584ef0a7e) (ReplayFast.packedGroup 6 0x4219810f015a01de3e780771cce0c4c1744077931609b40d54073886610a405d82a5000218f42f282e305ba037479783fd0ba6095c301848500e601dc09b8171103e1ffc41187db0fa220a4047882080ef0b1437b84071276066403b83dd191e324c07d8c82817710cc058c001060e043c056c7f3014b399c13083c11e8d023e1f2858b0235021e2e580e880fb04a40868d7f067206c40d4818e80830dac179804080f33bc42f7406184c20ba440a81950cc501760c382a8808f12dc321402b815a0f2a00ec24700e6095a007c63d1e3100163b7881a8003091400080050b8e003c059851d1ec62b2c04081550a1a07e41088227018a10fc3088f65011a3acc00e82411daa067c0ef8079074e01741bd8d471a2e1c9c61f401d8a3a143475985c71eca10a40aa82270a1202041ff8acb1ec63da41528319089e0d0c00e83bf0056011c07b806106e9011e152821b053e011c396806104b20292015c043120e03dc18483730055003e0028001001e074c2e3851d08660554113850d0a123d8c0018ef104ae021c047807d168a0dac09080b1097218540888301031a06bc06140b18b8e2d147b28189022602c203ec51d0a1214347788acb12b6074c2e38f65085210cc0aa8f6306060c6422780b102b20a8c17080e71cce098417486631aae162c08c807d0e6a1be4338811d0276072440940b180ea12dc0c480630765003e2e3851d1eca05541ff850d1ec63da421484330b8e095c099800f007e02dc73280030b8e0c642278343080901f658a84171c3901e66898dc11876351426e80bf0e4d0176223840c807f00f408683211be500160008e1b000900a6088832a800b0004002815f0c7a00a40ec8433086212e4126832e805300140f2400f80ea01f40774005844e0844000863d0a32179412284f7000a0954001827d0132003c05981d9010a022c0588e83053a0cdc3088f19019210a4093822d08b607a40f082a707a203345a282a5005200fc4ee89fb079e27aa014c029135a27144ef80d113c1011e078827a805300a4131802b879e1272014c07904f60df426f802901f631243938d548053011c6ac400f800210cc00284f700060264000863d0a3209f400784ff062d003e09984ff0c7a0c840778f2f005a112a002c0c5000210cc27f82270002001419580030c7a146427b809907a209f412b800f1e56069c116400589ee000c04c827d09fe089c10880010c7a17941228303054a15e418c82570c0612140398429000a0cc40fa8291033605443fe810d01ce00a405d885b0d3e202c733866300ba00ac1b2811909362e1c12e8960817706640f682e90cc6355c347869f02321afc09d835b0cd6034c1d586f301f60cd2002c4f7000609f42bc8099000218f4301842904ae1214039845b063213fc1138211000a216c05d82e10ab627740a783ae81771a7c001827d0af20c0c07382d30a06277415483b10b0e279420b87350ce23c3409d400584ae069c15282450332001418582e10ab632a40a788090d5d008e05f80bd181d00164d889fd0b1627244fd89f902ee27aa000c0051ed21dc40008005004613fc18e86430c2204b2000c0051ed21dc400280c100462b2c7b1800303f214747b4808d04aa13fc32180d706563d2c1b580410b3e0bcc06d8241087e000424b83bf008602ec07180f481af001427f8643042203040118acb1ec6000c0fc851d0a12023412282a5063210fc308804101ae3a6c2498f650842006c44680b986120f6a011c023018200142e380750c86055418e814b0261008e002851d0172008c2e284ff090e0c9a011c0b9000a0c0c321832b06d60ecc2cf80228173171c0028acb1ec6000c0aa83190772073c05c413180c604b621780d682270bcc1bb40ef80ea3cbc03140e9948a11b453c405d817e02f4604836f181d008e0018f6315960ee401140479af6378c6f4804709c6017206bcf63089e0eca060c005072502e640a894101dd004e6188266800b0014009804d811a0312009c04d000a02cc12280130172171c6ad8f73087e18447298f591c52006c06085f70bf60d1a060c4271022393c4ed40b98bfe17e4002804d0b8e18441cb404d800a013400980b184aa10fc730404d800a013404680c080fb052c031404d844e001428c824509fe13dc009800304fa013421f88f30c2225340bf8129061a02c429b8031042210e400d8321029601f444683da80fb0aac1288aed063e156c11a807d07a6128203ec28707d1013627b8013000609f404c8227000a022c04284ff11e625340bf8129091e10e45d283b6807f0784153825304f1004e0628005800a004c2ec8ef104aa00fc2e38a7b06d2356c2808f7307ee139c1ae8e5f032235fc0a383bd1c0100fe00980050006089c2ec8ef104aa057428c84ff09ee09f4350800f03160caa009c01303c9009e2e3838505b20faa009c005044e13fc01f807504aa021c047802701ae052c0a6814500c6004c0e782db02f61fca009c0030026056c0c68489074a03a2011c1cf0045009e002808f010e000c27b827d013213fc113851906420c6403e80270172073c1168439028201340dd81310c5a03be40a8e6705d2096c33140b9825a10e203ec579052610aa01fc519000a000c27b827d09fe089c18182571e56069c0e78071031600fc1958921004500fe18c88151cce0ba4331893504b5)))) (q (q (ReplayFast.packedGroup 6 0x3cf406c8e0702c6116406783c2803f10dc219805b048a075400c82111d063a8c7458e93087e23cc05380e708820eec2268e07112613dc03781a3086a123c00d801f0b0209f4681807d0171021e022808681cf016c055c0190001016e21b80e1018a075402d8441019223cc05380a9077611340b7405b818a01d40ea801902960c741908063019210cc217800700b602ac00c80d180ca05ec48f40c38d822e7204cc003013211ba060c8c511b102c617c82fd09da3a1a057c92d0696223a04ac4db0c99016e24c834d00b5024e0588066810f137449f407d87a60a1c0da40718a460d34175807680cb233409f817d129d0186496893115ba24da02dca310b420d7a00ac01500261c7a00ac4fd002901662858b130745012e0038932805f0dfc2294023846a005e003891e802b38f4009c015086e000c0098023002a012c02d85190a361804017822900b201ac27b81f7041e002c16d80af002e15441cf83a504ae108c540405b8bf617dc28c8443012a15440de40158026008c28c800300b613cc00a405b8006004c011804b005e17ec28c860100b601ac2a88e1906aa06941da405b8026000c0118519005e012c0358059060e08a47b8810a80b314642bc806a8097044401140359b66368c2018db0805f008c015c51b03c9009e21b85848047008c0098f6509fe0794011c013004613f427c853f0a7a117c1b58e630021008e27e801300460b6411b4023804608dc00940238026000c2df84ef0a7e14f404982710a9e15341b581a9065a10cc011807100ea0b92011c00b0362125c22a8023176a2ce4109823a8047021c06040138206004c28d802c803b2bac1028f288027012c00982e105c6044c081800309fa13bc29f853d0126112c148828d05ca049419680750866046c03240138006044c27780930a7a14fc27e804b054a145c1228013004e10cc0ee8e9500b6078415382dd01460a641e8834300a600744ee82b301a20a7c396802304421f92013c003022613bc049853d0a7e13f402585170206009c0cb829107a20b7473183e0804f044c29e853f09de13f40258027029603fc01740278026000c08984ef012614f429f84fd0096040c0ee84391d2a016c09481e100c200bc17a82ec8027000c08984ef012614f429f84fd01ce012c1528517020609140b5810502120404350802b004e10a475881d314fe116c0c481830a06130c017830305a6028c1b5829907a23de415085c900b20c0408b812300fa00d4103801304d23a2201ac80b0332004c26e80350442030a03ec7e31096072409d866b0dfa23e407d891712261c44474402f85ba00445a680d504ed009e0848105087200bc1ea8027002100be12b807d1bea0a0c24683f1005d012e00181130a2e046408e810300960ca414c836b029610cc27781b3012615640298557046a123418a411d822600440fb800b0096046428b800309de14fc29e809303c2110c731411b82960e340c8404b8096040c08c832e80c313bc29e83e28097044c08181190a2e000c00881f70016018432084ef0a7a024c0f0811b00961114731411b9c960042030c4390a2e000c030801103ee002c0d984ef0a7e14f4049819700f6083419c411989fa044e081802c8223146c0004107867e0c52081c4ff09f2079207ecd8f1b960abc69740fb8c5e212c3f188ef039204ec2b18f830cd903de1f38f6481eb080411e40f39dde01b2043c371010d03c60f383de81df00641d440af815e0f1a074c1eb0835036e18782fa81af074418840d583d608fa069c03d030103061cc827505bd02f603687171a0502de0368b291a0501961ca8065089102c61a98349114902b609e892e8123001c25a406792f6117448f402d8e3e00040f2802d05ba02b4048806700060304264828d0d4202c41ea822881633de400b8684815b019c016809107260f54114815481230b8c016c0010fe602440168f6300ce340c34c80dd16523d840568255072502b612b8ef102ea186c11840a583ee08a2048c06d0fe501c66a884c680db01c40368091035a326a048c2bf057a3292038c1e303fe34441658c98805b000401640618c2a0922016c07100ce386c0e7800300c207940c2810301fa00b4015406180ce01c470d82151a0609fc42085190006079421c806100d60a5403d40718fe601c42b082bf0586346203bce610545019e03381e480e7356c10540718ac20e446874067800202440588067021e01dc052406b89ee04d2034c1cd0e91019e21780b100060004034836b00d6095428683931a0613dc11483fd04fa00b413082f7052a0d747bc807100ce0942035c0b100e60004048806b077600b41e580ac80d701ac12b40b181221fca056c1cf01e501a60488069016101b616082bb0586334a034c073000202b41dd809100d200b41e540698002073c03480f300da0d641a881cd130603544c540ad81221cfc00080bc80d3073c0348f1f1309024600080b7015a00047b18f6705c6041c0a1814901220e4a068c3631889030e6078c110812304a060c4f704f902de00080b6817b08a427b820e81770a6411540b78a320b74001822909ee09f41468291016e095c5898242816f2a041074073886602ec03980b6817700042198073015b0b8c32f803d0725023e6cf8d951a1a03ec6cd407380e6000404782e30a32000c14c82d10866077474a8f78811f) (q (ReplayFast.packedGroup 6 0x20c0448023004e03a410b82ad123d009e0df808d015a386c0538035039600440038ebf035e3bb402b823308b6009c25740ad83a2032202bc1d11d06386c062808d00ad018e031813480cb006403240ab83de008202bc00703f5009602b8e76800b00140124037800a00da011c0050045029600284348147001407b40a1800a0e5a04ac00507f1024e002821c811f00141d94081800a05a203ac005082101a6002826e80c700141384061800a088a02fc00503e5014600281b8809b001409c4021800a0cea008c31b0022002c4f4401180c617947b180d100d20c6c010857f0022229c0468063018a0342008c5e500d22604205806301a2007c42d816b01d6043c008402180c603442f28081037e01a44f3831b00c200844f1806301a2007c42d831b009a229c2f28081037e01a44f3862f00aa01d402f89c5006601444ee4075811607640f480c88043007c42d804d114e070c31781c7016a1c2c4e2805500be036c0bf89ad04060c64010406989fe0182031c4fd00c312940b34045802a305c66580450166332464d84df015d00fe01f84ea800b001403080c70025001603a800480c301841278005018d018603a80c7049d00160028062807300e420a80950339000628080011461017e0b0828e80af12ac1f6801f00d101560df8256807f01841ec849e807b03041ec83cd118d00ee005831a8063171c245400b8a360004005401d818a004a005c013003e025c28c85e50076110427f806b00160a941148bbf0af20b7401882c5003a00cc047400b802600ec27f801f0a3211040358097045207dc005810f021601b44c0403b8a36059a01bc4f307dd00c607884e905ba0a4413e402580061464009801f01de0234045806b0062197a008ccdb194a00ec26f8007002207c43488659183a339c05f8055008a3372008cca504423072004ce1901aa0fd2002c0050c3206a425c81890012009400880010d590026012800500ea00dc004809306d600f416e8f31007e10c4183403f86d20dac07980c3130900962198005800a062403a80370022024c01280df0d523cf400f82dd007e0792012c00b001201d402b812f0d1e1c6c26f803b000e00140c480370126017c01280ab17760284199864b16dd009626f8409004a0b241c44025804a19ca02fc00b001201d402b812f0d12032c01b809318022e0415b805f176201d401b8b81012630040028189007a052c08680cd073a0ccc3258b6680bf2e0400582dd17320b9c02f40258bca125a002c093000a01d40038057024a0024008836f00ea00dc07186190c3e180c29180250fe6000416e4025811a2ed430c861f0c060da41448bf6800b1864049861f0c0601d402b81250012004400280a3004a029c50a808d090622ba012c0090146049403a80570c32024c30f8603000e009410f40a38012049403a8057000e0dba002c007102a0014012c47308ee0092008c4fd001607dc1b580a30021024e052861f0c3201d407c85bd0126002402b80b109be0a940f2800b06d602cc00f85250e0a2a82052c0f9014a002a039c0190a3901462e781c302a612040b94033815a004c01989e9015a146c0008051017600cc4f480ad0a3601cc47540bb803e01444f380ad10b600cc4f4851b13ca18cc28c88a7138a0d2c4c08003045223cc0fb80bb0b8626b2028c8a7138a0d2c4c0803313d202b4001857b01a611bc28c825f0b8e004c1cd841d001607dc114805081a700cc4f4800304c903464f28b53101500ce01988a6819f0b8c16e803d0432062400f833c817301b413540af800e088449f40ab986a362c6858221000e137c6c88d8d017e252a020c041000102660708e3c812f0134009409386d603e4104801080e31884314835f1f2101be2e08a8e80cf365c6cd8d9d087a3652032c0010a450126025803501da019a020c019002900a6024820e8047031401180290032010404681890a4628c404c4041803e0c8c0874029818a008c00f8019007a000c020822701560eb42918189030e00a2020c003004600f400c831901de02ac719806f00ca01fc0e8801901260102037c0190a4604ac0ec800f1c36025c1c1842500dd019601e88f3019209cc04b40238b8e031401180ab087e23cc07a80af087e00647a7831905c201c40b680d708b600640038065019e029a020c019000e0c6c053806708f2033c02040af8032124472980b880cb006400380411ca60192020c007014e00d40e58387015e1c2a011c0190156147c2918f4f001e18f4214806f0632010401140cf926a18dc4a840af927a036c49540a7800e24e2049c00700c9019e003888e80b7024c0578066806b001c00f884c804f016c383401f8c22009c00f80c5011a020c04481d500060a5c0d081c108ae02a40694027804e007c05380c4804f052c21b8433003e031404681d500320c8421f8e83046602e401a80268173001c06840b187ee1602053c08d01c101be1a68a310495018652783cd14c5016e37e8060806b16042fe8126803f18445d280e700b603140458003010a07040ea80a701ce016c062808b000602140e0811f003e01bc21b843303aa00647038893017202c44088305006a23ba05cc1d5112602c4731820a80df016c0738003018a022c04281c103aa01bc053ce9303f901be02d801f01ce000c0628433091e125c2eb808b010a070421b81d50032) (ReplayFast.packedGroup 5 0x238a006c00700320ffa005c019000e002c001851d1ec6023c28480ab008d002e0028007037e007c005850b001a004c08782ef0099004e0468a9c801b142426780510afd002e039800780121464005800d000d002e0df80c5087e3984042808b0012003c0058519012e000c002801f00323e4427281ef02ae14042a7809d021e00f402983071536019c00d84011b660f6418f4007837e031421f8e61010a022c0048519012e000c002801f0032005c05e810f04d613dc0358035013a00a40348f4300b200bc02e4005837e006403c80090256001c04b8519000600dc006801705c60b7406e800507ee356c009809f06c20bfc03b4013803e3cba002c00500a90036001861509ce018c0c3400780f204ac00384f30042186c040400780f20024007804b001a139c02b80270af2000c009803b000e0e3c1b08325009e006a02bc07900ae003602580790256007c00b809909ee01ec1078027001a0b8a03dc09900f204ac00b803480970064245804b00f20024007801f00f618544008079003e0bf41458027018a3cbc171407b89ee012c03c800900060de2025c0790012003c095801f003217ec2fb80a1009610e203cc0190a46007c00c80c501160234051865e80af00240c3403388b6003c00d84bf006611c423f845b001e22ba026c043002100fe11381b680730a9405b402f8bca07640e8801f003238a400d80e5007208bc017803f01da336467183a7002100e66ec8ce51bde363c15c8547007100b61a78932802f17dc0264013803e0242004c0170012146400f8019004e000c3008013087213fc01b810f0171004e0df85f9002e01e428c801f0026000c216809500f60c1a004c017003e006400985ff0bf2017c7a780210872002404840178bfe18042fc802d0a32009c00f80c50d5a01b40678016805b076421880190006147c02f8501026a3a8c062843f010a02740524007803e05b47978049000d004e00984fd0135004e3008013005a007c2ff85f900be004c2808027018a020c013801f11ca001435640138bf2008421b80570112004c7a740898256020e0878853000d015e04b8f4e80a70c1c1958007998632f40038c9909be305405f8053129632fa026c5fb0099014e11082251931012e1fa8205001100f622a81150b06014a01ac023045100be01e838a805701440494027805613f401380970e3d00ae01580271c7900ae0158027818a02b405481af01123bb400181e9004e020c1d08489005e037c06b4027811a00440568e1b014e06fc75f80a900ae000c0418903004e00d430080d6806b001c16b8189042e012c48f847101f9009e04680e1000e02b405480570006))) (q (ReplayFast.packedGroup 3 0x273c016841900660092003c0030032001400485bf0932001c037801f065606fc6508601004e23cc01f85190a16016c0264009800a008c00c803100820012003c005003e0cba002c005000e002c004800d0022009c0df801f021e016c0368106802300640038e3300160024021803a801b0064003800b001200142fd85f700e200aa005c3d7000f00140df801f003202cc1228007001a002c30a84e70026140403a82111d46007421f851d15960234759807f017a090400d810f0022011420083cf1305006e6e18dcd1882021c68c4013801a002c0028003003213fc21885af04be163c2ca850b0072398c03f807d0b52) (q (ReplayFast.packedGroup 1 0xdc000400b80ca0012004c00500ca001c00282d905aa16fc2af8003037e04ac2fd80270c0217dc2bc8ca1002e003c02f827d0b0e002402480448013) (ReplayFast.packedGroup 0 0x2a001400c8003000e002401180610016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22619 : (runProg 6 (evenMask 217) (s22619,get4 s22619 0) p22619).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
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
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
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
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h24 h32 h82 h87 h88 h94 h96 h100 h102 h104 h106 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u116 (R u113 Z2568 113) 116) 118)
  have u52 := (R u116 Z2647 116)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22619 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4832,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z941,(R (R Z5738 u32 32) u96 96),Z941,Z941⟩,⟨Z2135,Z6670,Z2135,Z2135⟩,(R u118 Z3220 118)⟩,⟨⟨Z272,Z5047,Z272,Z272⟩,⟨Z1236,Z5891,Z1236,Z1236⟩,⟨Z2367,(R Z6993 u98 98),Z2367,Z2367⟩,Z3463⟩,⟨⟨Z491,(R Z5281 u102 102),Z491,Z491⟩,⟨Z1393,Z6138,Z1393,Z1393⟩,⟨(R u116 (R Z2695 u114 114) 116),(R (R Z7195 u82 82) u104 104),(R u116 (R Z2695 u114 114) 116),(R u116 (R Z2695 u114 114) 116)⟩,Z3738⟩,⟨⟨Z702,(R (R (R Z5533 u32 32) u96 96) u102 102),Z702,Z702⟩,⟨(R Z1735 u36 36),Z6426,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z3015 u106 106) u114 114),Z7577,(R (R Z3015 u106 106) u114 114),(R (R Z3015 u106 106) u114 114)⟩,(R (R (R Z4326 u32 32) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4870 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z982 24),(R Z5793 u102 102),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u108 Z2218 108),(R (R Z6749 u68 68) u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z314 15),Z5112,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1286,(R Z5982 u68 68),Z1286,Z1286⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7047 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3543⟩,⟨⟨(R u79 Z543 79),(R Z5331 u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1434,(R (R Z6192 u82 82) u94 94),Z1434,Z1434⟩,⟨(R u118 (R (R Z2804 u102 102) u114 114) 118),(R (R (R Z7250 u82 82) u98 98) u104 104),(R u118 (R (R Z2804 u102 102) u114 114) 118),(R u118 (R (R Z2804 u102 102) u114 114) 118)⟩,Z3830⟩,⟨⟨(R u15 Z741 15),(R Z5568 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1919 u102 102),(R (R Z6494 u94 94) u98 98),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3068,(R Z7644 u98 98),Z3068,Z3068⟩,(R (R (R Z4527 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨Z88,Z4899,Z88,Z88⟩,⟨(R Z1072 u87 87),(R Z5811 u102 102),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2318,(R (R (R Z6832 u68 68) u94 94) u104 104),Z2318,Z2318⟩,(R u127 Z3298 127)⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z5162 u102 102),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1302,(R Z6027 u68 68),Z1302,Z1302⟩,⟨(R u49 Z2515 49),Z7110,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3604⟩,⟨⟨(R Z591 u44 44),(R Z5382 u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1495 u94 94),(R Z6231 u82 82),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2912,(R Z7333 u98 98),Z2912,Z2912⟩,Z3878⟩,⟨⟨Z758,(R Z5634 u106 106),Z758,Z758⟩,⟨Z2002,(R (R Z6535 u98 98) u99 99),Z2002,Z2002⟩,⟨(R u108 Z3113 108),(R (R Z7696 u94 94) u98 98),(R u108 Z3113 108),(R u108 Z3113 108)⟩,Z4634⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5007 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1155,(R Z5843 u106 106),Z1155,Z1155⟩,⟨Z2351,(R (R Z6906 u82 82) u94 94),Z2351,Z2351⟩,Z3378⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5211 u32 32) u87 87) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1339 u82 82) u94 94),Z6088,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u49 Z2608 49),Z7146,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3680⟩,⟨⟨(R u79 Z656 79),(R (R (R (R Z5455 u32 32) u87 87) u96 96) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1553,(R Z6310 u98 98),Z1553,Z1553⟩,⟨Z2968,(R Z7423 u94 94),Z2968,Z2968⟩,Z4066⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5720 u32 32) u96 96) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2053 u36 36),(R Z6572 u99 99),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u127 Z3165 127),(R Z7765 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4772⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4846,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z965 u87 87),(R (R Z5742 u32 32) u96 96),(R Z965 u87 87),(R Z965 u87 87)⟩,⟨Z2144,(R (R Z6714 u68 68) u82 82),Z2144,Z2144⟩,(R u63 Z3235 63)⟩,⟨⟨Z284,(R Z5066 u106 106),Z284,Z284⟩,⟨Z1262,(R Z5915 u98 98),Z1262,Z1262⟩,⟨Z2384,(R Z7000 u98 98),Z2384,Z2384⟩,Z3488⟩,⟨⟨Z502,(R Z5292 u106 106),Z502,Z502⟩,⟨Z1398,Z6147,Z1398,Z1398⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z7223 u82 82),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3759⟩,⟨⟨Z715,(R (R Z5538 u32 32) u96 96),Z715,Z715⟩,⟨(R Z1787 u36 36),Z6448,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z3024 63),(R (R Z7590 u98 98) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4380 u32 32) u96 96)⟩⟩,⟨⟨⟨Z35,(R Z4874 u102 102),Z35,Z35⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R Z5797 u102 102) u106 106),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R Z6760 u68 68) u82 82),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z331 79),(R (R Z5140 u32 32) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1290,(R (R Z5990 u68 68) u98 98),Z1290,Z1290⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7058 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3560⟩,⟨⟨(R u79 Z551 79),Z5339,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1442 u96 96),(R (R Z6198 u82 82) u99 99),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R u63 Z2815 63),(R (R Z7265 u82 82) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3849⟩,⟨⟨(R u79 Z745 79),Z5581,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1926,(R Z6503 u94 94),Z1926,Z1926⟩,⟨(R (R Z3095 u44 44) u52 52),(R Z7651 u98 98),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩,(R (R Z4534 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4918,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1078 24),(R Z5816 u102 102),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2329,(R (R Z6863 u68 68) u104 104),Z2329,Z2329⟩,Z3319⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),(R Z5173 u106 106),(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1306,(R Z6036 u82 82),Z1306,Z1306⟩,⟨(R u113 Z2531 113),(R (R Z7118 u94 94) u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3633⟩,⟨⟨(R u108 Z604 108),Z5394,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1505,Z6246,Z1505,Z1505⟩,⟨(R u49 Z2932 49),(R (R Z7346 u94 94) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3882⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5656 u32 32) u96 96) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2027 u104 104),(R Z6540 u98 98),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3124,(R Z7711 u94 94),Z3124,Z3124⟩,Z4714⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5021 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1188 24),Z5854,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2355,(R Z6916 u82 82),Z2355,Z2355⟩,Z3420⟩,⟨⟨Z460,Z5257,Z460,Z460⟩,⟨Z1345,(R Z6104 u82 82),Z1345,Z1345⟩,⟨(R u116 (R u113 Z2624 113) 116),Z7159,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3697⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5459 u32 32) u87 87) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6327,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2981,(R Z7436 u94 94),Z2981,Z2981⟩,(R (R Z4146 u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5724 u32 32) u96 96) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2105,(R Z6599 u99 99),Z2105,Z2105⟩,⟨Z3196,(R Z7802 u104 104),Z3196,Z3196⟩,Z4780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4853 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,(R (R Z5747 u32 32) u96 96),Z970,Z970⟩,⟨Z2154,(R Z6725 u68 68),Z2154,Z2154⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z295 u102 102),(R Z5081 u106 106),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1268,(R Z5956 u68 68),Z1268,Z1268⟩,⟨(R Z2397 u106 106),(R Z7018 u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3495⟩,⟨⟨(R Z509 u106 106),Z5301,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1409,Z6168,Z1409,Z1409⟩,⟨(R u113 Z2743 113),(R Z7237 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3763⟩,⟨⟨(R Z722 u94 94),(R Z5551 u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1873,(R Z6456 u98 98),Z1873,Z1873⟩,⟨(R u127 Z3049 127),(R Z7617 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4470 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4885 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1044,(R (R Z5801 u102 102) u106 106),Z1044,Z1044⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z6778 u68 68),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,(R u63 Z3267 63)⟩,⟨⟨(R Z349 u87 87),(R (R Z5145 u32 32) u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1294,(R (R Z5996 u68 68) u99 99),Z1294,Z1294⟩,⟨(R Z2477 u44 44),(R Z7075 u104 104),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3572⟩,⟨⟨Z565,(R (R Z5365 u32 32) u96 96),Z565,Z565⟩,⟨Z1447,(R (R Z6208 u82 82) u104 104),Z1447,Z1447⟩,⟨(R u127 Z2840 127),(R (R Z7277 u82 82) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3860⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5601 u32 32) u96 96) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1933,(R Z6510 u94 94),Z1933,Z1933⟩,⟨(R u108 Z3100 108),(R Z7667 u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩,(R (R Z4542 u32 32) u96 96)⟩⟩,⟨⟨⟨Z162,(R (R (R Z4955 u32 32) u87 87) u96 96),Z162,Z162⟩,⟨(R u24 Z1088 24),Z5823,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2342,(R Z6880 u68 68),Z2342,Z2342⟩,Z3351⟩,⟨⟨(R u1 Z415 1),Z5179,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1314,Z6054,Z1314,Z1314⟩,⟨(R u113 Z2535 113),(R Z7124 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3642⟩,⟨⟨Z618,Z5415,Z618,Z618⟩,⟨Z1510,Z6262,Z1510,Z1510⟩,⟨(R u113 Z2947 113),(R Z7361 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3886⟩,⟨⟨(R u79 Z786 79),(R (R Z5662 u32 32) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2034,(R Z6547 u98 98),Z2034,Z2034⟩,⟨(R u63 Z3140 63),(R (R Z7741 u98 98) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4742 u102 102)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5032,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1195 24),Z5859,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2359,(R Z6972 u98 98),Z2359,Z2359⟩,Z3437⟩,⟨⟨Z478,(R (R Z5262 u32 32) u96 96),Z478,Z478⟩,⟨Z1370,Z6120,Z1370,Z1370⟩,⟨(R u116 Z2680 116),(R (R Z7177 u82 82) u94 94),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3710⟩,⟨⟨Z688,(R (R (R Z5463 u32 32) u87 87) u96 96),Z688,Z688⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6402,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2987,(R (R Z7446 u98 98) u104 104),Z2987,Z2987⟩,(R Z4254 u87 87)⟩,⟨⟨Z887,(R (R Z5728 u32 32) u96 96),Z887,Z887⟩,⟨Z2121,Z6616,Z2121,Z2121⟩,⟨(R Z3201 u54 54),Z7839,(R Z3201 u54 54),(R Z3201 u54 54)⟩,(R (R (R Z4802 u32 32) u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4857 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z975 24),(R (R Z5751 u32 32) u96 96),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z2159 u44 44),(R (R Z6738 u68 68) u98 98),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u127 Z3252 127)⟩,⟨⟨(R Z299 u102 102),(R (R Z5104 u32 32) u96 96),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1280,(R (R Z5964 u68 68) u82 82),Z1280,Z1280⟩,⟨Z2401,(R Z7041 u82 82),Z2401,Z2401⟩,Z3501⟩,⟨⟨(R u15 Z518 15),Z5307,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1422,(R Z6184 u82 82),Z1422,Z1422⟩,⟨(R u118 Z2788 118),(R (R (R Z7241 u82 82) u94 94) u104 104),(R u118 Z2788 118),(R u118 Z2788 118)⟩,Z3774⟩,⟨⟨(R u15 Z730 15),(R Z5556 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1894,Z6470,Z1894,Z1894⟩,⟨(R u127 Z3057 127),(R (R Z7636 u94 94) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R (R Z4520 u32 32) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4893,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1057,(R Z5806 u102 102),Z1057,Z1057⟩,⟨(R u108 (R Z2291 u106 106) 108),(R (R Z6822 u68 68) u104 104),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u24 Z365 24),(R (R Z5158 u102 102) u106 106),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1298,(R Z6008 u68 68),Z1298,Z1298⟩,⟨(R Z2504 u104 104),Z7106,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3585⟩,⟨⟨(R Z587 u44 44),(R (R Z5369 u32 32) u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1455,(R Z6218 u82 82),Z1455,Z1455⟩,⟨Z2859,(R Z7296 u94 94),Z2859,Z2859⟩,Z3868⟩,⟨⟨(R u79 Z753 79),(R (R Z5606 u32 32) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1942,(R Z6520 u94 94),Z1942,Z1942⟩,⟨(R u116 Z3108 116),(R (R (R Z7688 u94 94) u98 98) u99 99),(R u116 Z3108 116),(R u116 Z3108 116)⟩,(R (R Z4550 u32 32) u96 96)⟩⟩,⟨⟨⟨Z194,(R (R Z4991 u32 32) u96 96),Z194,Z194⟩,⟨(R u24 Z1130 24),Z5832,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2347,Z6895,Z2347,Z2347⟩,Z3357⟩,⟨⟨(R u65 Z434 65),Z5187,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1330,Z6078,Z1330,Z1330⟩,⟨(R (R u113 Z2540 113) u114 114),(R Z7133 u98 98),(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,Z3651⟩,⟨⟨(R u79 Z645 79),(R Z5431 u87 87),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1521 u32 32),Z6290,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u113 Z2956 113),(R Z7382 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4008 u32 32) u96 96)⟩,⟨⟨(R u79 Z793 79),Z5694,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2044,(R Z6556 u98 98),Z2044,Z2044⟩,⟨(R u127 Z3154 127),(R (R Z7750 u98 98) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4757 u32 32) u96 96)⟩⟩,⟨⟨⟨Z263,(R Z5039 u106 106),Z263,Z263⟩,⟨(R (R u24 Z1204 24) u32 32),Z5865,(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨Z2363,Z6981,Z2363,Z2363⟩,Z3456⟩,⟨⟨Z484,(R (R Z5266 u32 32) u96 96),Z484,Z484⟩,⟨Z1388,(R Z6128 u94 94),Z1388,Z1388⟩,⟨(R u116 (R u100 Z2690 100) 116),(R (R Z7191 u82 82) u94 94),(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩,Z3722⟩,⟨⟨Z694,(R (R Z5510 u32 32) u96 96),Z694,Z694⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6410 u98 98),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2998,(R Z7470 u104 104),Z2998,Z2998⟩,(R (R Z4270 u32 32) u96 96)⟩,⟨⟨Z922,(R (R (R Z5733 u32 32) u96 96) u106 106),Z922,Z922⟩,⟨(R Z2130 u106 106),(R Z6640 u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u118 Z3211 118),Z4822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4835,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z951,(R (R Z5739 u32 32) u96 96),Z951,Z951⟩,⟨Z2141,Z6671,Z2141,Z2141⟩,(R Z3226 u94 94)⟩,⟨⟨Z275,Z5051,Z275,Z275⟩,⟨Z1248,Z5895,Z1248,Z1248⟩,⟨Z2368,(R (R Z6994 u98 98) u104 104),Z2368,Z2368⟩,Z3464⟩,⟨⟨Z496,(R Z5282 u102 102),Z496,Z496⟩,⟨Z1394,(R Z6142 u104 104),Z1394,Z1394⟩,⟨Z2700,(R Z7215 u82 82),Z2700,Z2700⟩,Z3739⟩,⟨⟨Z704,(R (R Z5534 u32 32) u96 96),Z704,Z704⟩,⟨(R Z1736 u36 36),Z6434,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z3016 u106 106) u114 114),(R (R Z7581 u94 94) u104 104),(R (R Z3016 u106 106) u114 114),(R (R Z3016 u106 106) u114 114)⟩,(R (R (R Z4328 u32 32) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4871 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z984,(R Z5794 u102 102),Z984,Z984⟩,⟨(R u108 Z2219 108),(R (R Z6752 u68 68) u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z317 15),(R (R Z5116 u32 32) u96 96),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1287,(R Z5984 u68 68),Z1287,Z1287⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7049 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3547⟩,⟨⟨(R u79 Z544 79),Z5332,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1435,(R (R Z6194 u82 82) u98 98),Z1435,Z1435⟩,⟨(R u118 (R (R Z2805 u102 102) u114 114) 118),(R (R Z7251 u82 82) u98 98),(R u118 (R (R Z2805 u102 102) u114 114) 118),(R u118 (R (R Z2805 u102 102) u114 114) 118)⟩,Z3842⟩,⟨⟨(R u79 Z742 79),(R Z5569 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1920 u102 102),(R (R Z6495 u94 94) u98 98),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z3071,(R (R Z7645 u98 98) u104 104),Z3071,Z3071⟩,(R (R (R Z4528 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4901,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1075 u87 87),(R Z5812 u102 102),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2319,(R (R Z6842 u68 68) u98 98),Z2319,Z2319⟩,(R Z3316 u96 96)⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z5164 u102 102),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1303,(R Z6028 u68 68),Z1303,Z1303⟩,⟨(R u49 Z2518 49),(R Z7111 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3613⟩,⟨⟨(R u108 Z595 108),(R Z5386 u102 102),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1496 u94 94),(R Z6232 u82 82),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2914 49),(R Z7336 u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3879⟩,⟨⟨(R u15 Z759 15),Z5643,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2019,(R (R Z6536 u98 98) u99 99),Z2019,Z2019⟩,⟨(R u116 (R u108 Z3114 108) 116),(R (R (R Z7698 u94 94) u99 99) u104 104),(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩,(R Z4658 u106 106)⟩⟩,⟨⟨⟨Z218,(R (R Z5008 u32 32) u96 96),Z218,Z218⟩,⟨(R u24 Z1183 24),(R Z5847 u106 106),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2352,(R (R Z6907 u82 82) u98 98),Z2352,Z2352⟩,Z3412⟩,⟨⟨(R u65 Z449 65),(R (R Z5224 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1340 u82 82) u94 94),Z6098,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u49 Z2610 49),Z7148,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3682⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5456 u32 32) u87 87) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6311 u98 98),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2977,Z7430,Z2977,Z2977⟩,(R (R Z4078 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5721 u32 32) u96 96) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2083,(R Z6579 u99 99),Z2083,Z2083⟩,⟨(R u127 Z3166 127),(R (R Z7781 u99 99) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4773 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4850 u32 32) u96 96) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z966 u87 87),(R (R Z5743 u32 32) u96 96),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2145,(R Z6719 u68 68),Z2145,Z2145⟩,(R u63 Z3237 63)⟩,⟨⟨Z285,Z5069,Z285,Z285⟩,⟨Z1264,Z5931,Z1264,Z1264⟩,⟨Z2390,(R Z7009 u104 104),Z2390,Z2390⟩,Z3489⟩,⟨⟨Z506,(R Z5296 u106 106),Z506,Z506⟩,⟨Z1402,Z6155,Z1402,Z1402⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z7226 u82 82),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3760⟩,⟨⟨(R Z718 u94 94),(R (R Z5539 u32 32) u96 96),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1788 u36 36),(R Z6452 u94 94),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z3025 63),(R Z7596 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4426 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4879,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R (R Z5798 u102 102) u106 106),Z1023,Z1023⟩,⟨(R u108 Z2274 108),(R Z6767 u68 68),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5141 u32 32) u96 96) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1291,(R (R Z5991 u68 68) u98 98),Z1291,Z1291⟩,⟨Z2454,Z7062,Z2454,Z2454⟩,Z3561⟩,⟨⟨(R u79 Z555 79),(R (R Z5341 u32 32) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1443 u96 96),(R (R Z6200 u82 82) u99 99),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u63 Z2826 63),(R Z7271 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3854⟩,⟨⟨(R u79 Z746 79),(R (R Z5587 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1928,(R Z6504 u94 94),Z1928,Z1928⟩,⟨(R (R Z3096 u44 44) u52 52),(R Z7660 u104 104),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩,(R (R Z4536 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4926 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1079 24),(R Z5817 u106 106),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2330,(R (R Z6865 u68 68) u104 104),Z2330,Z2330⟩,Z3320⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),(R Z5174 u106 106),(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨Z1307,Z6038,Z1307,Z1307⟩,⟨(R u113 Z2532 113),(R (R Z7119 u94 94) u99 99),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3637⟩,⟨⟨(R u108 Z607 108),(R Z5401 u106 106),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1506,(R Z6250 u94 94),Z1506,Z1506⟩,⟨(R u113 Z2940 113),(R Z7352 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3883⟩,⟨⟨(R u15 Z765 15),(R (R Z5659 u32 32) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z2028 u99 99) u104 104),(R (R Z6542 u98 98) u104 104),(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,⟨(R u63 Z3125 63),(R (R Z7714 u94 94) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4733⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5023 u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1189 24),Z5855,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2356,Z6920,Z2356,Z2356⟩,Z3432⟩,⟨⟨Z471,(R (R (R Z5259 u32 32) u96 96) u102 102),Z471,Z471⟩,⟨Z1355,Z6106,Z1355,Z1355⟩,⟨(R u113 Z2633 113),Z7162,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3703⟩,⟨⟨Z671,(R (R (R Z5460 u32 32) u87 87) u96 96),Z671,Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6334,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2982,(R (R Z7437 u94 94) u104 104),Z2982,Z2982⟩,(R (R Z4148 u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5725 u32 32) u96 96) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2107,(R Z6600 u99 99),Z2107,Z2107⟩,⟨(R Z3198 u54 54),Z7807,(R Z3198 u54 54),(R Z3198 u54 54)⟩,Z4782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4854 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z971 24),(R (R Z5748 u32 32) u96 96),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2155,(R Z6730 u68 68),Z2155,Z2155⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z296 u102 102),(R Z5090 u87 87),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1271,(R Z5958 u68 68),Z1271,Z1271⟩,⟨(R Z2398 u102 102),(R Z7021 u104 104),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3496⟩,⟨⟨(R Z510 u106 106),Z5302,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1410,(R Z6170 u82 82),Z1410,Z1410⟩,⟨(R u113 Z2745 113),(R (R (R Z7238 u82 82) u94 94) u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3764⟩,⟨⟨(R Z723 u94 94),(R (R Z5552 u102 102) u106 106),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1874,(R Z6458 u99 99),Z1874,Z1874⟩,⟨(R u127 Z3050 127),Z7629,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4472 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4889,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1045,(R Z5802 u102 102),Z1045,Z1045⟩,⟨(R u108 (R u100 Z2286 100) 108),(R (R Z6782 u68 68) u94 94),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,(R u63 Z3269 63)⟩,⟨⟨Z353,(R (R Z5146 u32 32) u96 96),Z353,Z353⟩,⟨Z1295,(R Z6000 u68 68),Z1295,Z1295⟩,⟨Z2478,Z7095,Z2478,Z2478⟩,Z3575⟩,⟨⟨Z576,(R (R (R Z5366 u32 32) u96 96) u106 106),Z576,Z576⟩,⟨Z1452,(R Z6210 u82 82),Z1452,Z1452⟩,⟨(R u127 Z2846 127),(R Z7279 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3861⟩,⟨⟨(R u79 Z750 79),(R (R Z5602 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1935,(R Z6511 u94 94),Z1935,Z1935⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z7669 u104 104),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩,(R (R Z4544 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4968 u32 32) u96 96),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u24 Z1090 24),Z5824,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2343,(R Z6890 u94 94),Z2343,Z2343⟩,Z3352⟩,⟨⟨(R u1 Z421 1),Z5181,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1317,(R Z6058 u94 94),Z1317,Z1317⟩,⟨(R u113 Z2536 113),(R Z7127 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3644⟩,⟨⟨(R u15 Z621 15),(R Z5419 u87 87),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1517,Z6270,Z1517,Z1517⟩,⟨(R u113 Z2952 113),Z7373,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R Z3930 u32 32) u96 96)⟩,⟨⟨(R u79 Z788 79),(R Z5674 u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2038,(R Z6548 u98 98),Z2038,Z2038⟩,⟨(R u127 Z3151 127),(R Z7744 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4744 u106 106)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5033,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1198 24),Z5860,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2360,Z6974,Z2360,Z2360⟩,Z3451⟩,⟨⟨Z480,(R (R Z5263 u32 32) u96 96),Z480,Z480⟩,⟨Z1371,Z6122,Z1371,Z1371⟩,⟨(R u116 (R u100 Z2681 100) 116),(R (R Z7181 u82 82) u104 104),(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,Z3716⟩,⟨⟨Z690,(R (R Z5493 u87 87) u106 106),Z690,Z690⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6404,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2989,(R Z7452 u98 98),Z2989,Z2989⟩,Z4258⟩,⟨⟨Z888,(R (R Z5729 u32 32) u96 96),Z888,Z888⟩,⟨Z2122,Z6627,Z2122,Z2122⟩,(R Z3202 u54 54),(R (R Z4815 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4858 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z976 24),(R (R Z5789 u102 102) u106 106),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2203,(R Z6742 u68 68),Z2203,Z2203⟩,(R u127 Z3253 127)⟩,⟨⟨Z300,(R Z5106 u102 102),Z300,Z300⟩,⟨Z1282,(R Z5966 u68 68),Z1282,Z1282⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7042 u82 82) u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3517⟩,⟨⟨(R u15 Z519 15),Z5312,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1423,(R Z6186 u82 82),Z1423,Z1423⟩,⟨(R u118 Z2794 118),(R (R Z7244 u82 82) u94 94),(R u118 Z2794 118),(R u118 Z2794 118)⟩,Z3823⟩,⟨⟨(R u15 Z731 15),(R Z5558 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1911,Z6472,Z1911,Z1911⟩,⟨(R u127 Z3061 127),(R Z7637 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4522 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4894,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1058,(R Z5807 u102 102),Z1058,Z1058⟩,⟨Z2295,(R (R (R Z6829 u68 68) u94 94) u98 98),Z2295,Z2295⟩,(R u127 Z3292 127)⟩,⟨⟨Z366,(R Z5159 u102 102),Z366,Z366⟩,⟨Z1299,(R Z6014 u68 68),Z1299,Z1299⟩,⟨(R u49 Z2509 49),(R Z7107 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3589⟩,⟨⟨(R Z588 u44 44),(R (R Z5370 u32 32) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1470,(R Z6219 u82 82),Z1470,Z1470⟩,⟨(R (R Z2880 u52 52) u54 54),Z7303,(R (R Z2880 u52 52) u54 54),(R (R Z2880 u52 52) u54 54)⟩,Z3873⟩,⟨⟨(R u79 Z754 79),(R (R Z5607 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1950 u54 54),(R Z6530 u94 94),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u108 Z3109 108),(R (R Z7689 u94 94) u98 98),(R u108 Z3109 108),(R u108 Z3109 108)⟩,(R (R Z4552 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5003 u32 32) u96 96) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1132 24),(R Z5838 u106 106),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2348,Z6900,Z2348,Z2348⟩,Z3359⟩,⟨⟨(R u65 Z437 65),Z5189,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1335 u82 82) u94 94),Z6079,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u49 Z2549 49),(R Z7136 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3661⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5432 u32 32) u87 87) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1522 u32 32),Z6298,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u113 Z2958 113),Z7387,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4034⟩,⟨⟨(R Z810 u96 96),(R (R (R Z5717 u32 32) u96 96) u102 102),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z2045,(R Z6566 u98 98),Z2045,Z2045⟩,⟨(R u127 Z3162 127),(R (R Z7753 u98 98) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4759 u102 102)⟩⟩,⟨⟨⟨Z267,Z5042,Z267,Z267⟩,⟨(R u24 Z1205 24),Z5869,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2364,(R (R Z6982 u94 94) u98 98),Z2364,Z2364⟩,Z3458⟩,⟨⟨Z485,(R (R Z5267 u32 32) u96 96),Z485,Z485⟩,⟨Z1389,(R Z6130 u98 98),Z1389,Z1389⟩,⟨(R u116 Z2691 116),(R (R Z7192 u82 82) u98 98),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3724⟩,⟨⟨Z695,(R (R Z5521 u32 32) u96 96),Z695,Z695⟩,⟨Z1729,(R Z6411 u98 98),Z1729,Z1729⟩,⟨Z3004,(R Z7473 u104 104),Z3004,Z3004⟩,(R (R Z4272 u32 32) u96 96)⟩,⟨⟨Z934,(R (R (R Z5735 u32 32) u96 96) u106 106),Z934,Z934⟩,⟨(R Z2131 u106 106),(R Z6652 u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u118 Z3214 118),Z4823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4838 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z952,(R (R Z5740 u32 32) u96 96),Z952,Z952⟩,⟨Z2142,Z6698,Z2142,Z2142⟩,(R u63 Z3232 63)⟩,⟨⟨Z276,(R (R Z5062 u32 32) u96 96),Z276,Z276⟩,⟨Z1259,Z5903,Z1259,Z1259⟩,⟨Z2377,(R Z6995 u98 98),Z2377,Z2377⟩,Z3465⟩,⟨⟨Z497,Z5288,Z497,Z497⟩,⟨Z1396,(R Z6144 u104 104),Z1396,Z1396⟩,⟨(R u49 Z2719 49),(R (R Z7216 u82 82) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3756⟩,⟨⟨Z708,(R (R (R Z5535 u32 32) u96 96) u106 106),Z708,Z708⟩,⟨Z1737,Z6435,Z1737,Z1737⟩,⟨(R (R Z3017 u106 106) u114 114),(R Z7584 u94 94),(R (R Z3017 u106 106) u114 114),(R (R Z3017 u106 106) u114 114)⟩,(R Z4354 u87 87)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4872 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z987 24),(R Z5795 u102 102),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u108 Z2225 108),(R (R (R Z6753 u68 68) u82 82) u94 94),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z320 15),(R (R Z5127 u32 32) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1288,(R (R Z5986 u68 68) u94 94),Z1288,Z1288⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7052 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3553⟩,⟨⟨(R u79 Z545 79),(R Z5333 u106 106),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1440,(R (R Z6195 u82 82) u98 98),Z1440,Z1440⟩,⟨Z2806,(R (R Z7253 u82 82) u98 98),Z2806,Z2806⟩,Z3847⟩,⟨⟨(R u79 Z743 79),Z5572,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1922 u102 102),(R (R Z6496 u94 94) u98 98),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z3092 u44 44) u52 52),(R Z7646 u98 98),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩,(R (R Z4530 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4910 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1076,(R Z5813 u102 102),Z1076,Z1076⟩,⟨Z2321,(R (R Z6844 u68 68) u98 98),Z2321,Z2321⟩,Z3317⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z5168,(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1304,Z6030,Z1304,Z1304⟩,⟨(R u49 Z2524 49),Z7112,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3620⟩,⟨⟨(R u108 Z601 108),(R Z5387 u102 102),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1497 u94 94),Z6234,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2920 49),(R (R Z7343 u94 94) u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3880⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5654 u32 32) u96 96) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z6538 u98 98),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u116 Z3115 116),(R (R Z7705 u94 94) u104 104),(R u116 Z3115 116),(R u116 Z3115 116)⟩,Z4678⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5009 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1185 24),(R Z5848 u106 106),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2353,(R Z6909 u82 82),Z2353,Z2353⟩,Z3417⟩,⟨⟨(R u65 Z452 65),(R (R Z5236 u32 32) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1341,Z6099,Z1341,Z1341⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z7154 u104 104),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3684⟩,⟨⟨(R u79 Z658 79),(R (R (R (R Z5457 u32 32) u87 87) u96 96) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6323 u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2978,(R (R Z7434 u94 94) u98 98),Z2978,Z2978⟩,(R (R Z4080 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5722 u32 32) u96 96) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2084,(R Z6580 u99 99),Z2084,Z2084⟩,⟨Z3177,(R Z7797 u104 104),Z3177,Z3177⟩,(R Z4775 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4851 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z967,(R (R Z5744 u32 32) u96 96),Z967,Z967⟩,⟨Z2146,(R (R Z6720 u68 68) u94 94),Z2146,Z2146⟩,(R u63 Z3239 63)⟩,⟨⟨Z287,Z5074,Z287,Z287⟩,⟨Z1265,Z5939,Z1265,Z1265⟩,⟨(R (R Z2395 u102 102) u106 106),Z7012,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3491⟩,⟨⟨(R Z507 u106 106),(R Z5297 u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1403,Z6166,Z1403,Z1403⟩,⟨(R u118 (R u113 Z2733 113) 118),(R (R Z7227 u82 82) u94 94),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3761⟩,⟨⟨(R Z720 u94 94),(R (R Z5540 u32 32) u96 96),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1789 u36 36),(R Z6454 u98 98),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z3037 63),(R Z7604 u99 99),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4428 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1025,(R (R Z5799 u102 102) u106 106),Z1025,Z1025⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z6772 u68 68) u104 104),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,Z3264⟩,⟨⟨(R u79 Z341 79),(R (R Z5142 u32 32) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1292,(R (R Z5992 u68 68) u98 98),Z1292,Z1292⟩,⟨(R Z2475 u44 44),Z7067,(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3564⟩,⟨⟨(R u79 Z556 79),(R (R Z5352 u32 32) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1445 u96 96),(R Z6202 u82 82),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u127 Z2834 127),(R (R Z7272 u82 82) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3858⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5599 u32 32) u96 96) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1929,(R (R Z6506 u94 94) u104 104),Z1929,Z1929⟩,⟨(R (R Z3097 u44 44) u52 52),Z7663,(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩,(R (R Z4538 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R (R Z4941 u32 32) u96 96),(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨Z1081,(R Z5819 u106 106),Z1081,Z1081⟩,⟨Z2338,(R Z6870 u68 68),Z2338,Z2338⟩,Z3324⟩,⟨⟨Z406,(R Z5175 u106 106),Z406,Z406⟩,⟨Z1308,Z6042,Z1308,Z1308⟩,⟨(R u113 Z2533 113),(R Z7120 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3639⟩,⟨⟨(R u108 Z610 108),(R Z5402 u106 106),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1507,(R Z6254 u98 98),Z1507,Z1507⟩,⟨(R u113 Z2943 113),(R (R Z7355 u98 98) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3884⟩,⟨⟨(R u15 Z767 15),(R (R Z5660 u32 32) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2032,(R (R Z6544 u98 98) u104 104),Z2032,Z2032⟩,⟨(R u63 Z3127 63),(R (R Z7717 u94 94) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4737⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5025 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1192 24),Z5856,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2357,(R Z6935 u94 94),Z2357,Z2357⟩,Z3433⟩,⟨⟨Z472,(R (R Z5260 u32 32) u96 96),Z472,Z472⟩,⟨Z1364,Z6110,Z1364,Z1364⟩,⟨(R u113 Z2635 113),Z7169,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3704⟩,⟨⟨Z677,(R (R (R Z5461 u32 32) u87 87) u96 96),Z677,Z677⟩,⟨Z1659,Z6335,Z1659,Z1659⟩,⟨Z2984,(R Z7440 u94 94),Z2984,Z2984⟩,(R (R Z4210 u32 32) u96 96)⟩,⟨⟨Z885,(R (R Z5726 u32 32) u96 96),Z885,Z885⟩,⟨Z2108,(R Z6604 u104 104),Z2108,Z2108⟩,⟨(R Z3199 u54 54),(R Z7819 u104 104),(R Z3199 u54 54),(R Z3199 u54 54)⟩,Z4783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4855 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z972,(R (R Z5749 u32 32) u96 96),Z972,Z972⟩,⟨Z2156,(R Z6736 u68 68),Z2156,Z2156⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z297 u102 102),(R (R (R Z5091 u32 32) u87 87) u96 96),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1274,(R Z5960 u68 68),Z1274,Z1274⟩,⟨(R (R Z2399 u102 102) u106 106),Z7026,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3498⟩,⟨⟨(R Z511 u106 106),Z5303,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1414,(R Z6174 u82 82),Z1414,Z1414⟩,⟨(R u118 Z2781 118),(R (R (R Z7239 u82 82) u94 94) u99 99),(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3765⟩,⟨⟨(R u15 Z726 15),(R Z5553 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1880,(R Z6460 u99 99),Z1880,Z1880⟩,⟨(R u127 Z3051 127),(R (R Z7633 u94 94) u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4498⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4890,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,(R Z5803 u102 102),Z1046,Z1046⟩,⟨(R u108 Z2287 108),(R Z6817 u68 68),(R u108 Z2287 108),(R u108 Z2287 108)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u24 Z356 24),(R (R Z5147 u32 32) u96 96),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1296,(R Z6006 u68 68),Z1296,Z1296⟩,⟨(R Z2479 u44 44),(R Z7096 u94 94),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3578⟩,⟨⟨Z579,(R (R Z5367 u32 32) u96 96),Z579,Z579⟩,⟨Z1453,(R Z6211 u82 82),Z1453,Z1453⟩,⟨(R u127 Z2849 127),(R Z7282 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3863⟩,⟨⟨(R u79 Z751 79),(R (R Z5604 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1937,(R Z6518 u94 94),Z1937,Z1937⟩,⟨(R u116 Z3106 116),(R Z7672 u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R (R Z4546 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4976,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u118 Z1112 118),Z5826,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2344,(R Z6891 u98 98),Z2344,Z2344⟩,Z3353⟩,⟨⟨(R u1 Z424 1),Z5183,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1318,(R Z6062 u98 98),Z1318,Z1318⟩,⟨(R u113 Z2537 113),(R (R Z7130 u98 98) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3647⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5420 u32 32) u87 87) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1519,Z6278,Z1519,Z1519⟩,⟨(R u113 Z2953 113),(R Z7377 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3959⟩,⟨⟨(R u79 Z789 79),(R Z5678 u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2039,(R Z6554 u98 98),Z2039,Z2039⟩,⟨(R u127 Z3152 127),(R Z7747 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4751⟩⟩,⟨⟨⟨Z247,(R Z5036 u106 106),Z247,Z247⟩,⟨(R u24 Z1201 24),Z5863,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2361,(R Z6975 u104 104),Z2361,Z2361⟩,Z3452⟩,⟨⟨Z481,(R (R Z5264 u32 32) u96 96),Z481,Z481⟩,⟨Z1375,Z6124,Z1375,Z1375⟩,⟨(R u116 Z2682 116),(R Z7184 u82 82),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3718⟩,⟨⟨Z692,(R Z5495 u87 87),Z692,Z692⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6406 u94 94),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2990,(R Z7461 u104 104),Z2990,Z2990⟩,Z4260⟩,⟨⟨Z889,(R (R Z5731 u32 32) u96 96),Z889,Z889⟩,⟨Z2125,(R Z6632 u104 104),Z2125,Z2125⟩,(R Z3203 u54 54),(R Z4817 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4868 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z978,(R Z5790 u102 102),Z978,Z978⟩,⟨Z2204,(R Z6747 u68 68),Z2204,Z2204⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z308 15),(R Z5108 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1283,(R Z5970 u68 68),Z1283,Z1283⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7043 u82 82) u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3521⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5316 u32 32) u87 87) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1428,(R Z6188 u82 82),Z1428,Z1428⟩,⟨(R u118 (R (R Z2800 u102 102) u114 114) 118),(R (R Z7247 u82 82) u94 94),(R u118 (R (R Z2800 u102 102) u114 114) 118),(R u118 (R (R Z2800 u102 102) u114 114) 118)⟩,Z3828⟩,⟨⟨(R u15 Z734 15),Z5562,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1912,Z6490,Z1912,Z1912⟩,⟨(R u127 Z3062 127),(R Z7639 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4524 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4895,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1070 u87 87),(R Z5809 u102 102),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2300,(R (R (R Z6830 u68 68) u94 94) u99 99),Z2300,Z2300⟩,(R u127 Z3293 127)⟩,⟨⟨(R u24 Z369 24),(R Z5160 u102 102),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1300,(R Z6016 u68 68),Z1300,Z1300⟩,⟨(R u49 Z2511 49),(R Z7108 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3595⟩,⟨⟨(R Z589 u44 44),(R (R Z5371 u32 32) u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1471,(R Z6220 u82 82),Z1471,Z1471⟩,⟨(R u118 (R u116 Z2886 116) 118),(R Z7321 u94 94),(R u118 (R u116 Z2886 116) 118),(R u118 (R u116 Z2886 116) 118)⟩,Z3874⟩,⟨⟨(R u79 Z755 79),(R Z5621 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1978,(R Z6532 u94 94),Z1978,Z1978⟩,⟨(R u116 (R u108 Z3111 108) 116),(R (R (R Z7690 u94 94) u98 98) u104 104),(R u116 (R u108 Z3111 108) 116),(R u116 (R u108 Z3111 108) 116)⟩,(R Z4598 u102 102)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5004 u32 32) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1135 24),(R Z5839 u106 106),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2349,(R Z6902 u82 82),Z2349,Z2349⟩,Z3366⟩,⟨⟨(R u65 Z440 65),(R (R Z5197 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1336 u82 82) u94 94),Z6086,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u49 Z2550 49),(R Z7144 u99 99),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3663⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5443 u32 32) u87 87) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1525,Z6302,Z1525,Z1525⟩,⟨Z2961,(R Z7412 u94 94),Z2961,Z2961⟩,Z4038⟩,⟨⟨Z811,(R (R (R (R Z5718 u32 32) u96 96) u102 102) u106 106),Z811,Z811⟩,⟨Z2046,(R Z6567 u98 98),Z2046,Z2046⟩,⟨(R u127 Z3163 127),(R Z7755 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4761 u106 106)⟩⟩,⟨⟨⟨Z268,Z5045,Z268,Z268⟩,⟨(R (R u24 Z1208 24) u32 32),Z5879,(R (R u24 Z1208 24) u32 32),(R (R u24 Z1208 24) u32 32)⟩,⟨Z2365,(R (R Z6985 u94 94) u104 104),Z2365,Z2365⟩,Z3460⟩,⟨⟨Z486,(R Z5277 u102 102),Z486,Z486⟩,⟨Z1390,(R Z6131 u98 98),Z1390,Z1390⟩,⟨(R u116 (R u100 Z2692 100) 116),(R (R Z7193 u82 82) u99 99),(R u116 (R u100 Z2692 100) 116),(R u116 (R u100 Z2692 100) 116)⟩,Z3733⟩,⟨⟨Z696,(R Z5523 u102 102),Z696,Z696⟩,⟨Z1730,(R Z6412 u98 98),Z1730,Z1730⟩,⟨(R (R Z3012 u106 106) u114 114),(R Z7567 u94 94),(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩,Z4310⟩,⟨⟨Z935,(R (R (R Z5736 u32 32) u96 96) u106 106),Z935,Z935⟩,⟨(R Z2133 u106 106),Z6658,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3215,(R (R Z4827 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4840 u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z964 u87 87),(R (R Z5741 u32 32) u96 96),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z2143,Z6699,Z2143,Z2143⟩,(R u63 Z3233 63)⟩,⟨⟨Z281,(R Z5064 u102 102),Z281,Z281⟩,⟨Z1260,(R Z5911 u94 94),Z1260,Z1260⟩,⟨Z2378,(R Z6997 u98 98),Z2378,Z2378⟩,Z3467⟩,⟨⟨Z499,Z5289,Z499,Z499⟩,⟨Z1397,Z6146,Z1397,Z1397⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R Z7220 u82 82) u104 104),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3758⟩,⟨⟨Z712,(R (R Z5536 u32 32) u96 96),Z712,Z712⟩,⟨(R Z1786 u36 36),Z6446,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z3018,(R Z7587 u94 94),Z3018,Z3018⟩,(R (R Z4378 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4873 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 Z1005 116),(R (R Z5796 u102 102) u106 106),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R Z2241 u99 99),(R (R (R Z6757 u68 68) u82 82) u104 104),(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5139 u32 32) u96 96) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1289,(R (R Z5988 u68 68) u94 94),Z1289,Z1289⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7057 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3557⟩,⟨⟨(R u79 Z550 79),Z5336,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1441 u96 96),(R (R Z6196 u82 82) u98 98),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u63 Z2814 63),(R (R Z7256 u82 82) u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3848⟩,⟨⟨(R u79 Z744 79),Z5577,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1925,(R Z6502 u94 94),Z1925,Z1925⟩,⟨(R Z3094 u44 44),(R Z7648 u98 98),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R (R Z4532 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4912 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1077 24),(R Z5814 u102 102),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2326,(R (R Z6847 u68 68) u98 98),Z2326,Z2326⟩,Z3318⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z5169,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1305,(R Z6034 u82 82),Z1305,Z1305⟩,⟨(R u113 Z2530 113),Z7117,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3632⟩,⟨⟨Z603,Z5393,Z603,Z603⟩,⟨Z1499,Z6242,Z1499,Z1499⟩,⟨(R u49 Z2921 49),(R Z7345 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3881⟩,⟨⟨(R u15 Z762 15),(R (R Z5655 u32 32) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z2025 u99 99) u104 104),(R Z6539 u98 98),(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z7708 u94 94),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩,Z4710⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5010 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1186 24),Z5853,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2354,(R (R Z6910 u82 82) u104 104),Z2354,Z2354⟩,Z3418⟩,⟨⟨Z459,(R (R Z5247 u32 32) u96 96),Z459,Z459⟩,⟨Z1343,(R Z6102 u82 82),Z1343,Z1343⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z7157 u104 104),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3690⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5458 u32 32) u87 87) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6326,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2979,(R (R Z7435 u94 94) u99 99),Z2979,Z2979⟩,Z4106⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5723 u32 32) u96 96) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2104,(R Z6588 u99 99),Z2104,Z2104⟩,⟨Z3190,(R Z7799 u104 104),Z3190,Z3190⟩,Z4776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4852 u32 32) u96 96) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z969 u87 87),(R (R Z5746 u32 32) u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2153,(R (R Z6721 u68 68) u98 98),Z2153,Z2153⟩,(R u63 Z3242 63)⟩,⟨⟨Z290,(R (R Z5077 u32 32) u96 96),Z290,Z290⟩,⟨Z1267,(R Z5954 u68 68),Z1267,Z1267⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z7016 u104 104),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,Z3493⟩,⟨⟨(R Z508 u106 106),Z5299,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1404,Z6167,Z1404,Z1404⟩,⟨(R u113 Z2739 113),(R (R Z7231 u82 82) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3762⟩,⟨⟨(R Z721 u94 94),(R (R Z5541 u32 32) u96 96),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1871,(R Z6455 u98 98),Z1871,Z1871⟩,⟨(R u127 Z3045 127),(R Z7614 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4454⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4883 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1038,(R (R Z5800 u102 102) u106 106),Z1038,Z1038⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6775 u68 68),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z344 79),(R (R Z5144 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1293,(R (R Z5995 u68 68) u99 99),Z1293,Z1293⟩,⟨(R Z2476 u44 44),(R Z7071 u94 94),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3566⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5364 u32 32) u96 96) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1446 u96 96),(R Z6204 u82 82),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u127 Z2837 127),(R (R Z7274 u82 82) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3859⟩,⟨⟨(R u79 Z748 79),(R (R Z5600 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1931,(R (R Z6507 u94 94) u104 104),Z1931,Z1931⟩,⟨(R u116 Z3099 116),Z7666,(R u116 Z3099 116),(R u116 Z3099 116)⟩,(R (R Z4540 u32 32) u96 96)⟩⟩,⟨⟨⟨Z158,(R Z4954 u87 87),Z158,Z158⟩,⟨(R u24 Z1087 24),(R Z5820 u106 106),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2339,(R Z6873 u68 68),Z2339,Z2339⟩,Z3325⟩,⟨⟨(R u1 Z414 1),(R Z5177 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1311,Z6050,Z1311,Z1311⟩,⟨(R u113 Z2534 113),(R (R Z7121 u94 94) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3641⟩,⟨⟨(R Z612 u68 68),Z5412,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1508,(R Z6255 u98 98),Z1508,Z1508⟩,⟨(R u113 Z2946 113),(R Z7356 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3885⟩,⟨⟨(R u79 Z785 79),(R (R Z5661 u32 32) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2033,(R Z6546 u98 98),Z2033,Z2033⟩,⟨(R u63 Z3128 63),(R Z7729 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4740 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5026 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1194 24),Z5857,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2358,(R Z6971 u94 94),Z2358,Z2358⟩,Z3434⟩,⟨⟨Z475,(R (R (R Z5261 u32 32) u96 96) u106 106),Z475,Z475⟩,⟨Z1366,Z6118,Z1366,Z1366⟩,⟨(R u116 (R u100 Z2679 100) 116),(R Z7176 u82 82),(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,Z3706⟩,⟨⟨Z683,(R (R (R Z5462 u32 32) u87 87) u96 96),Z683,Z683⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6346,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2986,(R Z7443 u94 94),Z2986,Z2986⟩,(R (R Z4212 u32 32) u96 96)⟩,⟨⟨Z886,(R (R Z5727 u32 32) u96 96),Z886,Z886⟩,⟨Z2109,Z6615,Z2109,Z2109⟩,⟨Z3200,(R Z7829 u104 104),Z3200,Z3200⟩,(R (R Z4788 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4856 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z973,(R (R Z5750 u32 32) u96 96),Z973,Z973⟩,⟨(R Z2158 u44 44),(R (R Z6737 u68 68) u94 94),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z298 u102 102),(R (R Z5095 u87 87) u106 106),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1277,(R (R Z5962 u68 68) u82 82),Z1277,Z1277⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z7040 u82 82),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,Z3500⟩,⟨⟨Z512,Z5306,Z512,Z512⟩,⟨(R Z1420 u32 32),(R Z6182 u82 82),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u118 Z2783 118),(R (R Z7240 u82 82) u94 94),(R u118 Z2783 118),(R u118 Z2783 118)⟩,Z3773⟩,⟨⟨(R u15 Z727 15),(R Z5555 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1881,(R Z6466 u104 104),Z1881,Z1881⟩,⟨(R u127 Z3056 127),(R Z7635 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R (R Z4518 u32 32) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4892,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1048,(R Z5805 u102 102),Z1048,Z1048⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z6819 u68 68) u98 98),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u24 Z359 24),(R Z5157 u102 102),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1297,(R Z6007 u68 68),Z1297,Z1297⟩,⟨(R u108 Z2492 108),(R Z7100 u104 104),(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3579⟩,⟨⟨Z586,(R (R Z5368 u32 32) u96 96),Z586,Z586⟩,⟨Z1454,(R Z6212 u82 82),Z1454,Z1454⟩,⟨(R Z2855 u87 87),(R Z7289 u82 82),(R Z2855 u87 87),(R Z2855 u87 87)⟩,Z3866⟩,⟨⟨(R u79 Z752 79),(R (R Z5605 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1939,(R Z6519 u94 94),Z1939,Z1939⟩,⟨(R u108 Z3107 108),Z7677,(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R (R Z4548 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4980 u32 32) u96 96),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),Z5827,(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2345,(R Z6894 u104 104),Z2345,Z2345⟩,Z3355⟩,⟨⟨(R u1 Z426 1),Z5186,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1324,(R Z6063 u98 98),Z1324,Z1324⟩,⟨(R u113 Z2538 113),(R Z7131 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3649⟩,⟨⟨(R u15 Z634 15),(R (R Z5424 u87 87) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1520,Z6279,Z1520,Z1520⟩,⟨(R u113 Z2955 113),(R Z7379 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4006 u32 32) u96 96)⟩,⟨⟨(R u79 Z791 79),(R Z5689 u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2040,(R Z6555 u98 98),Z2040,Z2040⟩,⟨(R u127 Z3153 127),(R (R Z7748 u98 98) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4754⟩⟩,⟨⟨⟨Z262,(R Z5038 u106 106),Z262,Z262⟩,⟨(R (R u24 Z1203 24) u32 32),Z5864,(R (R u24 Z1203 24) u32 32),(R (R u24 Z1203 24) u32 32)⟩,⟨Z2362,Z6978,Z2362,Z2362⟩,Z3454⟩,⟨⟨Z483,(R (R Z5265 u32 32) u96 96),Z483,Z483⟩,⟨Z1382,(R Z6126 u94 94),Z1382,Z1382⟩,⟨(R u116 (R u100 Z2683 100) 116),(R Z7190 u82 82),(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,Z3719⟩,⟨⟨Z693,(R Z5499 u87 87),Z693,Z693⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6408 u94 94),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2992,(R Z7468 u104 104),Z2992,Z2992⟩,Z4262⟩,⟨⟨Z917,(R (R (R Z5732 u32 32) u96 96) u106 106),Z917,Z917⟩,⟨Z2128,(R Z6638 u104 104),Z2128,Z2128⟩,(R u118 Z3208 118),(R Z4819 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4869 u102 102) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z981 24),(R Z5792 u102 102),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R Z2212 u44 44),(R (R Z6748 u68 68) u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z309 15),Z5111,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1285,(R Z5978 u68 68),Z1285,Z1285⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7046 u82 82) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3536⟩,⟨⟨(R u79 Z539 79),(R (R Z5329 u32 32) u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1429,(R (R Z6190 u82 82) u94 94),Z1429,Z1429⟩,⟨(R u118 (R (R Z2802 u102 102) u114 114) 118),(R (R Z7249 u82 82) u98 98),(R u118 (R (R Z2802 u102 102) u114 114) 118),(R u118 (R (R Z2802 u102 102) u114 114) 118)⟩,Z3829⟩,⟨⟨(R u15 Z737 15),Z5563,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1918 u102 102),Z6492,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z3063 127),(R Z7642 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R (R Z4526 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u82 82) u98 98),Z4898,(R (R (R Z87 u68 68) u82 82) u98 98),(R (R (R Z87 u68 68) u82 82) u98 98)⟩,⟨(R Z1071 u87 87),(R Z5810 u102 102),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨Z2317,(R (R Z6831 u68 68) u94 94),Z2317,Z2317⟩,(R u127 Z3296 127)⟩,⟨⟨(R u24 Z372 24),(R Z5161 u102 102),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1301,(R Z6026 u68 68),Z1301,Z1301⟩,⟨(R u49 Z2512 49),(R Z7109 u99 99),(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3602⟩,⟨⟨(R Z590 u44 44),(R (R Z5372 u32 32) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1494 u94 94),(R Z6230 u82 82),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u118 (R u116 Z2896 116) 118),Z7328,(R u118 (R u116 Z2896 116) 118),(R u118 (R u116 Z2896 116) 118)⟩,Z3875⟩,⟨⟨(R u79 Z757 79),(R Z5623 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2001,(R (R Z6534 u98 98) u99 99),Z2001,Z2001⟩,⟨(R u116 Z3112 116),(R (R Z7693 u94 94) u98 98),(R u116 Z3112 116),(R u116 Z3112 116)⟩,(R Z4606 u102 102)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R (R Z5005 u32 32) u96 96) u106 106),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1136 24),(R Z5841 u106 106),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2350,(R Z6905 u82 82),Z2350,Z2350⟩,Z3375⟩,⟨⟨(R u65 Z441 65),(R Z5210 u87 87),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1338 u82 82),Z6087,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u49 Z2551 49),(R Z7145 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3672⟩,⟨⟨(R u79 Z648 79),(R (R Z5447 u87 87) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1526 u32 32),(R Z6306 u94 94),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2965,Z7419,Z2965,Z2965⟩,Z4058⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5719 u32 32) u96 96) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2050,(R Z6568 u98 98),Z2050,Z2050⟩,⟨(R u127 Z3164 127),(R Z7758 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4770⟩⟩,⟨⟨⟨Z270,Z5046,Z270,Z270⟩,⟨Z1235,(R Z5887 u82 82),Z1235,Z1235⟩,⟨Z2366,(R Z6991 u94 94),Z2366,Z2366⟩,Z3462⟩,⟨⟨Z488,(R (R Z5278 u102 102) u106 106),Z488,Z488⟩,⟨Z1392,(R Z6136 u99 99),Z1392,Z1392⟩,⟨(R u116 (R u100 Z2693 100) 116),(R Z7194 u82 82),(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,Z3735⟩,⟨⟨Z697,(R Z5525 u106 106),Z697,Z697⟩,⟨(R Z1733 u36 36),(R Z6424 u104 104),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R Z3013 u114 114),(R Z7571 u104 104),(R Z3013 u114 114),(R Z3013 u114 114)⟩,Z4312⟩,⟨⟨Z940,(R (R (R Z5737 u32 32) u96 96) u106 106),Z940,Z940⟩,⟨(R Z2134 u106 106),Z6659,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u118 Z3217 118),(R Z4829 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22619 ok22619)
