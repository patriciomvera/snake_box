import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s19935 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 6641530507245635469328) (lf 155653) (lf 155653)) (node (lf 31338833174537) (lf 122604942393356) (lf 31338833174537) (lf 31338833174537)) (node (lf 62127843418129) (lf 7231871355800711905300) (lf 62127843418129) (lf 62127843418129)) (lf 2056415)) (node (node (lf 109960827576454) (lf 112155823800344) (lf 109960827576454) (lf 109960827576454)) (node (lf 33538661834789) (lf 1004418177973239864) (lf 33538661834789) (lf 33538661834789)) (node (lf 1810525) (lf 7231889378995314442276) (lf 1810525) (lf 1810525)) (lf 3342661)) (node (node (lf 14161240211) (lf 927853678659469352) (lf 14161240211) (lf 14161240211)) (node (lf 33539064504349) (lf 666607517010395144) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876165) (lf 9002956955159259398182) (lf 1876165) (lf 1876165)) (lf 109964249595928)) (node (node (lf 121506572181645) (lf 8855355999663247949896) (lf 121506572181645) (lf 121506572181645)) (node (lf 13490495625) (lf 666609714691473420) (lf 13490495625) (lf 13490495625)) (node (lf 16846315699) (lf 1098986069003108412) (lf 16846315699) (lf 16846315699)) (lf 837769597188259894))) (node (node (node (lf 1597579) (lf 837748701165731856) (lf 1597579) (lf 1597579)) (node (lf 4093992997) (lf 1004418175557320724) (lf 4093992997) (lf 4093992997)) (node (lf 48933972369477) (lf 7453313349478921994260) (lf 48933972369477) (lf 48933972369477)) (lf 3490065)) (node (node (lf 5167521805) (lf 918820090991149084) (lf 5167521805) (lf 5167521805)) (node (lf 101716973740197) (lf 122608700489796) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709890863261) (lf 7969822192339821985828) (lf 123709890863261) (lf 123709890863261)) (lf 3318163)) (node (node (lf 98966516703364) (lf 810743596075876398) (lf 98966516703364) (lf 98966516703364)) (node (lf 680003) (lf 9002749773083725561864) (lf 680003) (lf 680003)) (node (lf 1892553) (lf 945849385739747370) (lf 1892553) (lf 1892553)) (lf 837759151358033948)) (node (node (lf 1826977) (lf 1008923977966075980) (lf 1826977) (lf 1826977)) (node (lf 51132727140427) (lf 6272640659568023879692) (lf 51132727140427) (lf 51132727140427)) (node (lf 2023655) (lf 972885277557784644) (lf 2023655) (lf 2023655)) (lf 1135014320964337722))) (node (node (node (lf 10000375941) (lf 1080987065535823888) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567594819598) (lf 122606553235492) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132995510293) (lf 7453367392674450538516) (lf 51132995510293) (lf 51132995510293)) (lf 3359007)) (node (node (lf 5301985295) (lf 7896125283639350624284) (lf 5301985295) (lf 5301985295)) (node (lf 30239992635415) (lf 1004423676739420234) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709958095064) (lf 9002893903664964468772) (lf 123709958095064) (lf 123709958095064)) (lf 3252619)) (node (node (lf 84628054252200188107210772) (lf 837768492375031860) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1026930679425286276) (lf 9002812823478508863496) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8389501005) (lf 97863783284786) (lf 8389501005) (lf 8389501005)) (lf 107214597963816)) (node (node (lf 1843361) (lf 1135039055815114836) (lf 1843361) (lf 1843361)) (node (lf 51132458639373) (lf 972854491232043020) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389615707) (lf 990902975944425546) (lf 8389615707) (lf 8389615707)) (lf 123158994116684))) (node (node (node (lf 11208417415) (lf 900818886352863256) (lf 11208417415) (lf 11208417415)) (node (lf 63225878470707) (lf 1004421475568648234) (lf 63225878470707) (lf 63225878470707)) (node (lf 48933972287513) (lf 7969939277134040809492) (lf 48933972287513) (lf 48933972287513)) (lf 3359023)) (node (node (lf 9731956877) (lf 900818886352863272) (lf 9731956877) (lf 9731956877)) (node (lf 31339772715033) (lf 134155384815724) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892547) (lf 7969759143044550311974) (lf 1892547) (lf 1892547)) (lf 900827137522073616)) (node (node (lf 15944730714125) (lf 1135030263480287284) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120453701) (lf 882780299124572168) (lf 44535120453701) (lf 44535120453701)) (node (lf 1657386792662171728) (lf 891813886658396216) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 819750800632234030)) (node (node (lf 125355399856260) (lf 1004413776705437704) (lf 125355399856260) (lf 125355399856260)) (node (lf 100949364644900102929432590) (lf 1098955282677628940) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 114852675792889672658419804) (lf 123159665205334)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810727101253877776) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333096278779002888) (lf 122604942622732) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 12396716465226405969936) (lf 765693304540315668) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 8658067569)) (node (node (lf 5033517067) (lf 1135019264605519896) (lf 5033517067) (lf 5033517067)) (node (lf 64324987412517) (lf 122608700391484) (lf 64324987412517) (lf 64324987412517)) (node (lf 51133398229021) (lf 765702103854563364) (lf 51133398229021) (lf 51133398229021)) (lf 3162443)) (node (node (lf 46731190542357) (lf 1135019264605519912) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094074909) (lf 666607518889443336) (lf 4094074909) (lf 4094074909)) (node (lf 15369543845) (lf 828755793951522858) (lf 15369543845) (lf 15369543845)) (lf 13086916632)) (node (node (lf 990878240020267148) (lf 123158724771912) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 50033081294923) (lf 7969660049559096819724) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727329169461) (lf 7248412732) (lf 68727329169461) (lf 68727329169461)) (lf 981884785264377910))) (node (node (node (lf 1409359877) (lf 9298059812248247402512) (lf 1409359877) (lf 1409359877)) (node (lf 7315365931) (lf 1004393987374891044) (lf 7315365931) (lf 7315365931)) (node (lf 64327672045651) (lf 828743702544842772) (lf 64327672045651) (lf 64327672045651)) (lf 3277077)) (node (node (lf 86321394720901) (lf 1134992876326158364) (lf 86321394720901) (lf 86321394720901)) (node (lf 134702322573461) (lf 122608700719172) (lf 134702322573461) (lf 134702322573461)) (node (lf 1008927827197264028) (lf 909817289648865316) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3285391)) (node (node (lf 14429642899) (lf 918829987132964910) (lf 14429642899) (lf 14429642899)) (node (lf 1728707) (lf 747672310303211528) (lf 1728707) (lf 1728707)) (node (lf 131956832239816) (lf 972870985248866346) (lf 131956832239816) (lf 131956832239816)) (lf 927848736091652124)) (node (node (lf 1237135) (lf 123159127425102) (lf 1237135) (lf 1237135)) (node (lf 59928551710789) (lf 765688906493804556) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781975) (lf 7969939303522319876164) (lf 16577781975) (lf 16577781975)) (lf 109964249694280))) (node (node (node (lf 13221666949) (lf 85767544340504) (lf 13221666949) (lf 13221666949)) (node (lf 16040452263) (lf 1004410480183771174) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 8117450179329202356244) (lf 1761367) (lf 1761367)) (lf 3309861)) (node (node (lf 13892722831) (lf 123155771981852) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957927) (lf 122610042732624) (lf 101717107957927) (lf 101717107957927)) (node (lf 843877) (lf 909817291930681380) (lf 843877) (lf 843877)) (lf 3375485)) (node (node (lf 3959660571) (lf 9298059832039456702516) (lf 3959660571) (lf 3959660571)) (node (lf 98531217785703672605851654) (lf 7453313342881852227592) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194347) (lf 9003001997752602951730) (lf 16175194347) (lf 16175194347)) (lf 112161125400616)) (node (node (lf 417827) (lf 1080987070501879898) (lf 417827) (lf 417827)) (node (lf 121509793849541) (lf 7748515293456293724172) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980599003) (lf 1098993765584617552) (lf 16980599003) (lf 16980599003)) (lf 1135019269370642508))) (node (node (node (lf 1122313) (lf 1080962874132037656) (lf 1122313) (lf 1122313)) (node (lf 100617462112403) (lf 122607492366386) (lf 100617462112403) (lf 100617462112403)) (node (lf 123159866687688) (lf 972858890620960788) (lf 123159866687688) (lf 123159866687688)) (lf 3424567)) (node (node (lf 10805715081) (lf 123157382332456) (lf 10805715081) (lf 10805715081)) (node (lf 1515703) (lf 6272523563778688778248) (lf 1515703) (lf 1515703)) (node (lf 1925283) (lf 7969822193439333613606) (lf 1925283) (lf 1925283)) (lf 107212048072720)) (node (node (lf 51131384569869) (lf 918834385179476022) (lf 51131384569869) (lf 51131384569869)) (node (lf 44535120453641) (lf 9002893888271801679880) (lf 44535120453641) (lf 44535120453641)) (node (lf 1974511) (lf 909828287046959160) (lf 1974511) (lf 1974511)) (lf 819754099167117364)) (node (node (lf 30239724216359) (lf 1004423672310235144) (lf 30239724216359) (lf 30239724216359)) (node (lf 999912930287337614) (lf 1098955282677858316) (lf 999912930287337614) (lf 999912930287337614)) (lf 114852675792886373586534460) (lf 131956429316208)))) (node (node (node (node (lf 1335429) (lf 123154966315024) (lf 1335429) (lf 1335429)) (node (lf 7181131819) (lf 1004396185324437524) (lf 7181131819) (lf 7181131819)) (node (lf 120410953375891) (lf 801722101559345172) (lf 120410953375891) (lf 120410953375891)) (lf 3293443)) (node (node (lf 13624254603) (lf 119852807913496) (lf 13624254603) (lf 13624254603)) (node (lf 64325524332597) (lf 122609640030268) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725718556701) (lf 801730898994544676) (lf 68725718556701) (lf 68725718556701)) (lf 3539277)) (node (node (lf 83418980732527781374738436) (lf 131948912214056) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 516155) (lf 6567779555349635563528) (lf 516155) (lf 516155)) (node (lf 1892551) (lf 93463857561642) (lf 1892551) (lf 1892551)) (lf 15033983000)) (node (node (lf 270351) (lf 1080987069293920328) (lf 270351) (lf 270351)) (node (lf 113813212455051) (lf 6272631652368769122316) (lf 113813212455051) (lf 113813212455051)) (node (lf 13724936101521842143284) (lf 1098997064119550012) (lf 13724936101521842143284) (lf 13724936101521842143284)) (lf 1135007172595253302))) (node (node (node (lf 4630618117) (lf 927820693713305616) (lf 4630618117) (lf 4630618117)) (node (lf 7315169293) (lf 122606552842276) (lf 7315169293) (lf 7315169293)) (node (lf 64327135158293) (lf 909808493555843092) (lf 64327135158293) (lf 64327135158293)) (lf 3424537)) (node (node (lf 7526974222789667537028) (lf 1008905283046899740) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134702322458773) (lf 1004418178912763974) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826911) (lf 990882084149493796) (lf 1826911) (lf 1826911)) (lf 3457393)) (node (node (lf 963870385950048390) (lf 123156979941422) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97926090784102505085681668) (lf 6789167505832317108232) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040943819) (lf 9002839868166017318962) (lf 16040943819) (lf 16040943819)) (lf 1080953531236483100)) (node (node (lf 2214830105) (lf 1080987069696573518) (lf 2214830105) (lf 2214830105)) (node (lf 59928551710733) (lf 765688909715030028) (lf 59928551710733) (lf 59928551710733)) (node (lf 2023641) (lf 972885278900027460) (lf 2023641) (lf 2023641)) (lf 1135017068199903304))) (node (node (node (lf 4764803079) (lf 112155286634520) (lf 4764803079) (lf 4764803079)) (node (lf 1433745) (lf 1004421475300212774) (lf 1433745) (lf 1433745)) (node (lf 8191327264458147414166) (lf 9002902902068126203924) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3424553)) (node (node (lf 7600842263877932630150) (lf 1080987066341130268) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669479) (lf 1004421478253002834) (lf 135802102669479) (lf 135802102669479)) (node (lf 106994141370981130044981282) (lf 9002956954059747770404) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473789)) (node (node (lf 10537361547) (lf 9298077846437966217268) (lf 10537361547) (lf 10537361547)) (node (lf 118210990497927) (lf 828737105475076104) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943823) (lf 101162318004280) (lf 16040943823) (lf 16040943823)) (lf 119857706909736)) (node (node (lf 1466531) (lf 1004384089891045384) (lf 1466531) (lf 1466531)) (node (lf 120960038027460) (lf 9002893890470824935436) (lf 120960038027460) (lf 120960038027460)) (node (lf 16846250203) (lf 120953527566416) (lf 16846250203) (lf 16846250203)) (lf 1080977173353726030))) (node (node (node (lf 40134926082057) (lf 123157516566552) (lf 40134926082057) (lf 40134926082057)) (node (lf 8929043885775664726162) (lf 122607492530226) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510733439131) (lf 6272640672762163413028) (lf 121510733439131) (lf 121510733439131)) (lf 3506491)) (node (node (lf 5570453523) (lf 123157516566568) (lf 5570453523) (lf 5570453523)) (node (lf 138001260109979) (lf 7969624018563054534664) (lf 138001260109979) (lf 138001260109979)) (node (lf 8929278100447367282850) (lf 972868784883204134) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 1080971122617221136)) (node (node (lf 85837127663780156267462668) (lf 1080987068085960758) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 48933166948361) (lf 909801898767892488) (lf 48933166948361) (lf 48933166948361)) (node (lf 7718199347) (lf 9002956965054864048184) (lf 7718199347) (lf 7718199347)) (lf 918841538447507508)) (node (node (lf 88859811084653856798556166) (lf 1004392886252634124) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535523156041) (lf 738671706776043540) (lf 44535523156041) (lf 44535523156041)) (lf 16980541660) (lf 702640708586242064)))) (node (node (node (node (lf 1335431) (lf 7600869285471334072336) (lf 1335431) (lf 1335431)) (node (lf 1053944579064422562) (lf 1004410478975811604) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1089988771729391762) (lf 9002812830075578630164) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3375377)) (node (node (lf 7453250302387237781643) (lf 123159664312344) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538661720085) (lf 14966161468) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709890977949) (lf 828752495416639524) (lf 123709890977949) (lf 123709890977949)) (lf 3244369)) (node (node (lf 85771907383428) (lf 138553498501160) (lf 85771907383428) (lf 85771907383428)) (node (lf 1507488) (lf 7305649318299359805448) (lf 1507488) (lf 1507488)) (node (lf 16577781959) (lf 882798990822244394) (lf 16577781959) (lf 16577781959)) (lf 810737553593761820)) (node (node (lf 86441664369572614215221262) (lf 1008919579919499340) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058123378647646346) (lf 7453223273088327909388) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16980549813) (lf 7969885260326791331908) (lf 16980549813) (lf 16980549813)) (lf 123157785894970))) (node (node (node (lf 9463472261) (lf 1080943082922999824) (lf 9463472261) (lf 9463472261)) (node (lf 1351139265865875468) (lf 122606553006116) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 64327403610181) (lf 990873288056471572) (lf 64327403610181) (lf 64327403610181)) (lf 3440925)) (node (node (lf 918820095555379332) (lf 900805693018800156) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1098977826827436180) (lf 1099000917913403462) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1843423) (lf 7453367401470543560740) (lf 1843423) (lf 1843423)) (lf 3178869)) (node (node (lf 48932092911641) (lf 7527091336166825705524) (lf 48932092911641) (lf 48932092911641)) (node (lf 112713432342661) (lf 765686708812726280) (lf 112713432342661) (lf 112713432342661)) (node (lf 15772246187) (lf 990889780730888242) (lf 15772246187) (lf 15772246187)) (lf 95668450738216)) (node (node (lf 1319069) (lf 123159932780628) (lf 1319069) (lf 1319069)) (node (lf 59929625501773) (lf 7969822179145682452492) (lf 59929625501773) (lf 59929625501773)) (node (lf 16443449529) (lf 1098986069003436100) (lf 16443449529) (lf 16443449529)) (lf 112161125466188))) (node (node (node (lf 11208302727) (lf 138546786926616) (lf 11208302727) (lf 11208302727)) (node (lf 16107552912) (lf 1004400584847409194) (lf 16107552912) (lf 16107552912)) (node (lf 1777753) (lf 945837291111841812) (lf 1777753) (lf 1777753)) (lf 3391789)) (node (node (lf 10035389073414974177288) (lf 95663149137960) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1107986125593821334) (lf 122610042896472) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1876163) (lf 9003001990056021557284) (lf 1876163) (lf 1876163)) (lf 95668450910254)) (node (node (lf 14698111123) (lf 1135006070466052148) (lf 14698111123) (lf 14698111123)) (node (lf 8486430125394151096454) (lf 972852292208787464) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040714415) (lf 7748515317645549535288) (lf 16040714415) (lf 16040714415)) (lf 131954482479144)) (node (node (lf 6778331173) (lf 1004403881100640264) (lf 6778331173) (lf 6778331173)) (node (lf 120960037978252) (lf 909804097791148044) (lf 120960037978252) (lf 120960037978252)) (node (lf 2072701) (lf 9002984000946279481426) (lf 2072701) (lf 2072701)) (lf 15033983060))) (node (node (node (lf 79174032212100) (lf 918844280247222296) (lf 79174032212100) (lf 79174032212100)) (node (lf 33538930286643) (lf 1099000916571226162) (lf 33538930286643) (lf 33538930286643)) (node (lf 9224371956933029675210) (lf 7969741127546529169444) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195205)) (node (node (lf 14161191059) (lf 918844280247222312) (lf 14161191059) (lf 14161191059)) (node (lf 137451504287898) (lf 6567707497755597504520) (lf 137451504287898) (lf 137451504287898)) (node (lf 7852564549) (lf 7969876236634862157862) (lf 7852564549) (lf 7852564549)) (lf 13086556184)) (node (node (lf 121506572230797) (lf 1080966172667183162) (lf 121506572230797) (lf 121506572230797)) (node (lf 14564270279) (lf 9002956938666584981512) (lf 14564270279) (lf 14564270279)) (node (lf 16443662515) (lf 1098979471933669432) (lf 16443662515) (lf 16443662515)) (lf 123158390014004)) (node (node (lf 1035923583015338118) (lf 1004403881369075724) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535523123217) (lf 738671709997269012) (lf 44535523123217) (lf 44535523123217)) (lf 974959) (lf 927820693310210064))))) (node (node (node (node (node (lf 286725) (lf 7526974222785304559632) (lf 286725) (lf 286725)) (node (lf 31338833158153) (lf 1004418175020449804) (lf 31338833158153) (lf 31338833158153)) (node (lf 62127843385361) (lf 7748380189865518874644) (lf 62127843385361) (lf 62127843385361)) (lf 2023663)) (node (node (lf 109960827576452) (lf 981896874993221656) (lf 109960827576452) (lf 109960827576452)) (node (lf 33538661834773) (lf 1004421476508172344) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725718605909) (lf 765702101975515172) (lf 68725718605909) (lf 68725718605909)) (lf 3162439)) (node (node (lf 14161436819) (lf 112155823800360) (lf 14161436819) (lf 14161436819)) (node (lf 4094124061) (lf 7748299118475156291592) (lf 4094124061) (lf 4094124061)) (node (lf 1876133) (lf 972868786225610790) (lf 1876133) (lf 1876133)) (lf 112161125400600)) (node (node (lf 720662262378037388) (lf 9298077857433082495048) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14564270217) (lf 7231790286609372577804) (lf 14564270217) (lf 14564270217)) (node (lf 16309182643) (lf 108857020432444) (lf 16309182643) (lf 16309182643)) (lf 900827140072210486))) (node (node (node (lf 1335443) (lf 7527172381168909221904) (lf 1335443) (lf 1335443)) (node (lf 2885984269) (lf 1004423673115541524) (lf 2885984269) (lf 2885984269)) (node (lf 64327403610195) (lf 828743700665794580) (lf 64327403610195) (lf 64327403610195)) (lf 3522833)) (node (node (lf 5167620109) (lf 85767544438812) (lf 5167620109) (lf 5167620109)) (node (lf 101716973740181) (lf 1004418178778546244) (lf 101716973740181) (lf 101716973740181)) (node (lf 139103322218653) (lf 828752498637864996) (lf 139103322218653) (lf 139103322218653)) (lf 3514795)) (node (node (lf 3691192343) (lf 7527172397661583638574) (lf 3691192343) (lf 3691192343)) (node (lf 1614019) (lf 6567788562548890320904) (lf 1614019) (lf 1614019)) (node (lf 1974501) (lf 972870983906623530) (lf 1974501) (lf 1974501)) (lf 900827138327379996)) (node (node (lf 1269911) (lf 1008926176989364300) (lf 1269911) (lf 1269911)) (node (lf 59928820162635) (lf 747674507984289804) (lf 59928820162635) (lf 59928820162635)) (node (lf 2023639) (lf 990899676335702084) (lf 2023639) (lf 2023639)) (lf 918844286085726280))) (node (node (node (lf 11074117765) (lf 1135030261064368144) (lf 11074117765) (lf 11074117765)) (node (lf 11745452199) (lf 1099000915631702052) (lf 11745452199) (lf 11745452199)) (node (lf 64327672045589) (lf 882786896194338836) (lf 64327672045589) (lf 64327672045589)) (lf 3490079)) (node (node (lf 9731956875) (lf 1008918477186629660) (lf 9731956875) (lf 9731956875)) (node (lf 65424633258023) (lf 122609103372362) (lf 65424633258023) (lf 65424633258023)) (node (lf 1013431976714764448) (lf 891802891542118436) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3449251)) (node (node (lf 84628054252196339615170568) (lf 900818887158333492) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1026932878448541828) (lf 828737102253850632) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584211023) (lf 1098976173398556722) (lf 7584211023) (lf 7584211023)) (lf 102265520603176)) (node (node (lf 303139) (lf 1008926177660452950) (lf 303139) (lf 303139)) (node (lf 59928551661581) (lf 76973062193164) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389615675) (lf 1098989367538319434) (lf 8389615675) (lf 8389615675)) (lf 1080976071694614604))) (node (node (node (lf 13355901063) (lf 918833285130780696) (lf 13355901063) (lf 13355901063)) (node (lf 92487031301390908245950482) (lf 122606955888682) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101272279) (lf 8117513229723985657876) (lf 15101272279) (lf 15101272279)) (lf 3440943)) (node (node (lf 9731956873) (lf 918833285130780712) (lf 9731956873) (lf 9731956873)) (node (lf 31339638497305) (lf 5460866824533992112136) (lf 31339638497305) (lf 31339638497305)) (node (lf 1892515) (lf 765703203366191142) (lf 1892515) (lf 1892515)) (lf 918823943845543952)) (node (node (lf 33537050976269) (lf 9298239976024551850036) (lf 33537050976269) (lf 33537050976269)) (node (lf 48933166964805) (lf 7748515291257270468616) (lf 48933166964805) (lf 48933166964805)) (node (lf 13577380161132323242064) (lf 7969885253729721565240) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 837765199141748782)) (node (node (lf 1026919682161262724) (lf 122604673957896) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 131405532717255) (lf 9002956940865608237068) (lf 131405532717255) (lf 131405532717255)) (lf 114852675792889672658419772) (lf 123159933640794)))) (node (node (node (node (lf 1106053) (lf 819734300642836496) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 1099000914021089292) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 765693305882492948) (lf 1728595) (lf 1728595)) (lf 3162371)) (node (node (lf 9597722763) (lf 113255335444504) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412501) (lf 122608834625596) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725718605853) (lf 6789203550022498926628) (lf 68725718605853) (lf 68725718605853)) (lf 3195211)) (node (node (lf 46732801155093) (lf 123159127375912) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107765) (lf 9002677715489687502856) (lf 8389107765) (lf 8389107765)) (node (lf 6912794663) (lf 7969822195638356869162) (lf 6912794663) (lf 6912794663)) (lf 117658683621400)) (node (node (lf 990879889489035404) (lf 1135017065582329928) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 50032947060747) (lf 666609717912698892) (lf 50032947060747) (lf 50032947060747)) (node (lf 13724936101522781798452) (lf 134148203872316) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 123157517459510))) (node (node (node (lf 2483101701) (lf 7600977371862391160848) (lf 2483101701) (lf 2483101701)) (node (lf 7315218445) (lf 1004396186398179364) (lf 7315218445) (lf 7315218445)) (node (lf 51132995624981) (lf 9002839851673342902292) (lf 51132995624981) (lf 51132995624981)) (lf 3326229)) (node (node (lf 112709673787525) (lf 783712102706954268) (lf 112709673787525) (lf 112709673787525)) (node (lf 101716973625493) (lf 1099000917779185732) (lf 101716973625493) (lf 101716973625493)) (node (lf 1135030266232520860) (lf 90165322678308) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3375473)) (node (node (lf 12282159239) (lf 927837186387722286) (lf 12282159239) (lf 12282159239)) (node (lf 1613893) (lf 7969741112153366380552) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 990885383758381098) (lf 7315742795) (lf 7315742795)) (lf 107212853379100)) (node (node (lf 1826967) (lf 1080977167783460942) (lf 1826967) (lf 1826967)) (node (lf 42336231399437) (lf 7231889365801174908940) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577650871) (lf 8117513256112264724548) (lf 16577650871) (lf 16577650871)) (lf 963880284506996808))) (node (node (node (lf 13221798021) (lf 123155771523096) (lf 13221798021) (lf 13221798021)) (node (lf 131403384971431) (lf 1004413778718703654) (lf 131403384971431) (lf 131403384971431)) (node (lf 48934106587207) (lf 882786898073387028) (lf 48934106587207) (lf 48934106587207)) (lf 3326245)) (node (node (lf 13892706443) (lf 1080949679992766492) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957911) (lf 122610311200848) (lf 101717107957911) (lf 101717107957911)) (node (lf 876647) (lf 972867685371740196) (lf 876647) (lf 876647)) (lf 3391869)) (node (node (lf 6107144219) (lf 918833285667848244) (lf 6107144219) (lf 6107144219)) (node (lf 98531217821732469624815622) (lf 828737103596027912) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175194343) (lf 882806686598266936) (lf 16175194343) (lf 16175194343)) (lf 112163272884264)) (node (node (lf 1351843) (lf 1135030266030424154) (lf 1351843) (lf 1351843)) (node (lf 112713566560397) (lf 7969876222341210996748) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980598971) (lf 990910671452045392) (lf 16980598971) (lf 16980598971)) (lf 113262784577614))) (node (node (node (lf 22541666230281) (lf 1135006070465789976) (lf 22541666230281) (lf 22541666230281)) (node (lf 133603213615283) (lf 1004410480989077554) (lf 133603213615283) (lf 133603213615283)) (node (lf 51133398278219) (lf 9002983966861419020308) (lf 51133398278219) (lf 51133398278219)) (lf 3473719)) (node (node (lf 720655664502898824) (lf 1080962874132037672) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1515701) (lf 6789032397843495747592) (lf 1515701) (lf 1515701)) (node (lf 1990851) (lf 828753598149492774) (lf 1990851) (lf 1990851)) (lf 981891930814890000)) (node (node (lf 85837127537679366701088780) (lf 123157516812342) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 48933166964745) (lf 891787498379329544) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990771) (lf 972878680488017976) (lf 1990771) (lf 1990771)) (lf 878301994975412276)) (node (node (lf 30239321546759) (lf 122604674187272) (lf 30239321546759) (lf 30239321546759)) (node (lf 1071978770998050958) (lf 6125057704176870785044) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 139105067245789) (lf 138553498820732)))) (node (node (node (node (lf 1597573) (lf 1080943082922639376) (lf 1597573) (lf 1597573)) (node (lf 102816082649227) (lf 1004400583371014164) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361344659) (lf 7231925398996240449556) (lf 133605361344659) (lf 133605361344659)) (lf 3178761)) (node (node (lf 11476787339) (lf 15033073688) (lf 11476787339) (lf 11476787339)) (node (lf 31339638464533) (lf 122610042732604) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725718491165) (lf 7969795170742057713700) (lf 68725718491165) (lf 68725718491165)) (lf 3359055)) (node (node (lf 83418980840614172431630340) (lf 138546787287080) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 516151) (lf 6789140484234552836104) (lf 516151) (lf 516151)) (node (lf 1892519) (lf 972870983906459690) (lf 1892519) (lf 1892519)) (lf 89620666974236)) (node (node (lf 221199) (lf 1135030264822464584) (lf 221199) (lf 221199)) (node (lf 8634058124478226456770) (lf 6789140486433576091660) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16980549875) (lf 120953527566396) (lf 16980549875) (lf 16980549875)) (lf 1135014320695902262))) (node (node (node (lf 2483200005) (lf 1008919575892967440) (lf 2483200005) (lf 2483200005)) (node (lf 7315365901) (lf 1004410480049553444) (lf 7315365901) (lf 7315365901)) (node (lf 51133264076869) (lf 81369229656084) (lf 51133264076869) (lf 51133264076869)) (lf 3473689)) (node (node (lf 918813498284261508) (lf 8855247889082935050268) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 828761849185206420) (lf 1004421477447696454) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 778331) (lf 90167201726500) (lf 778331) (lf 778331)) (lf 3482023)) (node (node (lf 31337759285257) (lf 1080959575597416494) (lf 31337759285257) (lf 31337759285257)) (node (lf 97926681079912863791333380) (lf 765686707470549000) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943787) (lf 882803388063383602) (lf 16040943787) (lf 16040943787)) (lf 1080971123422527516)) (node (node (lf 2214830097) (lf 1135030265225117774) (lf 2214830097) (lf 2214830097)) (node (lf 51132727140421) (lf 828739301277106188) (lf 51132727140421) (lf 51132727140421)) (node (lf 2023609) (lf 9002983993249698086980) (lf 2023609) (lf 2023609)) (lf 1135017070347386952))) (node (node (node (lf 4765048839) (lf 5637472280) (lf 4765048839) (lf 4765048839)) (node (lf 1974447) (lf 1004423674323501094) (lf 1974447) (lf 1974447)) (node (lf 9076798002144061571222) (lf 7748542319452104507412) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3457321)) (node (node (lf 1187857) (lf 1135030261869674524) (lf 1187857) (lf 1187857)) (node (lf 1107986675685277862) (lf 1004423677276291154) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1892581) (lf 972867686713983012) (lf 1892581) (lf 1892581)) (lf 3539325)) (node (node (lf 12550643867) (lf 1008919578308886580) (lf 12550643867) (lf 12550643867)) (node (lf 118211393151111) (lf 9002839845076273135624) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943791) (lf 1098979471933276216) (lf 16040943791) (lf 16040943791)) (lf 15033720872)) (node (node (lf 1351717) (lf 1004392885984198664) (lf 1351717) (lf 1351717)) (node (lf 990904631520952460) (lf 909804095912099852) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16846250171) (lf 1098999263142838352) (lf 16846250171) (lf 16846250171)) (lf 1135020368882270286))) (node (node (node (lf 79791760605864921497911300) (lf 918836583665713176) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8929061900174174208146) (lf 1004418177570586674) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003542139083) (lf 6789149506826970382372) (lf 138003542139083) (lf 138003542139083)) (lf 3350935)) (node (node (lf 10134659219) (lf 1080963973643681832) (lf 10134659219) (lf 10134659219)) (node (lf 138001260044443) (lf 8117197971152999383048) (lf 138001260044443) (lf 138001260044443)) (node (lf 7852630117) (lf 91266713354278) (lf 7852630117) (lf 7852630117)) (lf 1134996725959720976)) (node (node (lf 85837127663781805736230924) (lf 1135030263614505014) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 48933703852041) (lf 972852292208951304) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577896691) (lf 972878681830260792) (lf 16577896691) (lf 16577896691)) (lf 927848737702264884)) (node (node (lf 127005875364007) (lf 1004393985764278284) (lf 127005875364007) (lf 127005875364007)) (node (lf 62127843434573) (lf 7231862348601457147924) (lf 62127843434573) (lf 62127843434573)) (lf 1056891) (lf 79167521751056)))) (node (node (node (node (lf 1597575) (lf 810727103401459728) (lf 1597575) (lf 1597575)) (node (lf 1053937981793255562) (lf 1004411578487455764) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1089990970752647314) (lf 828743699323617300) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 3408145)) (node (node (lf 1155085) (lf 131956428636184) (lf 1155085) (lf 1155085)) (node (lf 64325524299813) (lf 134155384815676) (lf 64325524299813) (lf 64325524299813)) (node (lf 121510733389981) (lf 7305739405685070168100) (lf 121510733389981) (lf 121510733389981)) (lf 3162451)) (node (node (lf 98966516703378) (lf 1135039055815114792) (lf 98966516703378) (lf 98966516703378)) (node (lf 565315) (lf 738665111048454152) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 7969876238833885413418) (lf 16577781927) (lf 16577781927)) (lf 878300893853155356)) (node (node (lf 1319067) (lf 123158993207372) (lf 1319067) (lf 1319067)) (node (lf 8634058124478159274122) (lf 738667310071709708) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443547829) (lf 909834882237677636) (lf 16443547829) (lf 16443547829)) (lf 1080966176089964602))) (node (node (node (lf 10000343173) (lf 1134986279256752144) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 1004418176631062564) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 81371108704276) (lf 48933972254741) (lf 48933972254741)) (lf 3473693)) (node (node (lf 1171471) (lf 1008916278163341340) (lf 1171471) (lf 1171471)) (node (lf 1098979476296204436) (lf 122609103142986) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1827035) (lf 882795692287361060) (lf 1827035) (lf 1827035)) (lf 3277173)) (node (node (lf 48932092846089) (lf 819754093865517108) (lf 48932092846089) (lf 48932092846089)) (node (lf 1026932878649893058) (lf 7969759126551875895304) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 68727060930637) (lf 97863783120946) (lf 68727060930637) (lf 68727060930637)) (lf 107214061027368)) (node (node (lf 15100813469) (lf 1080983764853276756) (lf 15100813469) (lf 15100813469)) (node (lf 51132727140365) (lf 828739304498331660) (lf 51132727140365) (lf 51132727140365)) (node (lf 1777849) (lf 972886377069412422) (lf 1777849) (lf 1777849)) (lf 112163272949836))) (node (node (node (lf 13355786375) (lf 918829986595848216) (lf 13355786375) (lf 13355786375)) (node (lf 1466419) (lf 1004410480452206634) (lf 1466419) (lf 1466419)) (node (lf 48934106603593) (lf 990873288056635412) (lf 48934106603593) (lf 48934106603593)) (lf 3440941)) (node (node (lf 10035389081661512728588) (lf 123156979630120) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1515577) (lf 1099000919121363032) (lf 1515577) (lf 1515577)) (node (lf 1876131) (lf 1098968476817391652) (lf 1876131) (lf 1876131)) (lf 107212047581200)) (node (node (lf 14698373275) (lf 1008923976355463220) (lf 14698373275) (lf 14698373275)) (node (lf 8486466154191170060422) (lf 990866690986704904) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8855513644349823500462) (lf 7969876246530466807864) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 138549404860456)) (node (node (lf 88255274414891845003001860) (lf 122604673794056) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1695823) (lf 972854491232206860) (lf 1695823) (lf 1695823)) (node (lf 68727329366077) (lf 9003002015344788996178) (lf 68727329366077) (lf 68727329366077)) (lf 131948912214051))) (node (node (node (lf 900799099506311300) (lf 109956800512024) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 31339638579237) (lf 122607895019576) (lf 31339638579237) (lf 31339638579237)) (node (lf 8191345281055680184474) (lf 747687705345048612) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3227973)) (node (node (lf 12013723795) (lf 109956800512040) (lf 12013723795) (lf 12013723795)) (node (lf 137451504222362) (lf 6789068426640514777096) (lf 137451504222362) (lf 137451504222362)) (node (lf 7852564517) (lf 9002893904764476096550) (lf 7852564517) (lf 7852564517)) (lf 95668450738200)) (node (node (lf 88521223348365) (lf 1008926175781404730) (lf 88521223348365) (lf 88521223348365)) (node (lf 13490512009) (lf 972852293551194120) (lf 13490512009) (lf 13490512009)) (node (lf 16577880275) (lf 107757508788284) (lf 16577880275) (lf 16577880275)) (lf 1080971125033140276)) (node (node (lf 1035927981061849222) (lf 122604942229516) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62127843434513) (lf 9002749779680795328532) (lf 62127843434513) (lf 62127843434513)) (lf 115457138689183988937637950) (lf 79170474541072))))) (node (node (node (node (node (lf 90119) (lf 702640712344371216) (lf 90119) (lf 90119)) (node (lf 10920724715757726105608) (lf 1004421473555382284) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12396576851988690042896) (lf 9002758786880050085908) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2023647)) (node (node (lf 1006739467) (lf 123158993141784) (lf 1006739467) (lf 1006739467)) (node (lf 64325524299827) (lf 122607895412792) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133398294557) (lf 7969759141945038684196) (lf 51133398294557) (lf 51133398294557)) (lf 3211591)) (node (node (lf 1220629) (lf 123158993141800) (lf 1220629) (lf 1220629)) (node (lf 8389107771) (lf 7969660047360073564168) (lf 8389107771) (lf 8389107771)) (node (lf 16443547845) (lf 801734196187250730) (lf 16443547845) (lf 16443547845)) (lf 112163272884248)) (node (node (lf 990879889489084564) (lf 927851480038883400) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 972888033719779464) (lf 666609716033650700) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9224480056519836713138) (lf 118753162035260) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 918841538581725238))) (node (node (node (lf 1597587) (lf 900799095949033488) (lf 1597587) (lf 1597587)) (node (lf 7315218469) (lf 122605479493652) (lf 7315218469) (lf 7315218469)) (node (lf 48933972369429) (lf 7748461254658811691028) (lf 48933972369429) (lf 48933972369429)) (lf 3178773)) (node (node (lf 86321394720907) (lf 123155771621404) (lf 86321394720907) (lf 86321394720907)) (node (lf 99517816152213) (lf 1004421477313478724) (lf 99517816152213) (lf 99517816152213)) (node (lf 139103053652125) (lf 9002839860469435924516) (lf 139103053652125) (lf 139103053652125)) (lf 3162467)) (node (node (lf 5838675991) (lf 900815588623450158) (lf 5838675991) (lf 5838675991)) (node (lf 1630403) (lf 6789149491433807593480) (lf 1630403) (lf 1630403)) (node (lf 1876169) (lf 93465736773674) (lf 1876169) (lf 1876169)) (lf 918823944650850332)) (node (node (lf 1269903) (lf 1080987069562355788) (lf 1269903) (lf 1269903)) (node (lf 44535388921869) (lf 7969741114352389636108) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023607) (lf 107759387934788) (lf 2023607) (lf 2023607)) (lf 918844288233209928))) (node (node (node (lf 13221601413) (lf 85764591550488) (lf 13221601413) (lf 13221601413)) (node (lf 11745452175) (lf 1004396186532397094) (lf 11745452175) (lf 11745452175)) (node (lf 64327135043605) (lf 7748515297854340235284) (lf 64327135043605) (lf 64327135043605)) (lf 3195173)) (node (node (lf 9731956871) (lf 8855355975473992138780) (lf 9731956871) (lf 9731956871)) (node (lf 93694038668630720082395158) (lf 1099000918181838922) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709958095008) (lf 7969885242734605287460) (lf 123709958095008) (lf 123709958095008)) (lf 3187075)) (node (node (lf 84628054252200188107210760) (lf 1008916279773954100) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1630279) (lf 7231952413996934955016) (lf 1630279) (lf 1630279)) (node (lf 7584210991) (lf 972875383295377458) (lf 7584210991) (lf 7584210991)) (lf 107214866432040)) (node (node (lf 319523) (lf 1080987070233444438) (lf 319523) (lf 319523)) (node (lf 59929625468941) (lf 7453367388276404027404) (lf 59929625468941) (lf 59929625468941)) (node (lf 16980599027) (lf 972892974139195472) (lf 16980599027) (lf 16980599027)) (lf 1080976073842098252))) (node (node (node (lf 13356032135) (lf 98961684070424) (lf 13356032135) (lf 13356032135)) (node (lf 92487031319405306755432466) (lf 1099000916034355242) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14564384969) (lf 9002956945263654748180) (lf 14564384969) (lf 14564384969)) (lf 3457327)) (node (node (lf 9731940489) (lf 98961684070440) (lf 9731940489) (lf 9731940489)) (node (lf 12416639157) (lf 6051162634893771505672) (lf 12416639157) (lf 12416639157)) (node (lf 1990891) (lf 828753594928267302) (lf 1990891) (lf 1990891)) (lf 918841536031588368)) (node (node (lf 51129237020685) (lf 7527172402059630149686) (lf 51129237020685) (lf 51129237020685)) (node (lf 40136939708425) (lf 7969876220142187741192) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657395039200723024) (lf 891813888537444408) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 900827139535339566)) (node (node (lf 1026919682161262724) (lf 1004418174752014344) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 113813078204559) (lf 972854492574449676) (lf 113813078204559) (lf 113813078204559)) (lf 114852675792889672121417788) (lf 1080983770423492698)))) (node (node (node (node (lf 1138821) (lf 918813493921382416) (lf 1138821) (lf 1138821)) (node (lf 3959808043) (lf 1004392886789505044) (lf 3959808043) (lf 3959808043)) (node (lf 50033618231379) (lf 7969759133148945661972) (lf 50033618231379) (lf 50033618231379)) (lf 3187075)) (node (node (lf 10403029131) (lf 123159127375896) (lf 10403029131) (lf 10403029131)) (node (lf 33538930286629) (lf 122609103093820) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725718556749) (lf 801730897652367396) (lf 68725718556749) (lf 68725718556749)) (lf 3391821)) (node (node (lf 46732801187861) (lf 119852807913512) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723570810909) (lf 6125057697579801018376) (lf 68723570810909) (lf 68723570810909)) (node (lf 1958119) (lf 828755797172748330) (lf 1958119) (lf 1958119)) (lf 117660831105048)) (node (node (lf 270363) (lf 1008923977697640520) (lf 270363) (lf 270363)) (node (lf 99740291179273090748661770) (lf 9002677717688710758412) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13724904574675183108148) (lf 1098993765584617532) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 123158390030390))) (node (node (node (lf 4630585349) (lf 918813494458548240) (lf 4630585349) (lf 4630585349)) (node (lf 4093943821) (lf 1004400584444756004) (lf 4093943821) (lf 4093943821)) (node (lf 64327135158341) (lf 882786895388966932) (lf 64327135158341) (lf 64327135158341)) (lf 3375385)) (node (node (lf 112710479126669) (lf 7527082315773431414812) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702591025317) (lf 1004413780866187334) (lf 134702591025317) (lf 134702591025317)) (node (lf 9298167940976811278492) (lf 945846087204700196) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3408241)) (node (node (lf 14429642887) (lf 963865983540953134) (lf 14429642887) (lf 14429642887)) (node (lf 46734412161093) (lf 747672312182259720) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315742763) (lf 828760191998033970) (lf 7315742763) (lf 7315742763)) (lf 123156242333724)) (node (node (lf 1826959) (lf 1008923978100293710) (lf 1826959) (lf 1826959)) (node (lf 59929625469003) (lf 765688907835981836) (lf 59929625469003) (lf 59929625469003)) (node (lf 2023669) (lf 9002956971651933814852) (lf 2023669) (lf 2023669)) (lf 981894683016511560))) (node (node (node (lf 7231862348606289805445) (lf 98959536488472) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131403384971407) (lf 122606687223846) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038939215052822) (lf 9002893894868871446548) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3162407)) (node (node (lf 13892706439) (lf 1134992876326518812) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669491) (lf 14966161488) (lf 135802102669491) (lf 135802102669491)) (node (lf 942183) (lf 90167201890340) (lf 942183) (lf 942183)) (lf 3416479)) (node (node (lf 6107389979) (lf 1008918478797242420) (lf 6107389979) (lf 6107389979)) (node (lf 118211393167559) (lf 7969822176946659196936) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175194319) (lf 101160438956088) (lf 16175194319) (lf 16175194319)) (lf 113260637044776)) (node (node (lf 1368227) (lf 1135039062526099568) (lf 1368227) (lf 1368227)) (node (lf 121509793849485) (lf 8117450174931155845132) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846315739) (lf 118754504278096) (lf 16846315739) (lf 16846315739)) (lf 123159128072270))) (node (node (node (lf 40133852274697) (lf 900819985864507416) (lf 40133852274697) (lf 40133852274697)) (node (lf 6863008549520194945170) (lf 1004411580500721714) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 121510733439179) (lf 9003001981259928535060) (lf 121510733439179) (lf 121510733439179)) (lf 3359035)) (node (node (lf 3422724115) (lf 1135006070465789992) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550600218) (lf 630578718649188360) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990819) (lf 882796790993616934) (lf 1990819) (lf 1990819)) (lf 123156242235408)) (node (node (lf 85837127663781805736280084) (lf 1080963973643927606) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 48933703852101) (lf 7969885227341442498568) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852679251) (lf 101162318168120) (lf 7852679251) (lf 7852679251)) (lf 837768497676632116)) (node (node (lf 56628540153895) (lf 1099000913752653832) (lf 56628540153895) (lf 56628540153895)) (node (lf 1071978770998018190) (lf 6567779561946705330196) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16980590836) (lf 1135039058432458864)))) (node (node (node (node (lf 1138823) (lf 783705505637187600) (lf 1138823) (lf 1138823)) (node (lf 129205167055019) (lf 1004403881905946644) (lf 129205167055019) (lf 129205167055019)) (node (lf 1089990970954113218) (lf 801722102901522452) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 3211529)) (node (node (lf 11476885643) (lf 131948912214040) (lf 11476885643) (lf 11476885643)) (node (lf 64325255864357) (lf 122610311200828) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709890977997) (lf 8117369123332002562084) (lf 123709890977997) (lf 123709890977997)) (lf 3490127)) (node (node (lf 83418980840616371454885892) (lf 123159664312360) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 516143) (lf 738665109706276872) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 990885382684377130) (lf 16040911047) (lf 16040911047)) (lf 107212853018652)) (node (node (lf 188431) (lf 9298239987019668127816) (lf 188431) (lf 188431)) (node (lf 8043708269824413548682) (lf 738667308729532428) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16443662517) (lf 1098999263142838332) (lf 16443662517) (lf 16443662517)) (lf 900827140340645946))) (node (node (node (lf 4630683653) (lf 963849490866536464) (lf 4630683653) (lf 4630683653)) (node (lf 1351139265865924644) (lf 1004411579561197604) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 64327672078421) (lf 945837291111677972) (lf 64327672078421) (lf 64327672078421)) (lf 3490073)) (node (node (lf 918820095555379338) (lf 9297969746852769595420) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1098979476296319140) (lf 1004423676470984774) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 778327) (lf 1098968476816998436) (lf 778327) (lf 778327)) (lf 3506545)) (node (node (lf 48929945329673) (lf 1135002771931168814) (lf 48929945329673) (lf 48929945329673)) (node (lf 97926681115941660810297348) (lf 7231889363602151653384) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16846250187) (lf 97861904072754) (lf 16846250187) (lf 16846250187)) (lf 1134996726765027356)) (node (node (lf 2214797329) (lf 123159664312404) (lf 2214797329) (lf 2214797329)) (node (lf 59928820162629) (lf 7231952416195958210572) (lf 59928820162629) (lf 59928820162629)) (node (lf 2007257) (lf 990899677409542212) (lf 2007257) (lf 2007257)) (lf 927853684363739212))) (node (node (node (lf 9597689991) (lf 15032713240) (lf 9597689991) (lf 9597689991)) (node (lf 16174669969) (lf 122606687453222) (lf 16174669969) (lf 16174669969)) (node (lf 9076798002144061472918) (lf 7969903248337021779988) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3506473)) (node (node (lf 44531361882121) (lf 810743593928343592) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107986675685277846) (lf 122609640243282) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1925349) (lf 9002983975657512042532) (lf 1925349) (lf 1925349)) (lf 3359103)) (node (node (lf 14698127515) (lf 123157382594612) (lf 14698127515) (lf 14698127515)) (node (lf 8486466157489772093634) (lf 882780298319200264) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911055) (lf 7305793459875714990136) (lf 16040911055) (lf 16040911055)) (lf 15033983016)) (node (node (lf 3557105701) (lf 1004393985495842824) (lf 3557105701) (lf 3557105701)) (node (lf 112713499443340) (lf 7969903243938975268876) (lf 112713499443340) (lf 112713499443340)) (node (lf 16846119099) (lf 134148204101712) (lf 16846119099) (lf 16846119099)) (lf 117660831105108))) (node (node (node (lf 79791760605869319544422404) (lf 102260219002904) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8929061901273685835922) (lf 1004423675128807474) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407855819) (lf 747687702123823140) (lf 138003407855819) (lf 138003407855819)) (lf 3547567)) (node (node (lf 10403094675) (lf 1135007169977434152) (lf 10403094675) (lf 10403094675)) (node (lf 102816283967642) (lf 630578721870413832) (lf 102816283967642) (lf 102816283967642)) (node (lf 7315693637) (lf 1098969576328626214) (lf 7315693637) (lf 7315693637)) (lf 1135014318145765392)) (node (node (lf 86322065875085) (lf 1008916280176607290) (lf 86322065875085) (lf 86322065875085)) (node (lf 119310502125765) (lf 74774039101448) (lf 119310502125765) (lf 119310502125765)) (node (lf 16846332147) (lf 990893080339775544) (lf 16846332147) (lf 16846332147)) (lf 981891933230809140)) (node (node (lf 819750800901554310) (lf 1004396184787566604) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535523155985) (lf 738671708118220820) (lf 44535523155985) (lf 44535523155985)) (lf 1056879) (lf 810727101253746704)))) (node (node (node (node (lf 1204363) (lf 1008905282241593360) (lf 1204363) (lf 1204363)) (node (lf 1053944578863022218) (lf 1004413777510744084) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8929206034056095482002) (lf 7231952420594004721684) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3440913)) (node (node (lf 1946263563) (lf 138553498501144) (lf 1946263563) (lf 1946263563)) (node (lf 64325524299797) (lf 1004411581708681284) (lf 64325524299797) (lf 64325524299797)) (node (lf 139103053766813) (lf 828752496758816804) (lf 139103053766813) (lf 139103053766813)) (lf 3391829)) (node (node (lf 98966046916740) (lf 7379508373079091216430) (lf 98966046916740) (lf 98966046916740)) (node (lf 581699) (lf 7969732104954111623176) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 882798992701292586) (lf 15503777959) (lf 15503777959)) (lf 819744752848519196)) (node (node (lf 1319063) (lf 1080976068271833164) (lf 1319063) (lf 1319063)) (node (lf 1679437) (lf 7969732107153134878732) (lf 1679437) (lf 1679437)) (node (lf 1135041812513980596) (lf 8117477227315245695044) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 1080971125435793466))) (node (node (node (lf 11074084997) (lf 1008923973939544080) (lf 11074084997) (lf 11074084997)) (node (lf 11142328850567594852390) (lf 1004421475165995044) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327403610133) (lf 1098959680723976212) (lf 64327403610133) (lf 64327403610133)) (lf 3490077)) (node (node (lf 3154255887) (lf 7600977378459460927516) (lf 3154255887) (lf 3154255887)) (node (lf 1499191) (lf 1004418179181199434) (lf 1499191) (lf 1499191)) (node (lf 1827031) (lf 7969876235535350530084) (lf 1827031) (lf 1827031)) (lf 3309941)) (node (node (lf 84626873552489231146975240) (lf 1008906384169156660) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 918844288368394372) (lf 765686710691774472) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8389533805) (lf 1098976173398392882) (lf 8389533805) (lf 8389533805)) (lf 98966985670696)) (node (node (lf 1319057) (lf 131956428636244) (lf 1319057) (lf 1319057)) (node (lf 59928820162573) (lf 882782497342455820) (lf 59928820162573) (lf 59928820162573)) (node (lf 135256306548920) (lf 972888576092667978) (lf 135256306548920) (lf 135256306548920)) (lf 981896879892283468))) (node (node (node (lf 11208351879) (lf 95663149137944) (lf 11208351879) (lf 11208351879)) (node (lf 32439284441139) (lf 122606955659306) (lf 32439284441139) (lf 32439284441139)) (node (lf 48934106603545) (lf 81371108868116) (lf 48934106603545) (lf 48934106603545)) (lf 3457325)) (node (node (lf 10035389081661512728584) (lf 1080959575597105192) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 31339772813353) (lf 122610311331932) (lf 31339772813353) (lf 31339772813353)) (node (lf 1925351) (lf 6789167522324991524902) (lf 1925351) (lf 1925351)) (lf 107212047712272)) (node (node (lf 8043618171440365453450) (lf 1008926175378751540) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466157489704943750) (lf 74774038937608) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974385) (lf 882806689282687032) (lf 1974385) (lf 1974385)) (lf 138551552344104)) (node (node (lf 98967120789636) (lf 1004410478170505224) (lf 98967120789636) (lf 98967120789636)) (node (lf 44535523139655) (lf 990868890010124300) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727329235005) (lf 9003002018643323879512) (lf 68727329235005) (lf 68727329235005)) (lf 131948912214083))) (node (node (node (lf 900799099506311300) (lf 123158724673560) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 31339638579221) (lf 1004411580903374904) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956933029609626) (lf 6789167521225479897124) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260741)) (node (node (lf 14161207443) (lf 123158724673576) (lf 14161207443) (lf 14161207443)) (node (lf 1126002723126591642) (lf 666607515668217864) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6778560549) (lf 972868784883367974) (lf 6778560549) (lf 6778560549)) (lf 107214597963800)) (node (node (lf 121506840682645) (lf 918844280784126024) (lf 121506840682645) (lf 121506840682645)) (node (lf 14564270277) (lf 6272559594774731063308) (lf 14564270277) (lf 14564270277)) (node (lf 16577880243) (lf 972885277557686332) (lf 16577880243) (lf 16577880243)) (lf 1135006073083625524)) (node (node (lf 31338833174565) (lf 1004410478438940684) (lf 31338833174565) (lf 31338833174565)) (node (lf 62127843418185) (lf 6789149498030877360148) (lf 62127843418185) (lf 62127843418185)) (lf 2056439) (lf 123154966183952))))) (node (node (node (node (node (lf 155659) (lf 1008892088101863440) (lf 155659) (lf 155659)) (node (lf 1333096278779019300) (lf 1004423672578670604) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 101553901283135817486237712) (lf 6789167512429386874900) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 137455464202462)) (node (node (lf 5033271307) (lf 1080976068271767576) (lf 5033271307) (lf 5033271307)) (node (lf 29140480991253) (lf 1099000916973879352) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725718605901) (lf 8117333094534983532580) (lf 68725718605901) (lf 68725718605901)) (lf 3227975)) (node (node (lf 29139004497941) (lf 1080976068271767592) (lf 29139004497941) (lf 29139004497941)) (node (lf 68723570860061) (lf 8117233999950018412552) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547813) (lf 7748434245155675324458) (lf 16443547813) (lf 16443547813)) (lf 113262784528408)) (node (node (lf 990879889489084556) (lf 1008919579651063880) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1663051) (lf 7748299120674179547148) (lf 1663051) (lf 1663051)) (node (lf 2007157) (lf 120952453726268) (lf 2007157) (lf 2007157)) (lf 107214598209590))) (node (node (node (lf 7158066364012550996100) (lf 1008916277358034960) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4093992973) (lf 1099000914557960212) (lf 4093992973) (lf 4093992973)) (node (lf 51132995625029) (lf 8117396136133673811988) (lf 51132995625029) (lf 51132995625029)) (lf 3195157)) (node (node (lf 112709673787531) (lf 1080949679992406044) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702322573477) (lf 1004423676336767044) (lf 134702322573477) (lf 134702322573477)) (node (lf 1135030266232520908) (lf 882795691481989156) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3309923)) (node (node (lf 12282159251) (lf 1008916279371300910) (lf 12282159251) (lf 12282159251)) (node (lf 1663171) (lf 747672308961034248) (lf 1663171) (lf 1663171)) (node (lf 1974473) (lf 1098971775352045610) (lf 1974473) (lf 1974473)) (lf 918841536836894748)) (node (node (lf 1826971) (lf 1135030265090900044) (lf 1826971) (lf 1826971)) (node (lf 51132458688581) (lf 6789167508031340363788) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577880279) (lf 1098986069003206724) (lf 16577880279) (lf 16577880279)) (lf 927851487487967304))) (node (node (node (lf 11074183301) (lf 918820090991050776) (lf 11074183301) (lf 11074183301)) (node (lf 16040452267) (lf 122606687060006) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400518164) (lf 7969876226739257507860) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3260709)) (node (node (lf 11745239183) (lf 1008919576698273820) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855654) (lf 122609640030288) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709958062240) (lf 7969903257133114802212) (lf 123709958062240) (lf 123709958062240)) (lf 3219847)) (node (node (lf 84628054252200188107194376) (lf 8855337974269622157364) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 47834058006599) (lf 7305739390291907379208) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449731119) (lf 9002983983354093436978) (lf 7449731119) (lf 7449731119)) (lf 109964249595944)) (node (node (lf 352291) (lf 1135030265761988694) (lf 352291) (lf 352291)) (node (lf 100344827939109294114897932) (lf 882782498147827724) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16980599019) (lf 990907372917112912) (lf 16980599019) (lf 16980599019)) (lf 1135019267223158860))) (node (node (node (lf 7305658333200028598407) (lf 123157382332440) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102816619602099) (lf 1004403883919212594) (lf 102816619602099) (lf 102816619602099)) (node (lf 15101272265) (lf 8117540251321749930004) (lf 15101272265) (lf 15101272265)) (lf 3162419)) (node (node (lf 10805715085) (lf 981883680853491752) (lf 10805715085) (lf 10805715085)) (node (lf 12416639157) (lf 6124949611188743929864) (lf 12416639157) (lf 12416639157)) (node (lf 1925315) (lf 828753596270444582) (lf 1925315) (lf 1925315)) (lf 927848735286345744)) (node (node (lf 51131384569877) (lf 1008916279908171830) (lf 51131384569877) (lf 51131384569877)) (node (lf 48933703852103) (lf 882780301003620360) (lf 48933703852103) (lf 48933703852103)) (node (lf 1657395039200706640) (lf 7969903268128231079992) (lf 1657395039200706640) (lf 1657395039200706640)) (lf 1135002774548742190)) (node (node (lf 1368103) (lf 1004421473286946824) (lf 1368103) (lf 1368103)) (node (lf 1071978770998051014) (lf 990868891083964428) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 114852565098911132447113276) (lf 131956429054064)))) (node (node (node (node (lf 1204357) (lf 79170474672144) (lf 1204357) (lf 1204357)) (node (lf 3959775243) (lf 1004393986301149204) (lf 3959775243) (lf 3959775243)) (node (lf 102158438002440724053245970) (lf 6789203541226405904404) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3219847)) (node (node (lf 11476770955) (lf 117653516222488) (lf 11476770955) (lf 11476770955)) (node (lf 33538930286613) (lf 14965932092) (lf 33538930286613) (lf 33538930286613)) (node (lf 51132995575837) (lf 7231925407792333471780) (lf 51132995575837) (lf 51132995575837)) (lf 3457357)) (node (node (lf 83417800140907063963435012) (lf 15033073704) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8389107741) (lf 6272631650169745866760) (lf 8389107741) (lf 8389107741)) (node (lf 2023655) (lf 882798990016872490) (lf 2023655) (lf 2023655)) (lf 15033720856)) (node (node (lf 270359) (lf 1008926176720928840) (lf 270359) (lf 270359)) (node (lf 120410416455883) (lf 6125057699778824273932) (lf 120410416455883) (lf 120410416455883)) (node (lf 112434676543674628493180980) (lf 118754504278076) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 1080963977066709046))) (node (node (node (lf 1409392645) (lf 1008918476381323280) (lf 1409392645) (lf 1409392645)) (node (lf 7315365925) (lf 1004403882979688484) (lf 7315365925) (lf 7315365925)) (node (lf 46734814781461) (lf 891794094777925652) (lf 46734814781461) (lf 46734814781461)) (lf 3408153)) (node (node (lf 702640716170477700) (lf 810733700471226396) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134702591025301) (lf 122608834707526) (lf 134702591025301) (lf 134702591025301)) (node (lf 1135030266232406172) (lf 972867685371576356) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 3441009)) (node (node (lf 14429905047) (lf 981880382318870574) (lf 14429905047) (lf 14429905047)) (node (lf 97926681115943860034904130) (lf 9002758780282980319240) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7181262891) (lf 828760193340211250) (lf 7181262891) (lf 7181262891)) (lf 123158389817372)) (node (node (lf 999887088542466190) (lf 1008926177123582030) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 51132458688525) (lf 7969759128750899150860) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577896633) (lf 8117540277710028996676) (lf 16577896633) (lf 16577896633)) (lf 123158725681224))) (node (node (node (lf 2617319431) (lf 109955994943512) (lf 2617319431) (lf 2617319431)) (node (lf 1071952929991475342) (lf 1004418176765280294) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9076798002144061571270) (lf 7748524305053594992660) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3375401)) (node (node (lf 13892968591) (lf 1008926173768138780) (lf 13892968591) (lf 13892968591)) (node (lf 101717107859607) (lf 134155384815696) (lf 101717107859607) (lf 101717107859607)) (node (lf 942187) (lf 1098968476817162276) (lf 942187) (lf 942187)) (lf 3441021)) (node (node (lf 10537361555) (lf 8855355988668131672116) (lf 10537361555) (lf 10537361555)) (node (lf 113812943986823) (lf 8117396129536604045320) (lf 113812943986823) (lf 113812943986823)) (node (lf 16175194287) (lf 972878680487854136) (lf 16175194287) (lf 16175194287)) (lf 113262784528424)) (node (node (lf 1400995) (lf 1004379691844468744) (lf 1400995) (lf 1400995)) (node (lf 121509793800333) (lf 882782500026875916) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846315707) (lf 1098997064119550032) (lf 16846315707) (lf 16846315707)) (lf 123159128334414))) (node (node (node (lf 40134926016521) (lf 100061195714584) (lf 40134926016521) (lf 40134926016521)) (node (lf 8929061901273753084066) (lf 1004413779524010034) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 138003542139091) (lf 1098959680724369428) (lf 138003542139091) (lf 138003542139091)) (lf 3473723)) (node (node (lf 5570207763) (lf 900819985864507432) (lf 5570207763) (lf 5570207763)) (node (lf 138001260109995) (lf 630578719991365640) (lf 138001260109995) (lf 138001260109995)) (node (lf 1597603) (lf 91264834306086) (lf 1597603) (lf 1597603)) (lf 123158389719056)) (node (node (lf 85837127663781805736280076) (lf 1008923976489680950) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 44535120437257) (lf 7969903241739952013320) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852679219) (lf 945857084065988664) (lf 7852679219) (lf 7852679219)) (lf 900827139937992756)) (node (node (lf 88858040197222780681601030) (lf 1004384090159480844) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8781650092016033906830) (lf 6789140490831622602772) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16980590812) (lf 1135039060579942512)))) (node (node (node (node (lf 1204359) (lf 7379508356586416799760) (lf 1204359) (lf 1204359)) (node (lf 837765199679471754) (lf 122605479100436) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 981902380672499858) (lf 7969795161945964691476) (lf 981902380672499858) (lf 981902380672499858)) (lf 3326217)) (node (node (lf 13624500363) (lf 138546787287064) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864341) (lf 7248535612) (lf 64325255864341) (lf 64325255864341)) (node (lf 139103322218715) (lf 9002812838871671652388) (lf 139103322218715) (lf 139103322218715)) (lf 3211601)) (node (node (lf 810733704834072708) (lf 131956428636200) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1515681) (lf 7231862342004387381256) (lf 1515681) (lf 1515681)) (node (lf 16040911015) (lf 93465736609834) (lf 16040911015) (lf 16040911015)) (lf 783715955829489692)) (node (node (lf 516111) (lf 927853679062138956) (lf 516111) (lf 516111)) (node (lf 8634004080183119200394) (lf 7231862344203410636812) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16980549861) (lf 891820483728162884) (lf 16980549861) (lf 16980549861)) (lf 927848738104918074))) (node (node (node (lf 4630814725) (lf 123154966675472) (lf 4630814725) (lf 4630814725)) (node (lf 1351139265865924620) (lf 1004413778584485924) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 51133264076821) (lf 972858889278554132) (lf 51133264076821) (lf 51133264076821)) (lf 3391773)) (node (node (lf 918820095354028164) (lf 7527172387765978988572) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1098979476296319124) (lf 122608834936902) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 778319) (lf 7305793448880598712356) (lf 778319) (lf 778319)) (lf 3539313)) (node (node (lf 48932092846101) (lf 7379517383576880857140) (lf 48932092846101) (lf 48932092846101)) (node (lf 97926681115943859833552900) (lf 7305676339897124077576) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16846250155) (lf 972875381952970802) (lf 16846250155) (lf 16846250155)) (lf 1135014318951071772)) (node (node (lf 10805813393) (lf 1135024762163740756) (lf 10805813393) (lf 10805813393)) (node (lf 44535388872717) (lf 828739302619283468) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007225) (lf 9003002007648207601732) (lf 2007225) (lf 2007225)) (lf 927853686511222860))) (node (node (node (lf 10134560903) (lf 131948911853592) (lf 10134560903) (lf 10134560903)) (node (lf 1974417) (lf 1099000915765919782) (lf 1974417) (lf 1974417)) (node (lf 9076798001593970114710) (lf 9002920916466635718676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3375405)) (node (node (lf 10035172900632860393480) (lf 927837185984806952) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1107986675685179542) (lf 1099000918718709842) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1990885) (lf 990882085223497764) (lf 1990885) (lf 1990885)) (lf 3383707)) (node (node (lf 12550627475) (lf 1080962874132299828) (lf 12550627475) (lf 12550627475)) (node (lf 7896134315035445444742) (lf 74772159889416) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911023) (lf 882806687403638840) (lf 16040911023) (lf 16040911023)) (lf 131952334995496)) (node (node (lf 2751766533) (lf 1004400582565707784) (lf 2751766533) (lf 2751766533)) (node (lf 990904631520952460) (lf 8117477196528920117260) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298289549712696230074) (lf 8117540285406610391122) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 119859854393428))) (node (node (node (lf 110510650499205) (lf 123157785034776) (lf 110510650499205) (lf 110510650499205)) (node (lf 1482805) (lf 122607492759602) (lf 1482805) (lf 1482805)) (node (lf 138003407855771) (lf 747687703466000420) (lf 138003407855771) (lf 138003407855771)) (lf 3178821)) (node (node (lf 12013707411) (lf 1080966172666970152) (lf 12013707411) (lf 12013707411)) (node (lf 137451504287914) (lf 6051198663690790535176) (lf 137451504287914) (lf 137451504287914)) (node (lf 7315693605) (lf 7748515307749944885286) (lf 7315693605) (lf 7315693605)) (lf 107212852920344)) (node (node (lf 121506572230805) (lf 123157785247802) (lf 121506572230805) (lf 121506572230805)) (node (lf 13490512069) (lf 945830695786921992) (lf 13490512069) (lf 13490512069)) (node (lf 16443662547) (lf 9003002001051137835064) (lf 16443662547) (lf 16443662547)) (lf 123157383241780)) (node (node (lf 1035927981531652258) (lf 1004400582834143244) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 62127843434569) (lf 7969732111551181389844) (lf 62127843434569) (lf 62127843434569)) (lf 1007727) (lf 918813493921251344)))) (node (node (node (node (lf 1335435) (lf 819734302656217104) (lf 1335435) (lf 1335435)) (node (lf 8633913991695749628042) (lf 122605479264276) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51133264076883) (lf 7305739396888977145876) (lf 51133264076883) (lf 51133264076883)) (lf 3457297)) (node (node (lf 1946296333) (lf 810733698323644444) (lf 1946296333) (lf 1946296333)) (node (lf 64324987297813) (lf 1004413780731969604) (lf 64324987297813) (lf 64324987297813)) (node (lf 139103322218701) (lf 7748461263454904713252) (lf 139103322218701) (lf 139103322218701)) (lf 3359063)) (node (node (lf 810733704834072708) (lf 7527082325669036064814) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 614467) (lf 738665112927502344) (lf 614467) (lf 614467)) (node (lf 1974503) (lf 891806190077001770) (lf 1974503) (lf 1974503)) (lf 878301993364799516)) (node (node (lf 1319055) (lf 1135019264605585484) (lf 1319055) (lf 1319055)) (node (lf 44535388921925) (lf 738667311950757900) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023667) (lf 909834884116725828) (lf 2023667) (lf 2023667)) (lf 1135009371618508858))) (node (node (node (lf 13221568645) (lf 1008926172962832400) (lf 13221568645) (lf 13221568645)) (node (lf 11142328850567594852366) (lf 1004423674189283364) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327672045637) (lf 7305793440084505690132) (lf 64327672045637) (lf 64327672045637)) (lf 3522845)) (node (node (lf 5301739535) (lf 918820091528314908) (lf 5301739535) (lf 5301739535)) (node (lf 31339772796967) (lf 1004421477716131914) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827023) (lf 882795694166409252) (lf 1827023) (lf 1827023)) (lf 3342709)) (node (node (lf 84628054144109948558278664) (lf 7379535397975390371892) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 8412634141899923931268) (lf 7969795155348894924808) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584194637) (lf 9002893911361545863218) (lf 7584194637) (lf 7584194637)) (lf 100066497314856)) (node (node (lf 15100813457) (lf 138553498501204) (lf 15100813457) (lf 15100813457)) (node (lf 59929625468997) (lf 76971183144972) (lf 59929625468997) (lf 59929625468997)) (node (lf 2056315) (lf 111057922818122) (lf 2056315) (lf 2056315)) (lf 981896882039767116))) (node (node (node (lf 13355835527) (lf 123156979630104) (lf 13355835527) (lf 13355835527)) (node (lf 32439284424723) (lf 1004418177033715754) (lf 32439284424723) (lf 32439284424723)) (node (lf 48934106505241) (lf 1098959680724140052) (lf 48934106505241) (lf 48934106505241)) (lf 3506477)) (node (node (lf 10035389081661512712200) (lf 837768490630152232) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 31339772813337) (lf 1099000919389798492) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990887) (lf 765703200144965670) (lf 1990887) (lf 1990887)) (lf 837759150552727568)) (node (node (lf 1286173) (lf 1080987067951743028) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 7305793433487435923464) (lf 1646665) (lf 1646665)) (node (lf 1657395039200723052) (lf 9002893914660080746552) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 810743601377476654)) (node (node (lf 125356406513826) (lf 1004411577682149384) (lf 125356406513826) (lf 125356406513826)) (node (lf 100949364644900102929465358) (lf 76973062357004) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792364093) (lf 1098997064119713880) (lf 68726792364093) (lf 68726792364093)) (lf 138551552344148))) (node (node (node (lf 109960357789828) (lf 927853678659469336) (lf 109960357789828) (lf 109960357789828)) (node (lf 64325255864371) (lf 1004413779926663224) (lf 64325255864371) (lf 64325255864371)) (node (lf 9224371956382669815962) (lf 765702100633337892) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293509)) (node (node (lf 12013756563) (lf 1080973869248479272) (lf 12013756563) (lf 12013756563)) (node (lf 4094124085) (lf 7231790284410349322248) (lf 4094124085) (lf 4094124085)) (node (lf 2007269) (lf 91266713518118) (lf 2007269) (lf 2007269)) (lf 102265520603160)) (node (node (lf 121506840682637) (lf 1008918480139419720) (lf 121506840682637) (lf 121506840682637)) (node (lf 119310502109321) (lf 6789068428839538032652) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846315731) (lf 107759387836476) (lf 16846315731) (lf 16846315731)) (lf 1135014320561684532)) (node (node (lf 22542605918217) (lf 1004411577950584844) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388905489) (lf 747678906030800916) (lf 44535388905489) (lf 44535388905489)) (lf 2056431) (lf 1134986279256260624))))))
set_option maxRecDepth 524288 in
private def p19935 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x182c004431180921a0a176c31105d9113625a844c87c312dc1f04deb87fa37aa750c1cf1d410d0619183409d170734745434386460d0a74cc1cf1d313a4e1948e9283bb072c0ee4e53864e394a20ec583083939261938e489c470c6c7114121839604826fac3271be938ee18e8e3a9c370c8c70d4e9f8a02000a155c0470555077e0e581de87df12fc1f74217839e085a10dc1cf043508660e782189bc30c9c6f0433f86460cfa23cc4bb08f10cee191833a87370c9c1cd4395864e0e521c9c327072537ce0e88df287d312fc1f443e7897e0f9a1f6c4bf07d91056194841483f707340fd41f7839a07da10ec1cf043909b60e8826c84e3074413844178652105a0fac1cd03e90d6e192835a88af12f422b4455897a1152229c4bd08a509d60e8827484df0744137427383a209ca10fc1cf043d0d76192835c86b30c941ac4355864a0d521abc32506ad0e5e193839687330c9c1cc441b8652106a227c4bd089d114625e845088ff12ec23f447b897611ea23ec4bb08f9130e25c84c2898312e426044c58972131274ac3251d3d3a261948e889cf3073c73c44ef89de3a52730c5071cc139d60e58e749c3f12f470f418b83a2062a754c0490d091b0e01d8e8d022d18c636186308ca31b0c32846698d8619a2753c1530305078e0fa81f70016134c0f14ea58b1a3a8e19a867f0d7930160768cfa96b72d6c6024ea1848a024c10d464f9ca2193a74fc0650a3a0d7219ac31b066933de00984d903c1300e270801b03f130066008423087a10e46224c01980210c42168c46980331842228da888330ca420c4b5b96b6300c2228cf696b710c42168c00960f10c46d5463f8cea18fa2a5c5cb05ed0d0601f83408a93152c2a484f095e72d6c579816702d22b8a579cb0702c62bca5adcafd15da05945ad4e9d807601e2737c5091cdd3a6e6268db3084a36b2680cc6d1b6e10bc6ed4cfb863600d40898e71066910662c18418980b3014680842f19f5363661e8d8d085e360220cc10308313a66193853909e13a5e02080829d2b138400d81fa868701141a14e9381f2106a748c013003601e2747c03b02323a3600b80789d1701640fd4e89897612f420a4e878a36145c30342638392098a742c32901f21062741c5cb05f13a0619484189c03073428981f68cc338043304e7f817a090273ec5cb05f539ee0a981869cf314e404b821c8aaf155c2a984f086630c6c1984bd79046027c45b4b89971204ec09a8b7e97132ee40998b88874f2f5c1d38bcd07522f9a1d3cbd71cf20e9c5e74e79875a2f5e5ec8bd7077e2f12685cb31180e04d468543af875e0eac6da4e77806213d419b467f8d4219fa73ac5090096078a739c5690c0d077602181dc9ce31a04315c6730c5539be02581e09b3714746cd4e6d83820c62243c6090b8214ec24385e50ac61b2c36686ac9cc3072c1588e609cd70c6c1da84f5066539a62e286069ccf04ec09a8c1c9ccb16cc30346678d8a199a731c53d0a7e269a730c04703c5131e25c81c1098d397e06480ea9cbb397427d84f71b71397665f84f319811076081841c9cb7185433c4e59805a0cca72bc32500be033c1ae4e559b420f0c5ed4e5381220e52728c6d70cc118de36686368b8b171c2e284f0817314c42ad40b5816a003405c41f9839a07e26fac091072d366e0e68df497a72f4c6d28bc71b352f4e5e983ab07522f7a5e9cdbf07862f4a727c1ff199939360c980da978f0ec41d48bc69c9715140f4824087d712fc06783ea9c9302441cc4e479c8e36941e08bde9c8f0efc1e28bc69b472f746e883c31b4539162818e4380860782720c5490c0d38fe25d85d50c0d062e2c1810304e106260c4819b031538f6145844501da045271dc50b00a60d2a322c0730c8a185636386149c7332846b98e37845e353a71ac0e500f138ce6a78503194208bc6b94e31837e385a717c3dd1ad538b630686769c572ee41db8d6a9c53136c26a821a9c4f16ac09782d48d131a2436286769c4b0054006807c9c4713e401a8445066d0d0e1e783429c4310c407781149c3f16ac09784528c53191c35486289c3b16b43034e1b808a0cfa70cc3830101048628181de82370484007811a8107023c05740818106002c0404e178972131a70ac5b10c0d382e1938e0a9c27383408b4e0b8a72025c1cb400386460df41a04001800600047054e11811e090c10d4e0f822e007470680e7015d383607a80f3035d0fae2ac83ea990f08a4643433d86460cf26f6c1d1055237b2705c56f04c5382625f83ea9c0f090c12c4e058aba14a2700c6d70d551a3e36286888d070c8c1a1460d8c1a1a0a345c63b0d661a3a342c3231c01183e345860f0d090aae0e582ab03b9380e19183409c0314141a14dff81ee047a0f0c1cb03c11936362864c9bfb072c28181e083cb072c0f24dfb8396140c0f2461f8d66187a6fcc129025a009a6fbc12b024e009a6fac06503f5065e0cb81930b860bb42f2866d0dae1b226f9c2a301ee09c26f7c09f01ad37b607b857904e1322e0cf81a5030d09e613c8ded1bde32d413d8d3c84f3322c1488279051a325a6f8c15305f137be13f8295191937b66f68c8b9bde0a1414d8c8a9bdf32941408d309bdb326469682891aa537ae1fb89989bd30ffc1f888329bcf0ff41f989869bc301146f04de58082047a6f1c31b08760cc26f0c3cb0685) (ReplayFast.packedGroup 6 0xe471a4f91808a380a794c0431e513e3e02381e09f1b007400681189f17122c4dc4f899cc22b827c3c40d1351298e118822314c53e1613b811c9eef0f747bb4e8d80763a3408e4f6f82be3dba7c1ca291d2a28d27c0c4b9097a11a27bfca491d2a2a727becf651545294e5298e9515693dee15681de9ef30f347294f7780a6142c1a44f758c0212e425d83cf0bda129a089c1130d013dce25c89be9ee312ec25f86a7812e14e41cd43218af209ca088c3c9072500be01780ef064210bc08886a69edf176425547f9802a02ba1cac0d507ba1fe21c9c4bb097e0e541c9800d09aa1a0a7b6c4bd097610727b5c0f7023908fe060823e9ed312e425e8898822339c40884f678842280c7b2c4bd097603e27b1c42d14053d862bb8e8881f303e420b4f5f940627dc20ec32908390d5e02d83568d7b17540ad82fa800313e435c86bd0cce19fc00083349d6301947584ead83363ab27a7c5131e9d2c461118b3c95f32be4144828b15ed2be657c829f16213d7628883589eb70f744184f59845a2d727abc4671c2d11e62e484789eab13740fc41998a720e62042c08503313d4e12181f89ea30a2460a4dc1810e14ac6e04f4f859207ea7a6c5cb0bd937061d882c6822718ac08941ed8b563702004c1c503d607b40044f4b89fe16727a4c0f902313d1e25a862483e319340f84f45801e00740594f43826e044a307c60f058d000e27f80029d83070c76083329e8300b419a8e5b00e53cfe00581e09e7b1a642c64c05888a301279dc00b002e047276cced903853ce629782c69e6f37a44c383f5104d3cd600a80b09e67016c03f4f31827601d2188c50106213cbe02d835a8a0b14141a14f2d86fa0cee280833a867f040c2c18274807f0e0401f833e9e57140402286829d3f012474f4f298a0e0782793c0471bf93c960c08de48ae314441ad40f18ae203c42074f2381f204721a0c3810a020d02749c5771d253c8601e850703c93c7e4c8898707f6209a2a3c5810a8d3c762e185e4830f02b40db81869e37030c06280269e3307042624f178376130a765c30f041a3b2a42cc8590a7a215a78ac4fd066939360a483071c991b4e18386d29c9b39347654f138a86157a134cdf7004e09a416a4f1196a204d46144f0f891612144df4e639cc627342a089a49e1b14f42f44dc1825e115a6cec14f030504061d383af1b3a0f0c6e040fd820203f40d74f0b82a606ba784c15305f53b5e0368ed69dcb086c2a88ee49e0f156406783ec9e0b012408e4ef382a63a0a726cef302dd18f60d986210c7a3932781c039015d3c0603681449dff17042f24efd81ee09b277dc12f08a9065e10681969df30ca4193847a9d8718240d9853d013e368a09ecec302793bde23e81a51c113bd631f816e9de718f433846d38292170c369816e9de301040574eef9c1a0472776c03b00aa009a775cd91186e11146be4ee980763b9e02a8078867b00fc19e4ee58a7238221a7c34f07d13b8e5ae8cf303fe32ca770c03b02393b7e28381de9c5337ec0ef800d1c513b761128d108b8f171c10e4edb893e13120b5c10902d53b6676083349d9305247644151829e05440134ec9860e3b2276bc12302891a460aa81868c47188c3484ed58aee3a12769c06f0ac21adc06f4ed18bfa17ba2bec5a70c0d151e2be8606847f151c11f4e7b837239ea767c04703c93b3605e85451b453b2e0a48ec98b860bb2763c06d01b93b1624f8e589d8718c430e4ec18c961a0275fce510c313af62ea847e8da7179431fc63f0da53aee1188bac9d732ebc1188d289c2305bc70880da9d6f144c02c81f89c9b39340b74eb58a2607e2759c15508f90f7e2a183de9d6314741ad4eaf8a7a1582756c1a501d517d61c783ea868b0d141c241938d5639443368193047d065e2e185e5032e1b24728823e8acf06ec25084c48ac3159c2fa85609d5712642624ea58946390274dc14902dd39fe04880b69cef12d433b4e59837e1312723c0a30a7e08e2720c1bb0989064e0c982ec8483151c1204e3d8a263a2a2b2c0dd0d6e1592708c61f0c75383e0dd8e169bdf011c6fd4de380d6027c06f461180d6027c571405580aa015c0d74009801218426d1c0db0ac61ade31186b6978f15341f646d7807202bc36ac01500f11b3627c8ea48d9707a463946c7869a1152362c0bf01b91b0601e8dfa8d77010470746b398023a6a358ce471b451aa60d98dee875f0ec41d746a7878639da351c5c71c811a8618a8e7e8d2b0c6c72c467587462f1a1c6c0351c790d2e0e78e10847f0c5411f431f863a0d2a0f8c1c503e107be0e281ee84830c5412042c7863e0e32162c313058d08f618982c483b70c5411e41c38386076a132c1c904c90cce18d8332896f00d46f1432f86360cba19bc31b066d103e190840e86930c741a443df896e0f7a311c6750c45066635181988c7b1a8c31e46738d461a52310c6a30c4118d635186348c9719cc32546178ce6185a004c6a100111a9635986b08ccb1acc332465d8d661972329c6b30ca51a7e36686ca8d3b1b3434e468d8d9a1a3232cc6cd0cb117ee36b85fa8c171b5c305469b8dae1a7a349c6d70d2519b636b866c8d331aa435d46978d821a62321c6c70d2d134636284d0896b1b1425a46418d8a1a6a2fdc6d50bf5134635284d08c231a9c26841998c860662305c641033100263088008896b)) (q (ReplayFast.packedGroup 6 0xfc44d84ec189fa00dc7604bc988622f22818cb8f044e31c2668ccd117f5164627c8035088a3a8c2c84f99922e3e6448246458c8a40c281fcebb1a4940f60df8e5e8a2f145c0fb503b88ba24525ccc517173140e628690378a0614a275dd037044a3aea81bcb9b0456320a81ac22d176140ce1758d5e99d733ac6519033163d33ae675903303fa2cb2675cb5103fe33aa819c203040231ea75ccca31776088c6864e4f845608cc63f4bc5978a3ae2322c645190a08ac5ce4cff99fe393c5ba4bc5845608c458746758cea0ef41da8bc4a06334a45f2822319a53ce60448f38a02f109421b8dda9ae310f421a842318c52e86116822117412ba61108ae89abf06f418c4d59983a30ac2168c2499bb0aec80b82b496f3145c0fc4b698a2e09240fc4b63805a1b32585cb0b088a10bc6b84b0b9abe10c46ac4b0399d6089466e4aff96c62bfc581842d16152d8e5b18445085e2de25b1cb6908622d8a668c42f19a140be1da9002a05b15b42c74ce9969a32840ff8ce89bcf263422e887c99cf379c4bf4c7799ce2ca663b8b29163531de100820318ed339e6738c9d03fe2d2a724c5511c920312594c1fd16513ae6574822515c92c4657a8b11163d19161128eb88497092c7fe44f789ee1912815cbf702663282322c02b0c8a070a1f1c3e3017140a665f8d1d044235fa813c2211b1d403e01a84450d99160e2c1900ea04b13d472e4b319662089458950238a66156a810cbc31a2e088c659501f97be36241138d24882f03f420b500b8022007c05b412d8c061454096900a9bcf379c4c8501d98c610b4624501b87ba1e9a80cc68d0d59405e07b8118a02b06c40b54eb38d4a157a2f2c13518350ebe2cc85bc874f0c94191838482db170c0a4816d0bc904061d38101075e0f141e08d9e8cd7126475946658cca19aa809c3f51361404614c8c5ea01f040c20d500d963a0da46624f358022007c0584dbb80163cd26d0c87d07ee22326a1cd430502333a69accab1a6a0a246c540c581920fa2033c0c500cd36666cc8b731b420d946dd500b8a2a0d52803c4d3200d34c61418d30a013354c60d828b1a593d467f28f50a00f13542ad50058f821f3c1f887aea00713d465c5001811a022c0d74fff808a02ba7fec53304353fee04a81ae8c17182c3164ff98a6608626dfc3f3071236fa7fbc0570261254629e853f12a13fd62ff85ec9be309ac6f84ff38a1a14a2305c14b0c153fc626f84e50ab53fbe0ce84529f7b0bdc7de82f89fdb119c7184feb839a07441694fe98a663e527d6c5551f593f9e0208118825b114c227812d06b13f961948325089d3f8e0e883290b0613c27f0c179016d3f5614e8cd49ea337e422a463f8126086a0b6c63f02d9111e2c48c6e865b1234196810b0b12111c0a0469d891a0f1e19683c6888f111c34e862e893b127475940d1803a005c0684ef583823b6a459cf511dea22ca7a8c1070212255a77ac10b11953a6e7a88ccf17ea0a2c648417182e23f526bbc2671d050b660d182d89a430c0c74d4b41806e0cda2efc5df0bb635da097c12f05ad2be601b81c2831f10b4690418d9a32347c1b28b3882e7052c77a8efe82e3074c57c8b0b050e2d020a3c171031a05ca0a1c147031e050a7efc06103f53f761e880b2999332fc5cf83ab19913f2e7e58cbf076e2e7a4cfc99d0a7a267a4c1c53d0a7e260a7edcfdb1fba0dcc1b68b169fbb32ec1b88b1a9fb72c74665836f1979019603281f89fb314f429f89089faf013c65c4fd595f22c827e9c21b1fa3003400a807e8ff3002c3fc4fcf9b360e1265bcfcf196e2c5c1b18b18996f0dac1b88cb69f9f2c7465e8365198911361a3844c9f9b03dc1384f5d803a02ba65cc02d1971396e1bd805b1eb932e60398e5b0d292e66125855a87632e6465c83b1172d2e661e183a917313f2e1da83bd172d3f2604780b29e8f3d1c08a4dc39b72370c1d58be89f8f06dc0c14fc5920e150448d4fc3806a11142b786cc9f8303b47d14fbf802a086a7dec0950435378e0d98de29e1b18247864ed7836a3b5a7dbc4391f6d078e0e581e29c970c547254fb989fa3ee2755c1bb1d553eee01e8dfc978f03245e34fb9806e0cca73fc045079639fa7dbc4f906e20cd27dac39101960fa277dc5ab1df5143e286850f0c0d3d4e2898f52807f140401f498f9f6e263a78fcfb51e3d3ede41f83f9135d36667db836f06d236627dbcb6d06c22d927dacfb507f2100c4d84fb590660fdc4204fb38936106a02fc05f035d37a66f4882f07f226627d8cfb110820ff44174fb188060ffc4d24993932626fc230889c9f5f3ebc60b828117ed3ebe14c828319253d467a88287053e350a7a8cf5118bd1c362a382728e171c2c38684f0967f2c7459f828116b13eb62a884f09f5712541c784c50336067c23e85ff1c113ea629e86090ac53e9e047821c9f4b06e418c4f9d884a10f421d8f9d15553d8e7b189fc94cb2b147b88a649f4715bc1314fa1853e0a2c51640f1889603c27cfc45d13193e767b08aa293eb08944fa4f9b9f3628b414c8a689f370a1c1418a309eeb14147ba4f9987e6242a7bdc5071ef53e5e28381e09f0717b42554f7f897a12fc7c14f43897a12fc7bf437586ea3e020f0c03d03c13c8607784251e853a561568f2093ab12f425f89df1d2a27527b5c2a31ed53b6601b8ed89f2b023c10d4f9380b2) (q (ReplayFast.packedGroup 6 0x21940a6889703aa00bc424830903b6082c0de885d041a21d473e854b0632055c174827110de137c26b81e903ee077c63a414d83c6214c43281d5005e212418681bd046a0b6c174886f029a0b140f48238829b14f43048865005e2124186814d03b6082c78e8eff10ea1af444842398a7a1b3c36486d10ca2394432e8205048208e4034888b0136397a11ac25110ba1514017853d0c122124432830d029a046c11a82ed9d661b4211ac53d10a621940ea8f0d02422fe414b905483b7076c0de82e90631081e1a680c483b7076c0f1c2571129076e0f1889710de06f483a886510a60b740ea82ed046a17e416281e903b6193c10342ed837a41d4432825b04ba21d42e58e830a960c640d3809504a23ff430385af0bd908d6429886f037a41d443282dd046a0b16128885c846b15140f482c503b5078e12b88950a7a1824437885304a221740f4854503b63944355855e829b1204176402f846a2254129814d11024124432885303aa2ad444b830b10ba095c3fd81b9211e3e9443781e90cae00bc0ee8e0118e900be017855b18ea07dc0fa84dd1f7d00be0af82ab1cea37ec0ef8ad303c606246ce8bff19da003426a84d70a0e054c5d18cf51f6609b4017821b04560a2c683465790a6217443781e910ca075432b866d03c633ca336cb9518ea07d4655805901aa2c5232bc86510a607540ee8cb2846b41244328ab5112e214c11a8881029a14ec12887fb061607540508cb303ba2f0a176ce59112508d62b38892829b05347368892829b05348248864829b2ad444b854110a6217418581d515ba21d42e1820d046a195c33682ed029a2244755889295bb214c0ea8ab5112e0c2c13b85410372054c6598ad3855607740c14acb894a17c255acea51125199610b80931ff50b1633282c48d4307a405e85450d423afc06e413d85c601ac0da8107027a378a382cb0b1ab10dfe55a8be917a20ed45f0433d86fe0cf2381c7050e06009a560c3230ce90eee1dd83b9179d2ad655a83b70786375255acdb9077a369a553cb9f04422ec20e4c3b503912a561198b9294eb074c6098d3f050e3132529c3b70786333251fce55077a0ed45e54a238a7e15044e04629839e18a2503cefb00ca04ba4f4c5a505a918960a881828c172e4468e8cbf04462f3a25ace452085072619586b1076e0ecc5f3409d95ba28fc2818625154e294c7278a07006229d44f484b50d0218ac6fe81df008e09dc8488a230c16072404e811494eb2b747dd8a3e896b18945538e4f140e00c45298add147e140c25a8695066213e48488adf1ec23b3c5694a5395960edc5608a068c4b2b747378a3e896b0d7c56e8a3f156a012c55341c9a12209dc18d860b03922b7c71186810c5604540b18a948393182c13b8add147e0a9c53a8a950392058c08a8625096a294c7dd89e8a1232b7451f909115be0ac47b08ad3944610bc5694e4f95ba391451f404b8096393a849c4bd097e0ddc1aa4ac1897612fc1ce839f1ca62b02834c01520d14246222842d2122288a529c4bd097e013c0288a52956b12fc565836106de2ad472d89e8a1233d945694add952a08bc56e460b81de03b453a8f6d15a506ee0aa81bb093206120a0c60b02813ec615382f892ff3ec44bf507987ce41e4704508f85d23e92846c463098d422e1728e6ca1131a0c33a508782b6175417c508588ce131a4bfc97f104e10044c850839022100448b508182ee046283fce3100f5127624e811aa0fb168c227507ba092046224dc49b1e9141e60d283e508fd114e2d184529fdf385c2d18feea0ef15347f94ebd82b63af283ac2eb063141ce2e685d109e141c606483eca0df16ec73643558a220d52797c5111e5d41b6008802302311a5e12180648d0f1a5c3434f33807a3cca835c017023141a60068078a0cf0244059506583023bc2831c0e51c31418602c8f528117022c0488e08a0bf00f403f505d8a021a0a82dc3fb12a53cde79b897ea0b3125c78c50578b4a181a82ac1d50a7a328a0ccc0970331414e291851f09e14136008801f0165304e826829f0512304a828c80900da213240bc86100d6205a827c07100de1fd222ac5a908a941365f9828b191d412e2a3826e82e301ac0b8457b8afe15ec303482390f2208c03588f88813102433dc6970cf515ce2ba85730c0d17860d9830f013e05ba2e0c5c109061782120c0c104812a0e54181ae8b4316842cf84f0a0930bac7d245658a860fec2b246c78b460d3436381a907d93c060da8f008b8b148429285c4a08f0d34783504585b639b2821cfbb01d541060ea8238a07f168c22a4413882611fa810c46709813ede0228ebb8a02380a28cc5190c0d393e2848e028c530734127410f89423c5a019c033038618a4087405b80b601f26f8c1b3061e027c0b94bd38a46147c2e24ba98a220dec2944b998a662e622d5c02d1f6d14762e78df0893b172424e412f8b5604ba032c51d00c919d65e9867517512ede7278bb7076a0ef45da4bb7976e0f0c6ab4e4f9ada35741db8bba9bd708c463e4d9f8ab640825d5cebb207e2f7c1118ccc972f11c40ae4b91972208c41158c8097232eac1128b968ab72e442ad4ba997520e941db8d9e97532f3c1cf8bd8972308cc114822f1721156e2ad8b95044a2ea22adc2311c9d1436286855a8ca7194c31949b18d66300421d842118c90fc66f589a51bd6) (ReplayFast.packedGroup 6 0xfec0f686b50ef61dcc2a1802100263ea43bf84a3027907b61fd80bf0ce60f7c3bc84a10932304c3b8417182e207b209ec4a5016604f20f6c755090e13ac26c802100261284251859d016607b437587ba83db0c8c19381ed0fde1f142c485411b8507b60f6853d0a7e1f220f6c3ef0dca02843a5417189d61364010832300260c9c0f281710942128c2ce80b303aa0ec43e287c90f7614f42c48cda82e307540b8417385da0b120b8c2bd09d60094138848702e62fa4252817082e7136400981e506460c9c0b983b10f8105ce191832707a905c627584d90b3a004c0f280251d221c4408e817082df13ac15e8025029209c426c802100261c6c0f280af0e2a07540b7872f0e3613ac01284d90646004c194849f0e6e1cac08f859d0b123344336416f86460c9c1d887268293159483a40db8162040424380210646004c19380db02de05cc0a482e50aca0c620b9c1ed05ca094c0b98e6d0fd105ce1f7817320921ca20b9c6d302e61b9e736875482e706d403581728da718247d287368acb06e40e0872e83db412438f4173817e15920b7c1010162036c37e82e5016241240b5ce6d0e5d04f6191832707aa19d43e040db890e036c09e816b1f4a0ba437e416b87de136400987290e36094c0f287150e660fec399873703aa14f4666413d81b61bdc012801b00420c8c0098327094a02cc33a870281b7121c010832300260c9c06d8e91027a0ba40a4c71f094a02cc33a8784827b136400981e5004a3e9438d81170e2a01ac1718afb16260a645a140db81b6136400981e5090e3a4409e87930eba075403582e305d22c4a09ec0db090e3a4409e806b029104f609e81498e2a423c3a0413d89b2004c0f281d506162c5206dc71b211e1daa058c1010162094c243809f02be008400980af036612041f78327065233dc09e87d10fde02fc0a480db0c3618dc2f0816f02961e7475e87e482930c8c19383f507aa1f1209ec487013e06cc24083ef02d604f40b987d30f4202fc1fd8149060638420b9c09f0366182429e86d317f21e5a0b5c74f17f21d7209ec329064e3af4243816b15d204f20b5c09f03662bcc3bf87750c1214f41878172827b057c191832707aa12b2058c101090e02c409e815f0042004c0578755062e3a440b5806b0e2105ae04f8aed061241d43bc413d82be094c0108013015e02c424383ef09ce33dc18c819b1d221f3c3f487110eaa027c1fd816b00d604f457584790ef20b8410e8d770f1905ae1928329024604943c681ed0fc102c60af848707de00840098253093e02c424f8323064e05ac33a87c482d7027c24b849f03661204012801b0042004c372853f0f761efc3db814b017e0fec06d861b0c6e05ac38146e58dd61edc1fd8bde890f0fbc01080130dce1bbc12986f119ee121c0578323064e1bac1ea86e48dd70c9c56044878a8600841918013064e128425184990dca02cc37a86eb07e614ec1d88487071208b45ec4c8783360c62080c1011e321bba60cc4d909c214a2080c10120920094009811d00420c8c00983271fba0622080c021002602bc0804af3861207545ca4ae985d639b223ccaed15d22b921ebc327065211e2080c323064e0f5c08087270e96009400d802100263a44381806b02322bca609c3890ee92fe605f83fb0a863b0a5f6c72f09221f625f4c021002602ca5f0c5a31fc92f5605783d4979f168c2318fe487df15641928327019e0fba5e5c1a3033a06125d8c325064e15341f74b9f9bae36bc2168ddc96d32da46c98d15044a32c25b4cb69190e335a5c8c3230652375c6d7842f18cd2da6110822f1a552c2e0aa8ef895bf15341f3457f8536324a095c2e90b4a0b5416981ab02562da430344158afe10521d8c3b119912b7624888c295a72b4c14d82c495a72b4c5fd828517d92b4e141829d192d11d630384750a0d19b6609866c956b0a541468d9088db11b42554a7583023c5a081c1031c3d114e09484528b2f164c2cb84f0912f3bac44b8c2d087230f244bc43b087a3602448cc4d086a3122445c88b18d210e4637488b887611146ef48758436085c437c53705f121961db803106652126751858e8d9f35ac1da8d7287571b3c1cf83ab17b51b3e6de83b717a91aae27e8ed88d533fb403c466d94ea330232bc2ad054e389a327c04f04023cc231ec53508e60e622d7c5230b4115f604b85390435141e2bd841a85db0a2414d829f18210b161628287053234f2162cc3d050230620b7c149060e05ba0b9c48b02e509d62018ed284831354272859c847312f42be41918a8e09d206fc2431eaa0d2a06cc0d90322037a11ac89b110a0fcc446402f805e224a0a6c5990bd900be429814d0ff607047ab887b005e212404f8235016a22041ff8240846b05343fd8235112a07047ab887b00de00bc424825310ba02f4354861b0c6e08e211ac14d0ff600bc424809f03660b1444b86090a7a08d444981c110a63b4c7ab887a858b00bc4248893038241d4432830910a607541628edb11010b160e0814d0ff600bc424809f0366100429f8ed310f6391c233865f0986120431e42418ff621ec040806f15dd08e60a687fb005e21240e08f191db6120424a88971122052c2f04235829a1fec01788490a7a10041fd88931102222c7d581e31be222420f1c4811e31076e2e585ee82af14f41768efe829b06f483a825110a6)))) (q (q (ReplayFast.packedGroup 6 0x3814010407b89f20cd200dc01b0e22006c03d807d04ee0094009811d01ba1f6203dc6d3003601f426c801304ee07943aa81d51995006e369801b08ce3fb474881ec8037006c00980b100fe01ec009802504ee047403e80bb0e0203743d440bb8202139a03fc013016201f400d807f01b502c6369801b002641fc0f6407d8da6006c009807d03da02c471886cf00f502c6369807d09b2004c13b81e5064a0c9c05886cf018a1d543e781d5198a0f7466340b1874e1eba03ec0b1004205ac3698325064e063403e8bcf08ce1eac37587010dc21ea409283fb080206d43d387a51f560fa42b387ad01760504391407d831a00842ae871100fa1f3c1f78258831b02c406d818d00fa1c420c6c0b101b60c94193818c80fb09dc0b5802500260c9408e87d9021601f437b83dd183e16e437e40db864a0c9c0628277004a004c5e784671cb21eac38087a70f52047406d810b0e561eb2058c277004200940098325064e0ff41fb8403074e047405880c50e0e1f2c3db810b07a616d43e984b3088d0e9e1d3802080ff040403f40b182d60c8c19480b10dd10e9e201849f0ddd04060b583230b761c9c1b28d5681bb042c0b583230652316461185b90e05036e2348277004213ac01284d90026036c24a811d0e021ea43d9859d0f4a042c29d8446816316d42dd870480fb05ac19183270652314c6208c21085a16e462b402181ba149c06e80b1004201f203fc07f09cd01f603e82570dc101f600d86d30026095c03e810081bb306405886f11fda1fa2058c0d31d2202c429380b10da607b423387e88163034c010801b0e2a004c03e80b109ce1e0a058c0130036034c03e80dd00421c5427081fb02d61b6c0588b2503d20e9a058c6d30026006c069807d03da13840fd84eb004a13642dc80b10eca0bac0f4827103ca1dbc5978b0d05122c8a36dc0210026006c069807d09cf1b4c080c1ed02d60c8c19285bb0e35037601087150eb21d0436d86dd09ce1d1c06e83f9020103763a386f902d61b4c0918f01036a18cc30f80dd0d8a02ec5d8874e8db71b6c7f687548db70c945e3874f0da6006c009807f03da16ec38f40218da601a40f6802108ce149c3f444e78a4e1d62010c7150db61ca460c80210e4e05ac191836506d2355a010c01b09c207ec12a816b0042139c3a387830eca07a467b821b160631ca394c6d300d216ec0f646db8e521be436d87008e57103437b47298e521b8403587468e5301c403686dc8e2b0ba438a46db80de1b6a38dcb450e362d1a393c16b06460c946aa836f1ac11c7e0b58325064e2d1c5a483dd16951c6e1b08b4a8e2b02c460182d70e17067418c46f596622d42277c6d3016213ba0b5c16b0dea0d7c60c416b82d6095c38586da820304043a7470b8162300c009825700361bd41af807d02d61be467b810116520fe438346f582d61b4c00d80130dea1c0423386a903d91bd6388816b82d61b9e16d8d5e896714f43e9449f864a0c9c1fb818d818a1f3a0b5c16b01621b920b5c02102d6139c058821f0036004c03d8323064a127c3a286dd0e8e1cec036820d166e2cd41b0818c893f02c412c8cf71806006c009807b05b62ca408080210646004c1938e6d1f4a2f5480243d7978a2c420b5c16b05b61b9a0b5c2db01623e940b58319033a0b84601878705af169416b416b85b612cc19483271d7a1b4c012832300260464736849f09560f5c0b5810918c6312421685b51a0112ce058802109ce172c18c819b04360bea0a0c4b30281127e39784850fc50506084814087a70c8c193849f0dea0f4a384cba120611c0e62f842d18851bf6191832518a210b461f46f7864a0c9c1948c5318b20f7462746f58042004c7528ec5015d1bae18a83a68da71bd436986f50dd61bdc380845b0e111bde22e845f0f511bae22c86ea8deb11645f087e10faa116427584d909ce138438584610f561bae7f686ce8dcb149c12c46a180d61a82369c7d908ba1c42367c323064a3a441c246898b4a16f2339c1a70c0d19b61188cae87af0c8c19483d7172210ac2208da88acb08c45dc43d786460c9c1948c4718aa3184633846b084e0f5a277c02109ce086c67b81ed0c8a039474844c389fa2be2169c5a505a512961b083dd10ca1a246e0448782a60bd21ebc7d707ae3be458587df0336130c5f643df85360a6463543b18d9e356a1d5c4c709550e9e058876483db0c8c1928d9907620e9c26c8323064e07b43c184ef07be390c1ea83ab0f490f7e26c83a709c214a41ef87470042139c380806b0dc209543b2821b03d2338463c82251a0507b60f683df864e2dbc1928b6d074e136427085290202406c5b941ed83da33dc17283a707be1d1c19283271ace358c6748c0307de38bc3d343df8e8e13642708325064e080c6638cc50a52332c080901a876307b41d3832316ca1d1c1ef8d5b04060ec21efc2e70e8e0c8c2778cf903fe0ec667b8cbc83db0e9c0f6876f09d600941d884870f0609c4649825d0f2a32bc64982851f5e0f7c66a4487874e0ec43b78487074e1c041718746890f07b41748ca087bf13ac01284d900261674779811e87630e9c3b781d50e8d07b626c801303c9065e2fe85bc82e331ac2178dd882df17f42f6414988b226c209ec305032d0406192832715bd036e24b83d6816309441f78101090e02c406d814904a605bc0b887730ef6) (ReplayFast.packedGroup 6 0x3a943cc401f822e008401180af1d8a007a057c1cb039e402c6cf401f8022007c0578346822f00840e881cf0a9606fa011c02303a2073c010854b001208343cc402383a2073c010854b00461e6206ec1cf0396050459980e51b3d008e0e781cd02ae0c0c66f80dd001206f418c802303d21d4a011c1cf039631fc01181d5064e0acc3b44023839e072c63f81d11a0a008c008873f05ca1cf408b82871811055e0e881cf0042152c0ab81bf856609820abc009039a073c66f871303d20c9c38e40dd839e072c00f8011015e156c1a381cb039e40d4644402182ae0f8406e8009039607340e78021037e14f4223832903d20b0a0dfc02102ae00240e581cd039e1d6c3cf81e9041a337c671822f18e100860ab83e10012072c0e681cf00421d6c0f483ef02ae0f8401081d1039e121c39a830905661df2010c1d1039e0bdc2df848700420af4004854503960734304853d04aa06fc161cc7b0442338a12ac009062a07440e68a9719e634ec0f482c30ea21c4c2fd848b0d923bfa0abc00907c215140e881cf04aa008424382d90f121c743c8848b061e18240ab425587c2037412a879105da14f42234327839607340e78cdf18fe07f41748d0884ab037400481cb039a073c226875b0f3e083412a8d9f19be31fc0a08326889b03741f0853d088e09561598254888f00240e581cd039e367c6798cb31a2e03941068b5d03fe1d0a1f0c0dd04ae00240e581cf0eae1fb41f081e90f1e0b643cd820d060a31fc0a08d9f064f07f4072832685b307440e681cf05ee0bd42fe82d887c307440e581cd039e0f843cd84870e620c3c1f7ccdf18ea089467943e1801207340e7820d060a337a1e9c305041a345a1d3c1b90d210cf603c81cb039e2ccc58a822516b90bb63c883050f0106fe0048329061e07a438e40dd81ba0bb20a0c1cb039a073c66f81ff18fd03760e5801f039e00440e0833d0de605047ab80dd037e159c0578735013e11e20dfd04d037d0cf619e81cb039e367c1d3856720990e9e008801f015e0cf41a3c1cb039e367a19ec0090396007c0e681cf00220ca419e80af061e0c2c384871903d2422c38e433d8652074400c81cf0022159c243904d00f20c1436f86ff00d606fa194c1d1039e0c3c1828743090e1c4a176c7eb05da07440e7830f060a1e64243872c864f0ba45a142ed8ea6072c00f81cf00220bb40578d9e85db00240e881cb039a073c2438799041a337c63f81e903aa1e2c17e8776858b080463c42b3a09207440e582eb20da0aca130c26105fe0c2439042618eda0c0c38c425584aa1db4182877c84ab0c2c17f879e818f08a41178c828013002406387528013002412980c704aa0bb413082c50b6e0bac3bb81d1039607546558c91050a333a162c0190396073400882c484c3031c37680c7001209841fd87cc8603324464e827d17e90bb606387e6858b01e463b425584a200220dfc1cb039e0f5a063c0c7001206fc12a837d098d09560df826109da008c00c84e30022119c35484c1070a12541ae841b1fdd06fe0df84db09c614a20dfc26109b6007c27481cd039e004412a854f0ace093c057819f098a12541cd81bf1c060f520dfc01f09d2131424a839b1c2e0df41ea41418032004403c40c780120b14063826109d2136c826801f072e004484440c789d2098400f839704aa031c31485ff037e402c072866b1d4a38c40a082ed0a7e15043f642ed839607342dd8cea828313a400f83970eae1d343a881411b7d06fe0df8e3101d60cf433a42c58012094400482c5209a1b8c13087b50f460fe40e581cf17550b163718009058a3cd417682530f850bb639284ed0046072c26d81cf00220bb43e38467204207043dc8683092e41d4305841b013e191408f843b08422e1a176c00904c22fe43da42c58dc609843da84db0022390424c84a30f7a1f1c3dc868304a61f0c2a183fb08ce18240e581cf209a14f47d4860b0c8a1ab421c869f0b81098606785590c51097e6ca8cb1051234e2004c7390df608443b08301058a1d8c36c82e100120c0417582ed0ebd00260e881cb039a073c64c8d2d1a120024672421185d2083e0e881cd05a50766304853d0bc50026108820f04c2097c0ec81d700110c06162876306020bfc3af430185d607440e583010ebe0acc7d2906c86030b143b183011f4a1c5a176c73903aa0b143b181d103960ba43b0825d19190b160e881cf058a0bd40cd9074858b07440e784870e2e13b426d875f0a960bd43b3819b034a069c18682ed064e16740e881cb058a32d2193c0111c250bb638b875f061a074401181cb00221bec08b810705da2fc2010c15b00410c962a9824e864717a42f985e685fb0b947d24193841a15140c9855e83db17f464382f883cb0d1c349869b07c217e4226418d8212042c456415180263ab4054815082e3197433740018ade00042c6416b85f20bd429b8f94829321a429e886a82831d243ab853b0eb5036e60086b3029205c205dcd9901b602ec1b6836316d5040600985cf0ba6414a06ec75b0de601bc3d840db81762d7c1b38b6081770dac1b983711b2d02c621c84231b5501fe21a8433083e36b203ec4850922272a012cbbf1b0e0594619402183a2073c2ea82fc80373ab40c1401389de008423387d900361de40b580250646004c194807d0b6a41ec382407d8b7613ba010c4d909c2)) (q (ReplayFast.packedGroup 6 0x28741d48a24855b048415682ab0342069c0c18187013a180425c84bb1f0516ae17581208817084c4ee86cd13d90c767b68a5886370c6c18e8a9c857f0d7c1aa89df06e22a72109c2130b6e0afa109c66f0426290c141ca9b045e2b82109c2bf0816084c2dd8a928427102c1418a690cde28c414f8a1701ee09dc7708212875b01647a74213875a108c2058187013a06b425e81a113b6084c54490931eea2a2c4fd8a8f01d6112c06a883484270afc174840b0cde28c414f8a1713b60dc42d586770c1a0eb4211828314d203dc27d82771dfa09c426f821303ee291c2e285c1009e3d0454580d30dca0d52109c601034e0bec0c3809d042609448328a99046227ea2cbc02b009e07fc03a440b875a19bc14d840b146610b414e8a0d050628b415f866b0d2219dc30685f314523d3c00585968d2313e41418a2d04ee061c04e84bf0b56274c01d8e5b1bfe28d40c0836313e200c419a45f38cde0a6c14e866b075a102c506859708b2002c01d85f3146a32dc2e0466b857e16ec51e45978cde0a6c14e8a0d050628b407b8f8488170a6c14e8a0d050628b407b82771e090eb633783ad14762b5c14d8a90875b102c7b08f650759158e7b68a78857f19ac13b82bf150e29ec14d829d145e37bc50a43b9803a087215fc66b097612f41418a67083a2a041dc8a15034e06b40d581a10b6a2a0c2128277057e1b042b1802e877319ac1418a6704ee061c04e80f71cc23c945428a2f046227e2141c66b07720a1414182810d2216dc2cb8a148d231a4451343b984b609dc1dc81211f350ee612d83b88d27274c4f88187013a06b40d084bf06220f248498a3901d628dc51a80d51eb51a4654382ab14850ee63358a7b142e1a441dc82ab14611a4633585b714f519be13b81208cd70b6c32ec1a1063118a651d844b1efd0a2e1458c048c4b15bc27c8e231e7a19f22fdce4514190afe15f85fb142a0a3450b45fb85260a6453d42bf945e28341478a3080030afc00045f3897a12fc2f94113826e00d408984b68bf304dc67d45f38a220d722f7c5e313ce0da456445e9883a2ac21dcc3b915360a0453c45e78a2614a22f1c36b06ce278a1aac4bd097e0d522f0cad50b822ada2e2ca4703fe276a08ac035022a39c419845c1889638ea1dcc289053629a21d6c4bb097a0eb420e83b9144116fe225898c8b7312f425f837906a916862b6856f0b4228ea2d7c4bd097629bc20e8abc8b4f12f425d8a77083a2b522d0cf6d1459165e7308a2e8ac704d409b89d889d713ac4d443c186fa3e020c3c3c1030d155e5378a7107ba29b20c3c1870ac6155c7b94563897212ec03e85630906234a2b1c4bb097201f44674557830e12e446484b909763e2a28ec4b912a9103605f85430a7a368a1c9c56b0ada15bc7448a7285fb08c456c42af801a007408e4187830e2a3c1e082af081a12040d081a7030a180425c830b060a0bf423584830ac625dc7b88f0885fb180425c81a7097625744bd82fd1f4a14746f982f8855f061c24081a1034e06147b28ac6830f0f0424081a1034e06147b284b9030e2a442ab8393137e0c2c2ee82af12a9155e25c84bb13960c2c2ee895d055f0abc56b4393897212fc24189b30aae2af41ee8ab10726120484983d08aaf3dc452f822915a9061e25c84bd097612fc0c389af1f0e26b20c3c3c1034e12041c981870972155c41b84eb07f2149c4c445638972069c24081a1030a2a342ee830b158a2554157c2af1f49155e20684b9097612fc241883f131e0fec29389c8881b12e425e84bb138e272c20689be8aab0fec4d4439387820e4a1e2c22b14550efe5208a2b045627c21c9c393097212ec1df89a28783120430085ee877f269c241899a87732b5c14f8a3a875b0eb45138a0d0512284a1d6cfa114f20a1c52143a18ada15bc5518f6d14d50e4e1c983a107720eb455d43a195860e845664393897612fc7298393077e2aa41e289fc877f0efc1e08a08892f125c72c454b8c0615542a8854989ce16f228cc70919be2e8c1118c7489e30b940f6870b05a913be38589e889db118444244eb87f626f2274c0391dcd139e2cd859504a9103e077842f081d114627e8037085a2122227c44f02521142271c15b0baa1af417c857d09c3062c75e44db8b4616f226cc6370bc1017e031805e898b149429082548917122c6f84399873214d42f744b3996a0a2c64644a5819a009a251c0ad1f8d127e1fd8810889f113c77d85a704e112661e58df509aa378224acb7b1b620dbc6e644858b9217b223cc0a701d5113629f83c72032158a0e6c513039a13fc70e85730a6e0952223c5150a31004e00985968827004c2d743f1802641ca1f0c0130c490d1e00985c4867b004c5e9432d80261682194c01320a50c9e0098fac862b004c78d4269802609a2183c0130aad0bb60098eec85b3004c2a442c3802639a2159c0131bed09860098df8804f004c0134255802613c20e5c3790a5106fe18d8865006239da0b6cb8f045631c2058c4350161056627a84a482af37a479b414188ca1b1a06ec159082502be230832c80470c1c0b6402187e2339a00fce4920e1006621e90168023089459d40098012006400881570046083400f80dd02820cf200fc01f015e00820abc01f00423a940e881cf0a961e6417f82b30eed045e0648e08815f3a943a94023803e07440e780210a96) (q (ReplayFast.packedGroup 6 0x3b240df80850ce10bf601481c3042615b480741ad845606b2173c5db0d91071e7dd85a0835b00a427c81c3006a111419a867d0d321a0431586770cce12fc0018e5b0066084c0d681c702b20b9c71e82bd1f8216bc7b8831d14bd0afe0148033076e0ed41aa8a0882230afc08881c3005200d417e8331096e388c2178345055a16d4521434595b63d8456842fd806612e425f839d1f32149c17e431b806600a41da8a4085fb12e447e42bf857e1a043158111005200d410982ad14863d842da85b7147628f47908a2e857f000c7dd82be85cf292c7b88a44857f084c0e1802902221a4a0e3c02909f219f434c86810c56070c10981ad15623db47e18a6c838700a40198003042612f425d84bf06be0d841b681c306ae2acc2da8ab909f2111471186250cfa29b434c841d156215b42c64111806600a40018213097a12fc26186490cfe04441af836106da0d5c55981c30b6a388c55c41c3897e12f4001835f06ae00cc0148361076a2ada088c2130052130c324867f09fa00d40198e6b10ca3b04504839f06aa2b0a019c0331592071c08841ad8052111401a8213030e027425c84bb1c423dbc816411180663e045644033822200cc2258ac7022200a41b182131ec23d947b68acf14e23f0c50f4111800612fc72d8aae806704440198abb1ee20d5452e8acd04562802088c4b9097a12fc4d64033822200a41b18459000618140e18033057e16f41738e3d03590afe25c8187013a12ec2cc8283a09212aa019c029065600cc36341c3842612e425e895a835b00a45678a4d09f238ec716832e82230e2425e84bb0972270a014c0290221068601c80e502af1b54059411180060444552906302222a9455081c31552071c0d684b9034212fc4fe83d50462055c25a8a32838f0e0c00141c386aa27f42f78aa8834f137c26b852882232a8425f80031cb62a7418d80330d8e2aac1d0821302220f7454f8f7114b62aa40e3852d09e6069c28e82e70b1a38f435c8a490a1613420d3c03308b20dd2088c4b9097e26a2019c1a10b6e0c62014c3410007061c04e8003005227740e182bf0a0a273a014c11105060b6c30285bd005200dc0018283034e07f44ea811113ce00cc1098f6113ca108478a86770d02190431580f11e42275c4e882a90a39069e0018029034e192a15fc0030c0200a20e1c1110729069e0018187013a0d544f081a71eea27720d3c003006600a41098ec1075227aa088c5b51f0200cc001821313da0df44ee81111eca3db44e88393201d044600189ed0066279432e856d081500ce1af8f810006178c4f3400380060d7c7c08110800704440d38f2d034e044400182830052080c0e18033097212f425f84690a4e3e64567403384260a0c01482030986191c34c84fd097612e40d38187013a129c2ec8111097a12fc01984690a4e162c7cc856b1d122b1a0e1c4bb0972069c0c3809d094e176400182830052080c015821315560e8427d81c30c8e1a642c541a7850600a41018213073a3b040d38aa9045e2a220d3c3c10223181414182db000616f2019c56d08a1000e14180290406084c0c3809d097212ec0888033000616d415f8aa51d820e74254818105f9000e0c3809d0092141400182fc806704440148187013a069c01985050b6a0bf20d3c4b9097a0d7c23482be8067061c04e8f61050600a41018213097206840d384bb068a13f4760839d0952057c0c183550b8a04cc2f98032868b04442da8aa4822300a4141813b040612e442a402985060ab44e98111147a04ec0148345005e10845199093146a112c7b4439585060b6c1bac6050b7900a615689d30052044451e869b050604ec16d8213097a1a4451d84251e42189c30a864f0c52223a088c2ad13a60a0c0c3809d035a068425f866b026616e41ba8f75022228d44f880eb146e0e5451c45b9842628cc2dc85b5146a290c1b286938b42403a335c2ad13a6084c50683450b7216d474f8a35148628cc2d0842d06ca2d8a2f7cf710456296a1aac187013a12ec25f8f78850719ac2dd8283055a0d5451e42fd85fa28121aacad9045e2a4a15fc35f06aa17bc55942838cd60a0c15f85b713d90afe15f89d1087a0bac28e45e386be178a15fc5871eca27942b684230d26277415f840a8d270ab44e98187013a3dd4325c9cf0c0308c44f5440b855a274c4ee80370815178e1aa85e313bd0afe1958363057d0a0e33586b305d60a0a1a2ca3b1eca2832141c69b042616dc349802b0c021b1c14184fb0d9a0e842c686bf0c96070c0ff83451e851b362db82830056084c366856f0ada1b2411785a68d932a447b68a688d8f3e743638aab144e10847b28ad68d8f3e7421c84231efa2862300c6930426061c04e81ad034212fc849860115722b3c0888f75158a282c07583dd01aa2062300c6010a3b084c28e4601830e0274211843d02223dd43008f6515aa08c45014601897212f425f8a1b143e287430083dd08ba26b2349c69b055a084c0c3809d148616843638a0d1eca28ec2118b6314663dd434946c7842612e409a88668d671a6c35984b9097a379a359c4b913111aa61e78e1a8d370d7c1b5837306aa2aba348c6051ec216f2337c01520c919ae1568a2f14f608bc542428b89f20a2a32ec9ed13ca10b44ee42ad855a1972300c2130972219a2f9c0ed01de16bc1d48ad4855b391415645c59432) (ReplayFast.packedGroup 6 0x35741b78d6c880b35345a1836f1a950f16047816b042d0f065938bff026a33c21dfc13b026631a21d6cb59026630da1d4cb430bca353a1d0c08d1fc10e7e0d2819f030907c6016804f00e632e430984c903e10e6e3438406866310cc202867b06610e566a9829f18350d861b08d8a87270a5c65a40b3838e02ca1c6c0f7004d039e07380e1000d0e261c4838d0fea04343f8438d8212042c40043898ff6206c0838804824f0c84137812705ad0e1e1f8833486eb03ec0984361853e30ca1abc29f1b210d560d58270868b0fdc46343378ad23fca19ac53507350cbe23b8672863b0bcc10e431b87e211f210fc2f3043d04060808028862b08bc189c22d17c90a1e143829304f63052143cc23050e34ba17ec31501d505ce0b984b317e10bb648b88fd07ee2044838890a84cf099c27842e79d320f52030c2430af90176030805d000d01ee222838d1ce201ea06fc03b01bd0b5616a82e718ca10fc62242e7884e10a462642d5a03a31b2164c1b91d4d0b1e4c189810a82265202fc05f05870b0c09d813517dd0b0e589813715ed017e8158b1c8003000402f42c180023b9a15fc00109d1073600081cc857b000422342b18002412a156c00108e90a9e0008506854b0004777428b80023852132c0010cc90646000819084c7000420b421380021c320e3c00120010716000857a838700042b941bf8002415a0d7c0010a1d06b60008e72835700042a3418780023c2a07ec00101f9058600082ec82b3000477440558002015208ac0010d45044e0008e868223000473240f180020b0a076c0011c39037e0008e12810b0004706403380021aea014c0010c0d001e00081ae800b215481d890e80070fac7724001897e000c01480330002396c0428005055a28d40ac8a371ee20f12002c08500061814002800714821b0415582b10b79027626582c6800b00145124085800a00040428231144902160008231000e021456c8029006600041db809d046200c427e83370cee18345318f65097e000c72d85e120c2295204ecf6500520004003822d152610845484085897e000c72d803300520d841b68ab2800f000c25c84bd000d000600280290656000404289ef1eca3d9c7b18a050b6a282a042c005006600a400184bf06aa396c04e8a1d14360e7c1b083dd010a3ee433b860d0d1e3ddc79c8a0f1422016406f4085800a17ea003c38308d100060008355000e021404ec0030072061c04e80e50cde38d2042c02909fa00140198003097e287472d839f14362d041b083dd0cee18343478f771e72283c8308a10800f0014014800709ea13e45128f891481001e0198029000612fc72d800706c203b2003c4bf0006396c1aa80330052001c02c8e45063628d451b832f07ba19dc3478f3901be28aa003c4bf0006396c042800701db391451a40859c8a28a2003c3551c8a00cc014831b146e0cbc7168f768003001401980290006084c0d58605097e27bc00389f105561b0472d89f91cc20a944ff8a0b05aa27dc1b084f91c7a00044f94007941208bc4fd4005800a3dc41aa800714c627d45044007800e00141aa8f71077d001e04285b50052001c21780350386001415f83310cee19040778213022a0d5425f80031cb61b0415380ed02c627dc50280f113fd03b600180851d2a16d400282bf000e03bc014842f0386084c549811314f502160028355070e021453281c515c100160038029085e021425f80031cb6070c01980ed158a2ae41cf83dd000a2b6c1c1898481db00a401980ed076a0e7c56140ed8b6a00a4003842f097e000c72d81c3006a084c19886770d021834320862b01da2afc5568f210b8203c453f8a4b075a29ba076c213005200d4003842f03860cc4340862b097e000c72d80ed1e4200142db8a7c800b00a4003842f006a070c19886770c821a3c306803308960f74002840e81db00a4003842f006a070c19886770d1e18342da84bf0006396c0198ab307ba3ddc79c8a5120c22982003c085097e000c72d81c3005200d4019832b042604440b084f51cd619dc306868f037e03b47b08ab1157a0f747bb852b000a0b1c52781ad000e38f42da8a7305920d145408f9d0bf103b60df8029006a070c01981611cd619dc0428111158a2b5c0768562837f0584042838706aa06fc53281c58456282a0dfc3551ee205847b08a5f0456280a0b0c085037e2b82076c0ed0066021425f80031cb62ae41ee81c304261834333868f1eee001452b816104c506fe7b08ad4800b133c2668004835b03b425f80031cb62ac40e18033042618343338f7704c6293c0b0c2bd1c7904460198029076a0e7c15f8ae11ec22af2042c03300520bf4042839f057e05842d74085810a05842d34085805213e40e18035088a0cd433b868f097e000c72d84bd0976021417e811102c206b41aa8f5e835b00cc25e84bb0b5e3ce42ab83dd0bd1058601481c304263f0a088c085005213e40e18035088a0cd433e86990d0218ac33b86670426061c088856f051603b41c682650b1e06c472641118052070c10981610b210016163800506910216118822b035a0214088816185fa0b9a088c02909f2070c01a8445066a19f434c80030426071c2c74085838a00a427c81c3006a111419a867d0d321a0431586770cce04440198213096215bc14580ed1f460e3416082650b1e06c418981eb02c2))))) (q (q (q (ReplayFast.packedGroup 6 0x147409680f10aea3d2a25bc67b0d260b74171886c893b251447e82ad05c621f2156c2ad08ab38cc0ef8e38855b115434d82ac88ab0ab409086b28587075425b42ad91fa251443e82ad02420754589806b0242075425e8197104e09440df8e01124e1b2c4b342ad9dbe0ab447e82c303aa2512161c2570d722c4a156cedf1c7213fc7f981a70a52144c47e85f70d7e21f42888c9b05860ab476a85bf193d0ab628885ad09fe115483e81291d261674156849c8d7f19f411781ff19c91aee2d180048d6712dc0ea86b2838703c40e18f4a867b3b7c35d80090a3a15d419e8f4a8a3b16b40d6412d89fe0b6483b8577025a147235dc6bf0d7616ba35fcb1d040231e435dc4ff0bcd17de27f84c38a52144c67544b78986219a169c4ff0a52144428e4127861617dc7d441159abe1a8c42a85ad00123b7c093851f022a13fc2ce85750359049e27f8ff3034e14a4076859d0a26172c0938b3f05a601b425b45f78bee076235cc87d00d6209a359cb1306e63272358c5010a2214a2351c8fd0d37215434cc461121d1a4e42782df11dd1a4642a82df11e11a1e17182dd10e10b161628b1c8cff19fc16f88588cff23cc29e88f48cfb2c4c5a1822f16a119ee49b886105c22382338cb7b16b208bc58e466f956a32bc1488cd4872b0e5464c427381f609ca336cd5f1f4a02d2335cbb3193208c46a846679fb23f12193c32707cd199626782f68b170edc6bf44c989920d62239c1a505f50cd673c83ea862b0f641ea847306690c4e189858b06290eee14d901086c30d8465541c98d6207241dd465d8802404a1ddc3bb1b6a0ef45e6464f87e6100441842c1939a210c1fd89b282fb3a3c0bbc03b02fa05dc160464b88ca40fa324c3f312a5162e119866c8af70714262455b8b1615ec1188233195508b62ad822c89bb0d1c2f6432589ba3a2c192408998122ffc617808918610436086810b108d1816302899a8c8f191c14d82811a7d191e6608285191d05ce56981728c0b268422e88848a6318244df44139f9614c216ac19907d508de051823682af00e40ab425584aa0b542218412865f18144de40ff865e178a07dc0ff01f6001a298ccbb14a62e6a212c531084919066d0889a8c5b257c82d881c8c570a1414d8c908c5311744ad462785c600ba303c6070af918966c38bdd02c6316a134c5a504d1185626e84d509ca0b9a307c4dd09aa14a2276c4ed1335181e7838e0a8c0b226c22e89c48c0320bc4cc83fb1349161630185ff0b0a0c9a213c4271bb10d1645d834511a1127e48b849f121510de19383ec87c300241f0407b887a10da01ac03500f511e6061847889df0ba427745fb86f63cba06ec5cd01b909a67f582688bf3123446945f38bca23220f9ce2703e63f8a14cc299053630aa2f7ca3f1b622f941db8dcc899310cc26443598bde0d6444845ef9b5e36cc2218c46899310e426445e9884210ec61245499b1635ec2228c3289630a6c1428c94882710ac2588dac86cf147c209854886c70d9c6ab83631ac117962478493137d09566808255160e0b522f1c0fd054d045608a8012847308e401444d399de32ac0ff8b5683eb07dc26981f480bb01740fc42b98aee0ae22f0c0a50152009a2e4c5c90051051609281448bb306dc05680ea828b05140f2862c8ba7174c101820118e9174e58a81fd164d171657e8bff03fe2fc22dcc3b5077a2ef21b3c36d06ce35522d7c20303fa2caa2d4c5690b6604020a8c00902a206122d3c41901b50d767568e5f06b914ae47c852b1245168625583d88b2315ac58f45578aae08941178cde8ad715ac59e458f9a1232641128d50881321941db84088b1b1634587822916291636112822f166508b66cf8aa7044e08b4644458b97be33341168d88862b2e7418a8bc08af72e6c1178bbe8ae72e9c1148bb28a3b14746618ccb06d62c6a2b7c36f09f915ae1108b5c8a6b0dbc29a44fd89fa07fc7eb4565a04e34a22b1cd2504423622297cc83045232aa1a8c351004d0e6e7bb83dd0735022629780888aaf31c41148c74811302241ee860f1eed151e68682211aa113de101829509ed14d602781ff205d14b668c8cbb044a3692295c1e912c91476806837306ce2c6210cc5370431143e287823304522eb2287cbbf045634420b6c4e907ae080c100816d19d5141e29b80288a0b2dec1018cd28627363c1898cd289f708b45dd44f3845e08c45d944f18b62073c080828b0a6e3e9a269c4d31e7d12a62548233044e3432254cd5104563422242c4a9090a12ba274ceb909d208ac6f544e9972608945d344d19ae615946504477836a201a236c47708d9133e2e985cf0989133627c84fd204a336a265c0db005d13261ac8c6c898711844aa44bf9676346c1b78d22897b180c2de44bb89fa32e2205c40b16a1040e0818e2688ab144422a4495892a12ec5b3836d16e912ee1b883731b4912e61b883731aad12de40582df0fe50d76000835c896b01740fa44b3859a00a2227c18b089d12c622082d484ab0b542228d00847308e42d48254894f010c7e4447d877e2c2409b8b7a88ef2e24571813715e110be217844517c511d607e8e80885b2e0c5c6842d170d11b65c48aea88a33c1c3534447895e11b41ea4437888a110c6d74359887610f421b8db6857b0af41ac44258a6a00a220ec88b1b61105e0d58df2881f3e5426a8e428817) (ReplayFast.packedGroup 6 0xc9c1624105800a004408282831e5200241b3826904950a0e73785bd0a4e147c6fe8f270b3e168c005800f06b63a0406d836313110416002825700120044082859b0b2a0b642cc85270a3e16b41b380ed13261094134832f07e213a437a88fd1f220cf42a0882305060f42197c52704d213a437a8f9109710416008810505750cb647e885508be2452193c25303ed008e09d8137004611b41198afc860f005400b8b9700010b76005906a8423084415d42c599d6174c162823315ca08045c742d3865a16f2162c1fd040608c457342a99e0e096213dc229045e31f210ac21504b109a6299853701d9092e2548573177508460208cdc820b041482481fb9fce3e3407a80f301ce3bc20e6c54719450416082866b09f6328a0c9c065070905368248cdc8273012475d411984863802026c33901560132082c66b09e62a52011c47d1e2100160028139029a226c44e853d004621f410884948047053444981cd0272227444d80050022041408c90490a7a212c011830f087635fa08cc5210a4a0044737837720922274304853d0e1e212c18784910576161c2d6859509ce0c8c21286d1064e1a94789888c820b1484449889b0a7a004408281192092008e29e884b061e1244011887704ce2d747e7820119e50466737804919d641247c68119002e09a40fd4023861e182429e85c30326008c42f81b304a21ff2108ce6f0a02130a0e6c139029a227444d853d000a00445a881cd11261c3c2928521042216b42ca84e7084a35a41258c29087635741bb8d65064e35b41ee888c8497398419e4211858a35e421e8423185235bc0248210839b21f41b8836b1aba1ac46b2414d8272001400881cd132609ec29e824b08fa053415484da849704e40e6899304f614f4002824b0b463c442de82a99cc217da13dc99108c226f2125c30716a201c47cf8988839b04e400280110a4209ec09d82e1029a136c0e6847d049625cc29e89708497195c0978efb0d2e16320e6ce610552389c169897305ba25c20a6c2e102760c1c23e90491f1a05347308b1f19d615ac12581cc829b065c25e81bf029909ee09c8005002209ec2d683911e2200247318307065e41241a8853d11a20c3c1d44351937e234c0848afb183a01ac2f484331086309c22384ab070a029c055841106a10e46008827b0a4204e40028e61001219f4273806b067a357c421853d10810cf66518ceb1aa208846868533039909ee09c827b1e22136c183432f9cde0ddc19c805f046208942368d0b011e3d42183c32f0a7a26fc22e89c684f70d7c09c801104f6136c13b832f060e26fc29e8b511af235742de8b630b3e15b47428d6e860f11744e3853d058b35e421c8d5c84f7149409c801106ee012434184db065e09ec22e89c70a7a35e421a84231aea35bc24d80f884f726fc4da853d1aca112c6b78211a0923d22107c45b112505364b5845d12dd04e6008812b875e17f40a64103a0922112002c855000a1a6447e40058206215409d81390ea600446af8811000a168c1d789190256152c0a0412b922e127c48586c50d6e3aba08ac53d0c12122a081c6a3122e040c0698115120a14fc8418d6c822b040c06989170ea62154008811506ee0ce400285a3075e3d4448c8fb50a7a127c6b6411581a60e1408a820f169504561c2839d01a614941af801104ee04d408a8ec10256083e24f834d000904ae64e8f8f184504560698d571cce127c06a825907d62ed47d283911de1040e6af8810802703840194011802223a41078103022a048400882c502563e9408d88550a42017c149827b160a305c1df81d1042208940098533181904ae08a80110206083c16288550b5a1494293852102420c1c7f581c30b5a3fac292852702550c1e33f8cd308fa09ec6f68d44858b0484337420f82061152096c2471ff9040e00888e9041e0454008812d000a040c348420f802223a4008875310aa083c2d681150a42149409082c51f4a004c078890f023614cc085805f1a16089461442c580220454293891710aa246429e8b51026a0ab4614420f802204b635d85bc802304b4090811508aa07cc2938d5f04b2090c28281ff040600420ffcc85045232ba0f9c5af058904b608a852703e6083c09681fe85bb14f467542118a4214940e1420f83e60b741718871025b04b410881150a4a083c095c5ff025615e418383219abe0962161c30b0a7a32ca107c1150a4a084429081c2825b07cc0cb84bd037e04b40ffc86705c224f20f9c2c310ce0cf476f82c3022a3e944aa88b1023618a4084805f02062bec29082d303fe2ff2081c525041e04bc5038e270206387c0f983210aa6133c076433d8586219c2de85a30c522552169cd9b1fbe40fa161c1150a4e04541618edf1abe09640ea80090a4a14840e1824718fa328c1148c98838716b40e142c3858607540cb84bd02423294014859f0b4600bc211843d193e3a145f742c383aa0b0c0cb84bd02422c4c6af80290b4601ac41e845d106d0b0e0ea8edf00122c4c03581150a4a16b42908d5f04b20b0c2c9830701e10b0e420905510850ab67d2811a822b0b0c47482c310aa045415682c3097a065c16f81bf11e10b0e08a82ad058612f40cb886705c206fc49e42c3822a12f40cb82ad025b06fc3434115825a23a4096849d022a0ab2096c49d055a0cf416180091dbe13fc2d682d30a3e)) (q (ReplayFast.packedGroup 6 0x8461089008876303ec136435786ae0f7c7ea8bf6875b119c7074387987232c414f8d9486af30dc1ab8cae86a30e1c4a2416987d601941a8402582d2009218dcc671bba10c46eb40f981f2055418d43a99b96373c2148dc48723168c7a8438792be100c40e43758c9e20e41fa89aa84df138413742f9899e0be20b4c16702d22e121b3ce0905950d8e41b8843090620fa1b0c2af02e50d461f483e7019a2de218dce8501f2137c18d42cb86a218020c1c1a5033e060a139c2cb059a09cc339800686b71ff444683fb11350d4632e883307e62102065c0cb09490cf62a2854311ad0c760da86a081bb03741364261863a34d204cc09904c10a266538d3305123602178c5811e1109ce00382f104e50b164658403100902c60588491091e2422058c8a9091a228203fc0b100fe0cf421f82c4867b01fc2138db2867321ec47d806b104902c65cf80b11b6e10846ed432f82aa11ea196c8d30906233a194c5f313350a062e582b081ff01940fb84b50a2e146c0d181a501fe115a12fc28104bd0c9e1378ff105610c763158d42850312c466c82811a910a1618e8327050a15fa193cd470502335218ecd911a6e0a2465742e791a2201c1fd88c685b33c1c6cd80ce858b10a46d4416599622fc40b28b948573160c15c841a854f0d841dd8ccf053a2fd214bc8c9013e20da141c0950639064629b82ef0772064213fc3f108fd09f6216842f17922f4213dc4911149092e56e89a68423084414b827f1821084661e827d1a79063e68c818f1a4d07261128c0a801f003c7ae416d81ee084a0b1cc33076a30ea019ce6d0065053657f820116b504be47888e905be2152095c2ef025504062c6859081e30024080821280670004293812f1f4a15a400480010b6204040b68527029a12dc090802904a608640b1856904ae002400085b1020205b4291851f01e20c640cf85b50562048413c802907e202d401984ab07a2109419481c504aa25520b6c14d0ad2002400085b10052148c28f83f101e216d4824821102da37f4793800f0b4212b40e482a704aa240c4b482e1005d05b60008211209215a400485b1020200a412982190a46147c1f880f10a4e09ec25681c9175605b412588f882c7092c5d5414d8002149c0a6812f825e11a20a6c569001200042d881010052094c10c814d024213a42b48001029a04842788162829b094c000904904222edc29182570012147c2b480010b6200a41f880f10b6a149c13d84ad029a102c20285df134d09ee29180090a3e16c401483f101e21682108d0490b6a391410842718a0e3e9a125c60b06de0f5a0cbc19711d908e6452830f123107ce5de8d0f045635fa0f8c285053a303a0e6c3e507a1070e0d987fc832f0c3c44f40978a72025c1c3823882c7073413d858e829b208c2958b24826f379c4c441338266028c0508804826722fc04f882c825714dc2eb4001898e0002081c181016901d607d827080bf30245c0822b187500460e7826909ce070a002c3ed019a3ad2000c0011cde00141898001008a39bc0028011001207fc02f8e6f0299017e280859504d213147c84001802200040828005065a00140088001020a39140ff40018002001400881bf00be0c4c09581371e4e01d46c78be508fa31a40b1810280eb065c42c405f8022001400081bf1c8a01d4338805f02663914338807506de36141178494826739147ed405f80be0e74336405f83e609dc760805f19a501d60998cbc80bf0c8411d81ff03e609dc0168ec109ea32bc63c8695009e07c434080d30c2e01d48248e9700bd06fe6b981bf177208cc6a741bf9c8a38dc650419788da08cc1d6413b80c609841ba4137826e04ec1198b7b0402340a09dcb59040233c209bcaf104022e92099c13b1b61033e2ac80ce800300040028011026e04cc7378312826f04141964133802200241b385230a3e149c000800504ee065c6fe8f27001606fc09980bb06b6168c2de8269065904ce2f78527026e0c9c16c82010266213a09bc00906ce1394291851f0a4e0b9c43c813708d906fe5a68d5b037e0b120cbc5ef09ca092c32281f3032d000628f832f0a4e148c7c88e450022095c00483670a46147c293800504ee0a0c0f9833901763f6c24a8225097e13941348e990b7a00042d1835a8673149c47e413397120efc099822b18190cbe12b82531f4a1fe40fc432d865a0cbc69482271b1d0cbe119822b1a250cb65d78be504522f02193cb7b15e208ac59d42d999c2340c1158ba4858b39142ae8b4d1ad62ee46b98d5b01aa13d420441ff83fe159411782251a2507fe0ff8cd28497356c715824a819f033c12742838762092a02fc47d045e017a125cb4d194233a46ad8ec1037f0dbc6b5400180161fe47e483d102fe05e4000419785ce241209dc22f1af904de12b82531f4a15f41ea8bd6820b090c7a98119002a099c10b402384622c4a002c005002200241b381370b5a149c09d8e610b36390c7378105084a0f54011867509da21e209dc0050012004409b859b0b3204142d683670276149c7c8851f04ae00240d6842507e2412425583d1016904ee293826907ae2eac09d837310f904de082800504ae00442de85270b3e168c19681971cde37f47228f27001e3a0482480db09962624464813708be184441e4197800a149c2de85a3065a12f40cb81bf0a3e041400890490422) (q (ReplayFast.packedGroup 6 0x178417281f500cd03ae12b822d08da05e472c8020806b057c12b8e6f1ef60aac799801b07be010c1d08e59004231746a08da5006a375206ec5ab01b9030e2078e2901d63ab415080c310e9037606e820ba0de131a0e4c00d003a3f4404782fc81bb07240798251037a0d1c105807705d623a406e80eb1fd23e540d5824102e503762be81a501c2030c750824d10ea128c1ea8427048209ec1cc84b301b9082e1a38251089e0cf40e4820b04ae3e6448588db047e24620e4c0f304ae08b407080e508f617640e48347122e215411c853d123108e648788a50472042461d41c9a10a072223dc1c9210a095c1a3847a87af11f411783d688fb32041148ca688f7199c7cc846c868f16dc12885ed1e9a08641a3447982e623a21a3c1c900120d1c22dc5b70bd907262dd822d01ca040407080f304a206f412b8e3103fe0bac174830111fa0dcc2db845b039204d4426446f8b76131a236c5631999072662e81c917e90c0e1818974880b2b942028b1e88b70484071817282c305846af436b9f4a03cc164434980a20dac1a4442f8a6610ba166c60305990af67bd82bc88af01dc23c4097839e025a17cc00905f106462ff819088ab0024332401189fe004211fcfa90cc208fa209c6090825113e12b89168497092c19443fb844e0b042418363135e0fec4e443c980320c6a1c3c37d00010bb60698e3105d907de6378c3d04662e34722822f17f5026628982e903ed0186030834b048605a404c426f8516044400040dd9cea0e1c0b984af09560f240c5826f1d7a037204ec68f0c1a01441ee809d0691113636b8000889700cc12c4447830217c2110cd831a3e0884661443781260934213811088670f9c12683e8885f091c2864273924207a449d41ab835609ca209c5450a7a04f21f8c5030bcd0d5610184ba85a3095c0508808822717f408982d0859b0b341aa43eb85d21a221efc2a103b90f0e1e1900286e30dc435543bb876e03542b7405b80ee0dec02d437f80ee004e1bd8080801f09dc0b98013001d0d5e03b8e1886a701dc04041f183e234c4615434d8012137219ac06d10190bce28085e684e709cc03a42bf81ca0afa15ecf9700010a1e23785e284d3049422f8f0083cb02fc36281e50c31058601d81bd04d20a92079c2eb01e6058407082699916046a0b0c2eb01c503ce17580f28253060400940f59e46114c08e40f3807606f407a811b1ed604740c0808501e6094415583350459038e01d81bd0549025613282f3012a14cc7de40df837a002417e4047884e00a201dc03b0082011c006800b01c604a412881bd04ae0fac1a680df045904a61288129084e08b2094c1bd1cbe0af205cc31507aa02e401440e380820944023800d04ae038c074c60f043608b2071c03b009216ec1c240df8436026629b821e80ef095c07280771cb60dec2fd83530c1e417c1288fd3045901de03b82e91f760394219837f00ee03a4373842f1df6385c30284d080ef10cc1bf80e9085e385c06f860506ae037c7dd83bb04ee10cc1bf800901d210bc70b80e304ae40fc09483b903460f7c27f8099086e01dc7e8802102c20a1a03bc5a300121314134807687bf10bc26d83579f760eec13b842f0b6e0d5c81f812907723b840b9435781be10cc1bf80e9085e385c30240df9f760eec13b86e7085e03a407180e509a216dc1ab8285010a037c1dc83b11fee061a1ddd0331c7a0dfc074842f1c2e10cc07180e504ae09441f886070ab60fa41f2437f8dce0d040728bb70cea0bac12886c107bd0a6e209837f04c20a6c1dd40998aee41f43024077885e039403b84c5084a026221acfbb057510ce1a080e51f760944218c3df07a910be2dd8d5e84f709ec487442d81020002082c243020a38a2168c2d103ed03064c380c1124d0fd616883f484fb09f443a44278a6e086a140cff5050217b220dc3b100ea054c2e7841b05f50f8e0478ee4836f02b400dc1b7003504c628a83e280c7018c09844219446267a095c1ab025600a220fc41f086a372219ac63f10de099210fc5212046044204ac0950ce614dc10f42d9866a0b6220dcf95078a139403a4411899a3972206c37d1f6d102e8038ff2880b08cc58a430181f60c021facb9900510fce1b6837316a902ee2b880ba872725341c98960860301d47f88354850f0a1c18043f191c6247c49c81e90a31065e1cc819687d714441ae43e5929a19244af41c387463ce20d8c1b1038505de0bb86c28767098412f83b30511064e75b819287bf15f411640c7818e134a0cace3f059a421a063c0c719fd035e0ca80d687af089468743bf8a1e407a1ddc5b90b162f0a1dccefb089d05fe05a817f01650a26323828887330c2418588a882cb0c240b2427b84f6246204cc099207d0e4e24988b086630db4198438d8c120e4a1a7c459099103d607a9080819b03341a7424d8a6609320e8c1d107190e561fe844c828b117c0a24151836e0542198c3b306610e4e1fd840c865b02441cc42f1865a232213ec12d0529089e275883681f303e426b8e848133068c0d48098831f152413e8227031d0b561238258853b22bc1878958801f003c6f24025804a189214cc0f71f9a0bc41364295832200a2067c2d5019d0936126863e852701047a2811c851b0a4c146829507262fc214ac291051e2fea149c3950532329414e8bee851b0a4c14682951879) (ReplayFast.packedGroup 6 0x21740158815036a02fc492806d028a4234496410b805620541fc9085124903fe0e0885d005620544959085124a03fc4948ef51f5624d470b85671e3224bc23188ab0902052c496826909b218ba07fc85d00562054842892500da0ffc2638463125a09a4319861f01420362078cdfd0575013603b804c805701dc015825111b240cc0788def03ba006a078d03304a224840ea825712660b0c49a8ea5126100ae8198251124200bc455810702360c24015401981e200646b881f681e3006418d81f708523182075c13701d6118422f89b481d7083c44c407d85e23c3c03e89b880c3110403040e59fe20712071c1b51d8d023647e88110806245a041c08d048e020a046c2a3022205b42e582a301ee0b3420b816d032a04aa044c56901e1020e15181cf086e0ba418b80e3076216a412c4073861201a6083804e80bf057c02f8881021a218a02fc1070212252a02ec439087607da02ac2eb056d014e783857d086500162a68f070009013e0098c2d0a02013c7c88013185a013c61980551862014c015838106fa0ddc57e8c2f07ba05a402e83cf098220cc485806b111901760098c2d00aa014c6198c3b18620e8c1c08afd02d20ddc61783dd00562404415806b10fd01560098c2d009e14046f04053802630b402780450056014c1e5906680a7004c6168341006a17140278c33008a30ec0158c310746014c1af837d06ee30bc04483dd1f92020c219810f1215014e0098c2d1f6e013e5c08c3b006a08c45f8403580aa004e61d803515fa004c02c8f53181208ac7c98b80802700d457e8fbb17fe004c617850b00a6013c5f8805d0cee183418f844918663ddc618805f006a0d5c57e405f986e170461a8419187608940468c0880bb00dc02f8c3a802700d457e802b0025013e01a8afd008f0d7c1a9403580ba011c5f88c3b009e041401a405f9cd630ca027c04717e22ffc2d5804f0402306a027cbff009e011c5f88c3b1c8a2e0402f83c2808f30ec034804701fd01a603980690001011e0238073186e074c034802b04b209141218247062e171417581d3065606ac2db889702e60dc2023c07300d230ec2b48c3300020894604804717fe0eec5c085b3011e00a4129842680e7074c0348c3b18660dbc039856901ca080c2e28c1b01fe011e7a98243002a044c02340e582c63b042dd81d30b6a0a32039cc3b02c630cc1b7802d1cd619dc039822518123b0434086170c9a00ac12c8e0704762ffc027859703de0b7c2dd8c1a80e7074c034802b1876171412c824301fd018621f81f680bb0dbc61940518a0214441bb8528805730ec015839d18660ef41da8b811e5630b2015cc3301a6017403b8afd06be03ac5f8802b185a13f45ff810b04ae30ec0398379185e01441aa8061183501ce12881928057042c02e807715fa03ac5f8802b06be034c1be8377186e30bc028813f17fe171428580730c2618341a48f7701c904fe02e80eb02160df45f8807704ae30ec000806180c203fa085cc3b01d62fc41188b8081d7017403b8afd06be034c61d8e6f185a39145c0822b181204145ff804f027e0f0a072c3db093230c202ecc3b00ba03ac0728b8104622fc428481e081d7017412b80d318762bf407585010b76179c60d8bff009e39bc2948bf10b6a14440fb8c2f06d213da075c2570a02179c28082571cde3fcc29485c50a220bb202ecc3b185a13d4075807715fa095c069810b17023ab41158c0900ba2ffc29a804f17e232e409fc2010b56306a085cc3b00ee2bf412b80d31c8a2fc427e8bff0bce13541a580ff844a3022075cc2d06de01dc57e40d78366051c31c863b0c62187c06b813e80bb144c121805d037a0962074c2570066149c04040df80b201dc74e40cb87ae40a2061c0cb07d1030617586c0816f208c03780710fed02b612b885680330f2400c84430856376203dc35900f60d3c2208ddc80f301dc03c40a78742039c0bf4099862e397c010408d9cf215f4843845080bf035461940559cde30b2021c537022100d6722805f045208cc5be4021804203740048251037a095c02185ab00ee183c2dd8035011a031c1b981008087095c1f881bd04a2002402180650042037412b822d01ca040423780710c8208841b282f30a59008623780208087095c0e48119084e0fd2010c2e90b56015412b80211312190406e825105d603044b38927132225140f481230086075408581a501c62faa01ac00904ae00d40ff408d8392086a02ac251037a0ba408c80ff08d204dc0ff40218b56008406e82510132095c2ad80e5014e031c213840b0221010e2d5802101ba0b6c12881bd04ae07a472586630cd208f412d8043045a155c17a83ef08da02b41818344808700240e488748043037412882570042010c07280550c1e0ba47ca8e01018d015612b80b68087095c0048251037a08b401ac1c9029d008612b8021058e09447bd85ed1e9a086472280e88043037412881bd006a003400e8fd101be02346fe8020806b00d40218e45037a094401a804300aa030c12b80e9816e0efa02ac05520bd010e06e8251037a095c074802184ae0394073804319fe16ec718802080870b3c25a4035806a010c128825701d6053e307821a81d7095c23680b788de0082021c1f5008602da01ac1a5034609440de8187029e0994075803502f207d603b8eac82f3002412880e503ba)))) (q (q (ReplayFast.packedGroup 6 0xfec12f862c813700bc0808b6906c601ac487409581f20cba049c14f03e101ee049814480cb16ac09e405f8ad210ba016c257005900d60cd8094803f0d7c05d4015804239b2009c0dd102e2382002c0051109003e05280a9019206f435e8187090e007c159813a800b00148428878800b003c444888100260014248830f016e221c29e80150d5a1a7c191858915d2218a00ac0b7110e003c444853d0c120052009c0b7110e214400788890a7a2204304904910c6162400986ad002b3abc2af84030a8a1fdc128885a8027003c444830b016e221c29e86590d3e410419181d9013612042e18e7b10e5003e02f831720ea218c42881d50026003c01a810b002a00141848b95013e05843fb40359dbe17c200acea51109003e009801510c6017c18b800f06120bfc00288730b963bcc753807b0051003e02f83170026003c00a80a71dbe37bc6fd80350bda003407681f300ca060c4408287088a3632053c86300be0c5c00985b708b6172c11680ed017a0d8202fce6d1109004e33685b70026077400a886310a207540b78f4d10e609c417f8c7f041a216c1288f450206084c0b9401383ba003c00a88631da2076c02f887304e2010417f80cb16d2004c220888080bf19b418b81dd002a218c42881d51da2076c2e4887304e2220c19682ff18fe2da4654820d08d6216c65682511e4602d45e580b2801f0054431805f0cda011418b800f0d0a17c2007c0451cea1a1405381a9035603540c0800e80bf39d400a885110c608b402f8f4d01da0074109831102e5017e73a81d51d52017c085c18902ca0012076cf4d0b8e17b202fc5eb01d90056085886310a2075405b816d02f22e5400a8005013e1fdc0de855b00be01dc72f8234802b05b408581b9002a04b411641798bfe218c18482ff000a21cc0dc8f09002a04b20b6c66d0b6e3fd2085cedf1fe9017e752811b000a0c2402f40b782f2218c42881d5021602dc17f830910e605b400240b7824202dc58a817f8a4e0d4a05bc2570a4e02da085c52704ae0204085817f038222120bfc851111205e44318319061607542d58b1482f32ba4442416d82263d32094c2a90595045e0478ffe81f703ec20282311eb1038e236852f045e3b72068c5e50bf20ca2021c5330085031e20e888b189610f46dc405f80be013a00ac00d002a0abc1f0409980ee397a045c391026d01d672286f480cb001408d805f0069004600885bc805b153c2a680d0804316ac001c02d04a200842be80c907c6000c7e88098805b0d4c1748021019206f412b81a70b7616dc71882eb00ea00b40798478805b008406481bd04ae069c17482eb00ea16dc04c8fb70b76094403283db01a6038c0458117022204040ff80cb018e00b41988b69079a18f2071c25701a617fc2f682f7020207fc06580c7005a038c1988b69025205cc48e8949128e104c49f406580ca145c1f640f78ffe01c441440c387ce030c07b858482d70a3415d835082d3002474b808f02ea05ec0e88027078a09140424163989608bc5f9415b92fe156a0a7c291051e07da0a1c5d10b9a131209fc341070d043e231810e8217208c05b833510a10416459811b009d0376827905081ab09dc085828c81232464246890e810f107c6e384231ba5011e06e8d5e806f0bac6fd4033984600cc60e803716fe0d042068000806f30a409f80331cde3072019cc29076a011c57d836f09ea1a5433b80330aba0cac06a8bef1bfa3914281813d001a2dfc01b822b183e301c0438053085e3084303831504dd011e01983b50aba01dc0238fbb04b22fbc7dc86770c1a1a3c0828b7f0072016c60f809118423ddc1ee8bfd0386090c603409181223e9478141059f7604fa019c03316fe30a47228bef01ab08bc60d40338066301c1158c288067050c0a78afb01aa0dbc1db832b0a06041400081df17fa00cc01b8c1f00a60e6c6108e790d4e056c2ea8fb103ee13e4204414f9f76050e614813f84622fba01bc511039500c6018802d006e2b92092ccfd03fa332a002c8c3027e131c42382571006149c45b806d036a116423188c1024a050c45e85bb067603a4758800482870fe40f2413f91862314450813f211a230209fc847038241d445682e3117e063422e813f1fda22dc0ea80710412194c0a1413f838222fc4239075031a046c401813f00d642140408b0082970484659413f880622dc84288c2827b3eec00040fb95ea2b941178aec81c7116424a8fdb045e0fcc26940bd827e084c00e814501f5028e75288ed027a23ac2a080a31012094c46a80bd05a22134472814f07fe038c311869c827b3a9447680a31012100429d80a1027a186c346908511c21a74472413d81462024200884d01420364036814e814707041ce873d04ae23ac0518ea511da199c304825111aa3c642a28481027a237c1b581530152029407080e702d60acc20d40a3814609440b188d48147125c44f80a304ae23ac29f884d11ce12240a58fed11c223941fe90150d160f1a0b1c25711d6151444f88ed0926095c4758609014623941ca814fa10a23820a3c00100ee09620a2c245042d04fe1238ff8825701dc00041138b6e3e9203dc0f7059901861a7835900f60184633410d9312266c1ff8836821706ac0b940ff86ae131a04ec951129e15044b14087810e0e9404e40bf817e0b6c7368930817f24c407f90850216) (ReplayFast.packedGroup 6 0x25ac48782e11dad009601780390036005405f803d00e22624036801f052e003c20180d90c421ad430d86371192015c6908481004a013c4df402588063aba00ac23b007a0bac190400588b2006c00f88c9007a0bac01c8009001e01bc2aa84030802152c4c48005028201c405f8015137e04544dc8025071e00a477b90790902106420981ed12ed01be00d801f052e1164464803d05d600e40178057001e01bc2d285a312d603ac03880bf063a243a038c01b003e0a5c464803d007200bc02b800f002a26fc08a853d137201c41c685f5135101c605a808b095e2f9a037c009075e14c44df81150a7a0e344dc8ecd13520094037404f8b3217c201ec01f0236006c01788c900e6255201cc01b106d007e00f880f003e003c824881b03aa423c01c883b061614f40a54039903e206c0898f4d15960a04410800505fe097429f8d3a803f006c8248955005e003c487806b03aa00e40898fa51e9a2b2c4bb800505fe14fc00f4039803641244aa800f005e243c0ea806b137e14f41858fa5003f2d740608cb2803700bc007801f009e412400d8959107600e448981d50c4e01ac842898b0412195432886350d5e09a42b089b7021e108201cc403075a262a00dc04f0ace00e4007804f003e10840028401005e06d482480a1210a020401e8af501b2186c31080710526077434f86b504ea2c2458f801b053e049a038c94306162d7201cc04f2092206c007830b0a7a00e4842882480730d7c01c808116b9013e5748071009e421445c404f805e013c1c4806d00e20b141af88af1146020431384c70b762d2a038c00f005e007c0278071071206d408388e5013e14f413a9085128501c6466810712b1013e08d801f009e01c4466830912b101c6027830b0539007e77a80051d4a070483a811b001e04cc29f80b517160e242008bde801f003c465801f12ae026c44a406f817e1564014401f95d226f200ac5990699003e4de856700de003c00f895703aa005412c8839000a02844e084210616410432f86210cb61944002801510722254313806b040a03640f38375019e3aac4de401f803e01be75289bc803f003c00a8839000a02844e08421003e2f0c1828979059239ec0be889500d62bd200fce45002a055c210800f1072007c58f806b1129007e00781d7002a3d14210827704b200140af88390fb61f744de8e6d2116225400f896d00d606ec584810113760ae40cc824316ee2dc459680ef071607ac7a34069860a08347658171046d00564de84c708ce00544de4065803e046a015c0610055016e16d8e6f00023a7c14682bb00263e94080811701f50166186806880af06c423b404782fe0002002c99b208a001401f804700ae082c0864057920600fc4be804706a601c412b8251004226741fb899b132e032481e83e300e9011e481803f12fa01c4023882d004201dc5a54047920600fc4be807101a602040238b7504662d5a023c03f01a60204481897d00e22bbc5ab8b75045208bc59c84a7163500fe842899a807b0ce401cc03900e201bc3fd4039901e01b4429403781fe06841bf803700ee00fc33a80390c1e389401e4039807e00dc33a807700721394834803d85520e5a01cc03f010600e401b86750a4a148474c8baa80730e0c032403780ee01ec01c807900ae00dc1ab805b0b6e40fc3028905008e06fa01bc03900f2015c03b8081007a037c01b835700b640fc1a68605037e37346e78d8500b2176c4844037807a00e403b80371d3a156c00f8dba807b00f41758435007b1b0401c835700b600fc03b8e8d129a3a6c1dc85a7133500e601e80390ab5020e03b807b92fe0dec0944047808e01e401c803d17b6332c0fe8cfd0462088c7a98d2480b333f40fe80651995011e02c8fbb024900b601682b08037028c471400f80f6215c48880a511e6048c04188eb05be245c0078813036a011c453801b0942241c057908511fd029648b8047211e229a041cae9122d01ee48d807b114e011c48b407b9d4a245a023c00f1026070404190751dea23ac4838911061201ec02340839222246c187800f10261244023d08511fe215c08484610105003e48b80a51236003c453830f015a39b4079804f0212244200dcf19122d003e0078e6d122d003e03b80f3014a246c0048251008e23740db801b0192199c1f1800f07a623da052c917206623ac0568ea5114e026e1848104805b09b401683b0812b14dc141408f86263e9c0ff40258b9a1744262842c803b2bdc2228b20801b003400e811f012a023c01288b0812b39d40714093803a00340de807705f90246049821081170344125408785ba3ad2041c09f00da035a03dc48100f6020c08985f08107078c048407f837205541d3801f030901ee1ce807b0162228c249891280f701ec247890f00f612242479059121901ee0f188a480a3133c1374041a11e020c14c401f8b6e05ec0209049054a03842dd8f23023a114c7228175057e3cec7b5808b14ea060400f844702f6010482482a501c23c8c08e84531c8a05d415f8a7500120604028905d027214041e582f9018601ec04a809b014a021a00fc01f00fe25541428261076604dc1138605039a0e12043c0870751022e2dd80410116412407a408b814e05ec02090491e760abc12b817502b239142dd8a750012149c09c8169003e022c0ff40a7a0923cec2938570814b)) (q (ReplayFast.packedGroup 5 0x7fc021808e803705cc0c5801981b60012007c2eb05d216ec0018011001a002401085ab001e05cc0c5831701b600142d4802c801f003400885ab00420d4c17585bb0006004c0078015818e225c117801d0035003e01082eb002616ac1a98005020203ec12980431f29001e021821c80073c9c008800305d6412400681fb000e03a41298086800f004400182eb0632067c6af8ae9001a001c2ad822d0a66185429c8366800f004400182eb1abe2ba42ad822d000e00dc0ad82cb00020de40294007845a0bac6af8011056a003400483d5086239e4123826b05de1314040826e80070ab400785bb098e0ba4001800d062e01942ad85bb00ca001c1a9801301f5000e0018d5e801f003c15680410235003e13c84ef0006098400682890b760a141b684c7082216cc004831700ca0a6c003835300620ccc33c8643001e09642d481ad043208b2007c2531e3e023443e80fb045a0f6c2ac82d900d60464203826f0b9603dc29e830b1dc5001e29385210a4a09640078007070a00dc0bb83d8800f149c12c85250a422ea472b808500c6001c1168247012a09ba007d047045a0b2c123809707a9000e2dd800d001201dc00181bd007614841c2806505fa0d747918452801b003c00682eb1cde0c5c0328049045a008c152400d801a3edc012400d8052003c1a085b305d216ec2db8e6f0a4e0ddc017800d04a2380400a8bcb00ce054200ac02f001a06f40708251008a13042f882eb05d2002473f80c5060205cc00a84571ea2255400c80e508e900561c983e5013a3742006c4c10be20bac00a8fff016a3ed40064015837200ca006c015054e0032019c07f073e2f2c325800504c60062006c00d1ffd00be26085f105d60ba40c4802f04b23c1c00a855a805f0024128802e8053003c1a085b305d239bc2808009005209441a1802f81263ab413e822c805314041a1800f0b6e00a41bb85270b76131c2d982eb05d239bc12c8f07005e05cc1168247052900be316855a805314043548025801e00841a082eb0b6e39bc2808317066e03ec009822d01aa008e0218ea0801f39bc2808d5f00220d0409f80011d3e016c14682bb0066004c01186a9001d008e0088b5316863e945a785dd02ce17c445a401f86a218b41bc8f06802316dc2da8047002216dc2da81468023009429084ff003e2ea478380110b6a16dc09580231f4a113411640118b5a16dc2da805f002100962db85b506a60002011c5b50579007e2db85b50001006e58b822f16cd005631682e7058201641ad400f95d62d440258022800b003c017801b003e00e401e8005002a02fc14b8071131201b420180d90c3a18c4012897704ce) (q (ReplayFast.packedGroup 4 0x154c1f5828b08ca050c20a400f800e0044293834d0a4a148418c819b1f4a357c7368003001a002400c835706f23c1c002870504aa1214255814304fe0a2c00783cd0492053424f818e8037001c2938320802b001c00885270a4a148418c819b1abe000c0068009099e0bec00782151fc5003e293801905aa0a2a003c011001216ec17482eb001e149c1a6800700ee06f47f685ab04a2005400d84e3099e014400e8301043e11ca00ec1bd013203242a88f9508360eac03e8b6880370c9c06483b0802b001c0de8251001a003c2dd81930b5601dc008834d05d60ba40018173002a006c26580db11ca25041398959060a0f0200dc5bb00ee0e1429385b30012006c21281310af5006e2d581730b7601dc1c28fed069a148429385b30012006c07284c50086007402681b708ae0f4418380270172038407e401d82e602741f2846c8037081c04c80c9019a03f42f0806301ce071c0ae802708e202ac030802b013a00fc4a088af00d22562003c00f0a4e001c0024015801e16cc004845505f2133c0d18035048e0442003c00d0022000c2dd82e905d6003c29385ab00360d3406d80610316131c003908705f2054c1d540078b76149c12c85ab069a007400a906905b2001c31680e2803b16ec44b80c70b56052400e805d026a058a00ec5ab0b76) (ReplayFast.packedGroup 3 0x22000c0038319033a067c000800504a6002409083f1206e40e402a82d7049e06440d74009800e00140008d5f04a60d4c18c819d1cda000c00882bb051a05ac009810104860b5c63b812f169500160038319033a000c008800505ae27a42d2851303f2002c00b800901e20222004c00706410016003800106a6357c0068e01089500060038d5f0a4e096400784ef0a4a149c0038319033e3e946af8011001a0024002800105a6113401b8615064900160088003001e015400381210122149c1a68fa51abe39b40068357003e00142a4819701c6090c63b400f8a4a14840088009002a006c0078fe3067e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19935 : (runProg 6 (evenMask 217) (s19935,get4 s19935 0) p19935).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h48 h76 h84 h86 h88 h94 h96 h104 h106 h116 h118 h124
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u124 (R u96 Z3297 96) 124) 127)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s19935 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4754,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z978,(R Z6076 u104 104),Z978,Z978⟩,⟨Z2046,Z7058,Z2046,Z2046⟩,(R u127 Z3255 127)⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5022 u76 76) u106 106),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1293,Z6472,Z1293,Z1293⟩,⟨Z2348,Z7192,Z2348,Z2348⟩,Z3641⟩,⟨⟨(R u65 Z450 65),(R Z5277 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1506,(R Z6741 u104 104),Z1506,Z1506⟩,⟨(R u116 (R u113 Z2570 113) 116),Z7387,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,(R Z4084 u76 76)⟩,⟨⟨Z715,Z5758,Z715,Z715⟩,⟨(R u116 Z1860 116),(R Z6890 u94 94),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2956 113),(R Z7696 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4422⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4842 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1081 22),Z6148,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2138,Z7110,Z2138,Z2138⟩,Z3397⟩,⟨⟨(R u22 Z263 22),(R Z5064 u84 84),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1316,(R Z6544 u104 104),Z1316,Z1316⟩,⟨Z2389,Z7233,Z2389,Z2389⟩,Z3756⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5424 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6763,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 (R u116 Z2681 116) 124),(R Z7468 u104 104),(R u124 (R u116 Z2681 116) 124),(R u124 (R u116 Z2681 116) 124)⟩,Z4142⟩,⟨⟨(R u79 Z746 79),(R Z5803 u48 48),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1926,Z6917,Z1926,Z1926⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7749 u104 104),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,Z4512⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4898 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1154 u24 24),(R Z6228 u118 118),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2154,Z7129,Z2154,Z2154⟩,Z3460⟩,⟨⟨(R u15 Z320 15),Z5159,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1355,Z6616,Z1355,Z1355⟩,⟨(R (R Z2501 u104 104) u128 128),Z7256,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3854⟩,⟨⟨Z588,(R Z5525 u106 106),Z588,Z588⟩,⟨(R Z1762 u106 106),Z6817,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u22 Z2773 22),(R (R Z7616 u104 104) u118 118),(R u22 Z2773 22),(R u22 Z2773 22)⟩,(R Z4204 u84 84)⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z5851 u106 106),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1942,(R Z6987 u94 94),Z1942,Z1942⟩,⟨(R u63 Z3127 63),(R Z7813 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4608 u48 48)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4969 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1248,Z6332,Z1248,Z1248⟩,⟨Z2257,Z7158,Z2257,Z2257⟩,Z3536⟩,⟨⟨(R u88 Z382 88),(R Z5225 u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1402,(R Z6712 u118 118),Z1402,Z1402⟩,⟨(R u113 Z2532 113),Z7302,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z4012⟩,⟨⟨Z676,(R Z5583 u48 48),Z676,Z676⟩,⟨Z1819,(R Z6841 u104 104),Z1819,Z1819⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z7653 u104 104),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩,Z4318⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z6000,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2002,(R Z7021 u104 104),Z2002,Z2002⟩,Z3198,(R Z4680 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4770 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z996 u24 24) u52 52),(R Z6096 u118 118),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨(R Z2056 u48 48),(R Z7071 u94 94),(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u1 Z213 1),(R Z5028 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1297,(R Z6496 u94 94),Z1297,Z1297⟩,⟨Z2357,(R Z7200 u118 118),Z2357,Z2357⟩,Z3661⟩,⟨⟨Z472,(R Z5284 u84 84),Z472,Z472⟩,⟨(R u22 Z1517 22),(R Z6746 u118 118),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2577 113),(R Z7423 u94 94),(R u113 Z2577 113),(R u113 Z2577 113)⟩,(R (R Z4096 u76 76) u106 106)⟩,⟨⟨(R Z722 u94 94),(R (R Z5770 u48 48) u106 106),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1873,Z6896,Z1873,Z1873⟩,⟨Z2984,(R (R (R Z7716 u94 94) u104 104) u118 118),Z2984,Z2984⟩,Z4450⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4867,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1085 22),Z6172,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2142,(R Z7116 u118 118),Z2142,Z2142⟩,Z3417⟩,⟨⟨Z284,(R Z5072 u84 84),Z284,Z284⟩,⟨Z1324,(R Z6564 u118 118),Z1324,Z1324⟩,⟨(R Z2396 u106 106),(R Z7240 u94 94),(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3823⟩,⟨⟨(R u79 Z551 79),(R Z5474 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6772 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R Z2696 u84 84) 116),(R Z7481 u118 118),(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩,Z4160⟩,⟨⟨(R u79 Z751 79),(R (R Z5819 u48 48) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1930,(R Z6935 u94 94),Z1930,Z1930⟩,⟨(R u127 Z3061 127),Z7754,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4564 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4914 u76 76) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1162 88),Z6256,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2189,Z7133,Z2189,Z2189⟩,Z3495⟩,⟨⟨(R u79 Z335 79),(R (R Z5174 u48 48) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1369,(R Z6636 u104 104),Z1369,Z1369⟩,⟨(R u49 Z2509 49),(R Z7270 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3873⟩,⟨⟨(R u15 Z621 15),Z5550,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1788,Z6821,Z1788,Z1788⟩,⟨(R u127 Z2834 127),Z7629,(R u127 Z2834 127),(R u127 Z2834 127)⟩,(R Z4218 u84 84)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5863 u48 48),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1955,Z6995,Z1955,Z1955⟩,⟨(R u127 Z3153 127),(R Z7822 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4620⟩⟩,⟨⟨⟨Z141,(R Z4976 u76 76),Z141,Z141⟩,⟨Z1264,(R Z6408 u94 94),Z1264,Z1264⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z7165 u118 118),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3575⟩,⟨⟨(R u88 Z396 88),(R (R Z5231 u48 48) u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u124 (R u96 Z1427 96) 124),Z6716,(R u124 (R u96 Z1427 96) 124),(R u124 (R u96 Z1427 96) 124)⟩,⟨(R u113 Z2536 113),Z7338,(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R Z4024 u106 106)⟩,⟨⟨Z691,(R Z5618 u106 106),Z691,Z691⟩,⟨Z1825,Z6847,Z1825,Z1825⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z7665 u118 118),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,Z4370⟩,⟨⟨Z922,Z6016,Z922,Z922⟩,⟨(R Z2025 u104 104),(R Z7036 u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3203,(R Z4712 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4780 u48 48) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1032 22),Z6112,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2122,(R Z7096 u94 94),Z2122,Z2122⟩,Z3325⟩,⟨⟨(R u65 Z227 65),(R (R Z5037 u76 76) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1301,(R Z6512 u94 94),Z1301,Z1301⟩,⟨Z2367,(R Z7220 u104 104),Z2367,Z2367⟩,Z3679⟩,⟨⟨Z481,(R (R Z5295 u84 84) u106 106),Z481,Z481⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6751,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R (R Z7437 u94 94) u104 104),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,(R (R Z4108 u48 48) u76 76)⟩,⟨⟨(R u15 Z728 15),(R Z5783 u48 48),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1901,Z6902,Z1901,Z1901⟩,⟨(R Z2991 u60 60),(R Z7726 u94 94),(R Z2991 u60 60),(R Z2991 u60 60)⟩,Z4466⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4876 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1095 22),(R Z6192 u94 94),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2146,(R Z7120 u94 94),Z2146,Z2146⟩,Z3434⟩,⟨⟨Z295,(R Z5111 u48 48),Z295,Z295⟩,⟨Z1334,Z6580,Z1334,Z1334⟩,⟨Z2401,(R Z7244 u94 94),Z2401,Z2401⟩,Z3829⟩,⟨⟨(R Z562 u76 76),(R (R Z5490 u48 48) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1734,Z6781,Z1734,Z1734⟩,⟨(R u113 Z2738 113),Z7577,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z4178⟩,⟨⟨(R u15 Z759 15),(R Z5832 u48 48),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1934,(R Z6944 u118 118),Z1934,Z1934⟩,⟨(R u124 (R u116 Z3105 116) 124),(R Z7761 u118 118),(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩,Z4586⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4928 u76 76) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z6276,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2237,Z7144,Z2237,Z2237⟩,Z3510⟩,⟨⟨Z349,(R Z5187 u48 48),Z349,Z349⟩,⟨Z1376,Z6656,Z1376,Z1376⟩,⟨(R u49 Z2524 49),Z7282,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3877⟩,⟨⟨(R u79 Z646 79),Z5558,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1800,(R Z6827 u118 118),Z1800,Z1800⟩,⟨(R u127 Z2846 127),(R (R Z7641 u94 94) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z4234 u84 84)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5960,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1971 u104 104) u118 118),Z7000,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z3164 127),(R (R Z7828 u104 104) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4640⟩⟩,⟨⟨⟨Z161,(R (R Z4987 u48 48) u76 76),Z161,Z161⟩,⟨Z1285,(R Z6424 u104 104),Z1285,Z1285⟩,⟨Z2328,Z7173,Z2328,Z2328⟩,Z3595⟩,⟨⟨(R u1 Z426 1),(R (R Z5243 u48 48) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1492,Z6726,Z1492,Z1492⟩,⟨(R u113 Z2540 113),(R Z7348 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z4040⟩,⟨⟨Z696,(R Z5647 u48 48),Z696,Z696⟩,⟨Z1833,(R Z6861 u118 118),Z1833,Z1833⟩,⟨(R u49 Z2932 49),Z7677,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4388⟩,⟨⟨Z940,Z6036,Z940,Z940⟩,⟨Z2031,(R Z7042 u94 94),Z2031,Z2031⟩,(R (R (R Z3229 u94 94) u118 118) u128 128),(R Z4733 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4818,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1071 u86 86),Z6132,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2133 u106 106),Z7106,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3392⟩,⟨⟨Z244,(R (R Z5043 u48 48) u76 76),Z244,Z244⟩,⟨Z1305,(R (R Z6528 u94 94) u118 118),Z1305,Z1305⟩,⟨Z2378,(R Z7227 u94 94),Z2378,Z2378⟩,Z3691⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5309 u48 48) u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),Z6755,(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128)⟩,⟨(R u113 Z2634 113),(R Z7446 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z4134⟩,⟨⟨(R u15 Z741 15),(R Z5792 u48 48),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1922,Z6909,Z1922,Z1922⟩,⟨(R u124 Z3004 124),Z7736,(R u124 Z3004 124),(R u124 Z3004 124)⟩,(R Z4498 u48 48)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4886 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u22 Z1102 22) u24 24),(R Z6208 u104 104),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨Z2150,(R Z7124 u94 94),Z2150,Z2150⟩,Z3454⟩,⟨⟨(R Z299 u86 86),(R Z5150 u106 106),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R Z1339 u94 94),Z6600,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7249,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3842⟩,⟨⟨Z584,Z5512,Z584,Z584⟩,⟨Z1751,(R Z6786 u104 104),Z1751,Z1751⟩,⟨(R u113 Z2745 113),(R Z7584 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,(R Z4194 u84 84)⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R (R Z5843 u48 48) u106 106),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1938,Z6977,Z1938,Z1938⟩,⟨(R u124 Z3113 124),(R Z7768 u118 118),(R u124 Z3113 124),(R u124 Z3113 124)⟩,(R Z4594 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4936 u76 76) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z6300,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2242,(R Z7152 u104 104),Z2242,Z2242⟩,Z3528⟩,⟨⟨(R Z376 u24 24),(R (R Z5215 u84 84) u106 106),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R Z1393 u95 95),(R Z6684 u118 118),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2528 113),Z7289,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3915⟩,⟨⟨(R u79 Z657 79),(R Z5571 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1814,(R Z6834 u94 94),Z1814,Z1814⟩,⟨(R u127 Z2852 127),Z7646,(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R Z4244 u84 84)⟩,⟨⟨(R u22 Z877 22),Z5984,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z7014 u118 118),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z3177,Z7836,Z3177,Z3177⟩,(R (R Z4660 u48 48) u106 106)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5012 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1289,Z6448,Z1289,Z1289⟩,⟨Z2342,Z7183,Z2342,Z2342⟩,Z3633⟩,⟨⟨(R u65 Z441 65),(R Z5268 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1496 u94 94) u95 95),Z6735,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u49 Z2549 49),Z7357,(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R (R Z4056 u76 76) u84 84)⟩,⟨⟨Z706,(R Z5690 u106 106),Z706,Z706⟩,⟨(R u116 Z1852 116),Z6873,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2947 113),(R Z7687 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4408 u48 48)⟩,⟨⟨(R Z966 u84 84),Z6056,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2037,(R Z7051 u118 118),Z2037,Z2037⟩,(R u63 Z3241 63),(R Z4743 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4759,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z984,Z6080,Z984,Z984⟩,⟨Z2049,Z7062,Z2049,Z2049⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z5024 u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1294,Z6476,Z1294,Z1294⟩,⟨Z2354,(R Z7195 u104 104),Z2354,Z2354⟩,Z3642⟩,⟨⟨(R u65 Z452 65),(R (R Z5278 u84 84) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u22 Z1508 22),Z6742,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u116 (R u113 Z2571 113) 116),(R Z7390 u118 118),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,(R Z4086 u76 76)⟩,⟨⟨(R Z718 u94 94),Z5760,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u116 Z1864 116),Z6891,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u113 Z2958 113),(R (R Z7698 u94 94) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4432⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4859,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1082 22),Z6156,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2139,(R Z7111 u104 104),Z2139,Z2139⟩,Z3399⟩,⟨⟨(R u22 Z267 22),(R (R Z5066 u84 84) u106 106),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1317,Z6548,Z1317,Z1317⟩,⟨Z2390,(R Z7236 u118 118),Z2390,Z2390⟩,Z3763⟩,⟨⟨(R u15 Z518 15),Z5464,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6766,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 (R u116 Z2684 116) 124),(R Z7469 u104 104),(R u124 (R u116 Z2684 116) 124),(R u124 (R u116 Z2684 116) 124)⟩,Z4152⟩,⟨⟨(R u79 Z747 79),(R Z5807 u48 48),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1927,(R Z6921 u94 94),Z1927,Z1927⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7750 u104 104),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,Z4554⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4900 u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1156 88),Z6232,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2155,(R Z7130 u104 104),Z2155,Z2155⟩,Z3465⟩,⟨⟨(R u79 Z328 79),(R Z5161 u48 48),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1356,(R Z6624 u118 118),Z1356,Z1356⟩,⟨(R Z2502 u104 104),(R Z7258 u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3861⟩,⟨⟨Z589,(R Z5544 u106 106),Z589,Z589⟩,⟨(R Z1763 u106 106),(R Z6818 u94 94),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u63 Z2814 63),(R Z7617 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z4206 u84 84)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5853 u48 48),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1943,(R (R Z6990 u94 94) u118 118),Z1943,Z1943⟩,⟨(R u63 Z3128 63),(R Z7817 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4610⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4970 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1259,(R Z6344 u118 118),Z1259,Z1259⟩,⟨(R u124 Z2274 124),Z7159,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3539⟩,⟨⟨(R u88 Z385 88),(R Z5226 u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1408,Z6713,Z1408,Z1408⟩,⟨(R u113 Z2533 113),(R Z7305 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z4014⟩,⟨⟨Z688,Z5585,Z688,Z688⟩,⟨Z1820,Z6842,Z1820,Z1820⟩,⟨(R Z2883 u24 24),Z7655,(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z4322⟩,⟨⟨(R Z914 u84 84),(R Z6004 u104 104),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2015,Z7026,Z2015,Z2015⟩,Z3199,(R Z4696 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4771 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,Z6100,Z1023,Z1023⟩,⟨Z2083,(R Z7075 u104 104),Z2083,Z2083⟩,Z3317⟩,⟨⟨(R u65 Z221 65),(R (R Z5029 u76 76) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1298,(R Z6500 u94 94),Z1298,Z1298⟩,⟨Z2358,Z7215,Z2358,Z2358⟩,Z3663⟩,⟨⟨Z475,(R (R Z5288 u48 48) u84 84),Z475,Z475⟩,⟨(R u22 Z1518 22),Z6747,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2610 49),Z7429,(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R Z4098 u76 76)⟩,⟨⟨(R Z723 u94 94),(R Z5773 u106 106),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1880,(R Z6899 u118 118),Z1880,Z1880⟩,⟨(R Z2987 u60 60),(R (R Z7717 u94 94) u104 104),(R Z2987 u60 60),(R Z2987 u60 60)⟩,(R Z4454 u48 48)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1086 22),Z6176,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2143,Z7117,Z2143,Z2143⟩,Z3420⟩,⟨⟨Z286,(R Z5095 u106 106),Z286,Z286⟩,⟨Z1328,Z6568,Z1328,Z1328⟩,⟨(R Z2397 u106 106),(R (R Z7241 u94 94) u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3826⟩,⟨⟨(R u79 Z555 79),(R Z5481 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1712,Z6774,Z1712,Z1712⟩,⟨(R u49 Z2706 49),(R Z7484 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,(R Z4164 u106 106)⟩,⟨⟨(R u79 Z753 79),(R Z5820 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1931,Z6936,Z1931,Z1931⟩,⟨(R u127 Z3063 127),Z7755,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4568⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4917 u48 48) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1168,Z6264,Z1168,Z1168⟩,⟨Z2191,(R Z7135 u118 118),Z2191,Z2191⟩,Z3496⟩,⟨⟨(R u79 Z341 79),(R Z5175 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1370,(R Z6640 u104 104),Z1370,Z1370⟩,⟨(R u49 Z2514 49),(R Z7273 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3874⟩,⟨⟨(R u15 Z622 15),(R Z5552 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1789,(R Z6822 u104 104),Z1789,Z1789⟩,⟨(R u127 Z2837 127),(R Z7633 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,(R Z4220 u84 84)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5865 u48 48),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1957,Z6996,Z1957,Z1957⟩,⟨(R u127 Z3154 127),(R Z7823 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4624 u106 106)⟩⟩,⟨⟨⟨Z158,(R Z4978 u76 76),Z158,Z158⟩,⟨Z1268,Z6412,Z1268,Z1268⟩,⟨Z2300,Z7166,Z2300,Z2300⟩,Z3577⟩,⟨⟨(R Z401 u104 104),(R Z5232 u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u124 (R u96 Z1433 96) 124),Z6719,(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨(R u113 Z2537 113),(R Z7341 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z4032⟩,⟨⟨Z693,(R (R Z5634 u48 48) u106 106),Z693,Z693⟩,⟨Z1827,(R Z6849 u104 104),Z1827,Z1827⟩,⟨Z2912,(R Z7668 u104 104),Z2912,Z2912⟩,Z4372⟩,⟨⟨Z925,(R Z6024 u118 118),Z925,Z925⟩,⟨(R Z2027 u104 104),Z7037,(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3209,(R Z4718 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4781 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1063,Z6120,Z1063,Z1063⟩,⟨Z2128,Z7097,Z2128,Z2128⟩,Z3351⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5038 u48 48) u76 76) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1302,(R Z6516 u94 94),Z1302,Z1302⟩,⟨Z2368,Z7222,Z2368,Z2368⟩,Z3680⟩,⟨⟨Z483,(R (R Z5297 u84 84) u106 106),Z483,Z483⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6752,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z7439 u94 94),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,(R Z4122 u84 84)⟩,⟨⟨(R u15 Z732 15),(R Z5785 u48 48),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1918,Z6905,Z1918,Z1918⟩,⟨(R u124 Z2992 124),(R (R Z7728 u94 94) u118 118),(R u124 Z2992 124),(R u124 Z2992 124)⟩,Z4468⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4879 u48 48),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1096 22),Z6196,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2147,(R (R Z7121 u94 94) u104 104),Z2147,Z2147⟩,Z3436⟩,⟨⟨(R Z296 u86 86),Z5112,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z1335 u94 94),Z6584,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7246 u94 94) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3830⟩,⟨⟨Z579,(R Z5491 u106 106),Z579,Z579⟩,⟨Z1735,(R Z6782 u94 94),Z1735,Z1735⟩,⟨(R u113 Z2739 113),(R Z7578 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z4180⟩,⟨⟨(R u15 Z760 15),(R Z5834 u48 48),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1935,(R Z6971 u94 94),Z1935,Z1935⟩,⟨(R u124 (R u116 Z3106 116) 124),Z7762,(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩,Z4588⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4930 u76 76) u84 84) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z6280,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2238,Z7146,Z2238,Z2238⟩,Z3512⟩,⟨⟨Z353,(R Z5189 u48 48),Z353,Z353⟩,⟨(R Z1389 u95 95),Z6660,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2525 113),(R Z7285 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3879⟩,⟨⟨(R u79 Z647 79),(R Z5562 u48 48),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1809,Z6828,Z1809,Z1809⟩,⟨(R u127 Z2847 127),(R Z7642 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R (R Z4238 u48 48) u84 84)⟩,⟨⟨Z864,Z5964,Z864,Z864⟩,⟨(R Z1972 u104 104),(R Z7009 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z3165 127),(R Z7829 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4648⟩⟩,⟨⟨⟨Z164,(R Z4993 u76 76),Z164,Z164⟩,⟨Z1286,Z6428,Z1286,Z1286⟩,⟨Z2329,Z7176,Z2329,Z2329⟩,Z3613⟩,⟨⟨(R u65 Z434 65),(R Z5244 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1493,Z6727,Z1493,Z1493⟩,⟨(R u49 Z2546 49),(R (R Z7351 u94 94) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z4046⟩,⟨⟨Z697,(R Z5649 u48 48),Z697,Z697⟩,⟨Z1836,(R Z6864 u104 104),Z1836,Z1836⟩,⟨(R u113 Z2940 113),(R Z7680 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4392⟩,⟨⟨Z961,Z6040,Z961,Z961⟩,⟨Z2033,Z7043,Z2033,Z2033⟩,(R u63 Z3232 63),(R (R Z4734 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4819 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1072 u86 86),Z6136,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2134 u106 106),(R Z7107 u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3393⟩,⟨⟨Z247,(R (R Z5051 u48 48) u76 76),Z247,Z247⟩,⟨Z1306,(R Z6532 u94 94),Z1306,Z1306⟩,⟨Z2383,Z7229,Z2383,Z2383⟩,Z3697⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z5311 u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6757 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),Z7448,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z4136⟩,⟨⟨(R u79 Z742 79),(R (R Z5798 u48 48) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1923,(R Z6910 u104 104),Z1923,Z1923⟩,⟨(R u124 Z3006 124),(R Z7741 u104 104),(R u124 Z3006 124),(R u124 Z3006 124)⟩,Z4502⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4888 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1129,Z6212,Z1129,Z1129⟩,⟨Z2151,(R (R Z7126 u94 94) u118 118),Z2151,Z2151⟩,Z3455⟩,⟨⟨Z300,(R Z5153 u48 48),Z300,Z300⟩,⟨(R Z1340 u94 94),(R Z6604 u104 104),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7250 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3847⟩,⟨⟨Z585,(R Z5514 u106 106),Z585,Z585⟩,⟨(R Z1759 u106 106),Z6788,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2767,(R (R Z7586 u94 94) u118 118),Z2767,Z2767⟩,(R Z4196 u84 84)⟩,⟨⟨(R u79 Z788 79),(R Z5844 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1939,(R Z6980 u118 118),Z1939,Z1939⟩,⟨(R u124 (R u116 Z3117 116) 124),(R Z7777 u104 104),(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩,(R Z4596 u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4957 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1235,Z6312,Z1235,Z1235⟩,⟨Z2244,(R Z7154 u104 104),Z2244,Z2244⟩,Z3530⟩,⟨⟨(R Z377 u24 24),(R (R Z5218 u48 48) u84 84),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1394,Z6688,Z1394,Z1394⟩,⟨(R u113 Z2529 113),(R Z7292 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u79 Z660 79),(R Z5573 u48 48),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1815,(R Z6835 u94 94),Z1815,Z1815⟩,⟨Z2855,Z7647,Z2855,Z2855⟩,(R Z4250 u84 84)⟩,⟨⟨Z888,(R Z5988 u94 94),Z888,Z888⟩,⟨Z1977,(R Z7017 u104 104),Z1977,Z1977⟩,⟨Z3195,Z7839,Z3195,Z3195⟩,(R Z4661 u106 106)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5014 u76 76) u106 106),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1290,(R Z6452 u94 94),Z1290,Z1290⟩,⟨Z2343,(R Z7186 u118 118),Z2343,Z2343⟩,Z3635⟩,⟨⟨(R u65 Z446 65),(R (R Z5270 u84 84) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1497 u94 94) u95 95),Z6736,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u49 Z2550 49),Z7361,(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R Z4062 u76 76)⟩,⟨⟨Z708,(R Z5698 u48 48),Z708,Z708⟩,⟨(R u116 Z1854 116),(R Z6876 u118 118),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2952 113),(R (R Z7690 u94 94) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4412⟩,⟨⟨(R Z967 u84 84),(R Z6060 u94 94),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2040,Z7052,Z2040,Z2040⟩,(R u63 Z3247 63),(R (R Z4744 u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4761 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z991 u24 24),Z6084,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R Z2052 u48 48),Z7067,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u1 Z195 1),(R (R Z5025 u48 48) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1295,(R Z6488 u118 118),Z1295,Z1295⟩,⟨Z2355,Z7197,Z2355,Z2355⟩,Z3644⟩,⟨⟨Z459,(R (R Z5281 u48 48) u84 84),Z459,Z459⟩,⟨(R u22 Z1509 22),Z6743,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2575 113),(R Z7412 u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R Z4088 u76 76)⟩,⟨⟨(R Z720 u94 94),(R Z5761 u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1866 u104 104),(R Z6894 u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2961,(R (R Z7713 u94 94) u104 104),Z2961,Z2961⟩,Z4436⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4861 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1083 22),(R Z6164 u118 118),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2140,Z7112,Z2140,Z2140⟩,Z3412⟩,⟨⟨Z275,(R (R Z5069 u48 48) u84 84),Z275,Z275⟩,⟨Z1322,Z6552,Z1322,Z1322⟩,⟨Z2394,Z7237,Z2394,Z2394⟩,Z3765⟩,⟨⟨(R u15 Z519 15),(R Z5466 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6767,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u124 (R u116 Z2687 116) 124),(R (R Z7472 u104 104) u118 118),(R u124 (R u116 Z2687 116) 124),(R u124 (R u116 Z2687 116) 124)⟩,Z4154⟩,⟨⟨(R u79 Z748 79),(R Z5811 u48 48),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1928,Z6927,Z1928,Z1928⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z7752 u104 104) u118 118),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,Z4556⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4904 u76 76) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1158 88),Z6236,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2156,Z7131,Z2156,Z2156⟩,Z3489⟩,⟨⟨(R u79 Z331 79),Z5162,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1362,Z6628,Z1362,Z1362⟩,⟨(R (R Z2504 u104 104) u128 128),Z7260,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3866⟩,⟨⟨Z590,(R Z5547 u48 48),Z590,Z590⟩,⟨Z1765,Z6819,Z1765,Z1765⟩,⟨(R u63 Z2815 63),(R Z7625 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z4208 u84 84)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5857 u48 48),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1944,Z6993,Z1944,Z1944⟩,⟨(R u127 Z3151 127),(R Z7818 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4612⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4972 u76 76) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1260,Z6348,Z1260,Z1260⟩,⟨(R u124 Z2276 124),Z7162,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3540⟩,⟨⟨(R u88 Z391 88),(R (R Z5228 u84 84) u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u96 Z1421 96),Z6714,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u113 Z2534 113),(R Z7332 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z4016⟩,⟨⟨Z689,Z5608,Z689,Z689⟩,⟨Z1822,Z6843,Z1822,Z1822⟩,⟨(R (R Z2884 u24 24) u52 52),(R Z7658 u118 118),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,Z4332⟩,⟨⟨(R Z915 u86 86),Z6008,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2016,(R Z7029 u118 118),Z2016,Z2016⟩,Z3201,Z4700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4775 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1025 22),Z6104,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2084,Z7077,Z2084,Z2084⟩,Z3318⟩,⟨⟨(R u65 Z225 65),(R (R Z5032 u48 48) u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1299,(R Z6504 u94 94),Z1299,Z1299⟩,⟨Z2365,(R Z7216 u94 94),Z2365,Z2365⟩,Z3672⟩,⟨⟨Z478,(R (R Z5293 u84 84) u106 106),Z478,Z478⟩,⟨Z1519,Z6748,Z1519,Z1519⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z7432 u118 118),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,(R Z4100 u76 76)⟩,⟨⟨(R u15 Z726 15),(R Z5775 u48 48),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1894,Z6900,Z1894,Z1894⟩,⟨(R Z2989 u60 60),(R Z7722 u94 94),(R Z2989 u60 60),(R Z2989 u60 60)⟩,(R Z4456 u48 48)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4869 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1093 22),Z6184,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2144,(R Z7118 u94 94),Z2144,Z2144⟩,Z3432⟩,⟨⟨Z288,Z5106,Z288,Z288⟩,⟨Z1329,Z6572,Z1329,Z1329⟩,⟨Z2398,(R Z7242 u94 94),Z2398,Z2398⟩,Z3827⟩,⟨⟨(R u79 Z556 79),(R Z5488 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1723,(R Z6777 u118 118),Z1723,Z1723⟩,⟨(R u49 Z2707 49),(R Z7567 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,(R Z4174 u48 48)⟩,⟨⟨(R u79 Z755 79),(R Z5824 u48 48),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1932,(R Z6939 u104 104),Z1932,Z1932⟩,⟨(R u124 (R u116 Z3099 116) 124),Z7758,(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩,Z4572⟩⟩,⟨⟨⟨Z87,(R (R Z4923 u76 76) u84 84),Z87,Z87⟩,⟨Z1171,(R Z6268 u104 104),Z1171,Z1171⟩,⟨Z2214,Z7136,Z2214,Z2214⟩,Z3498⟩,⟨⟨(R u79 Z344 79),(R Z5177 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1371,(R (R Z6648 u104 104) u118 118),Z1371,Z1371⟩,⟨(R u49 Z2515 49),(R (R Z7276 u104 104) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3875⟩,⟨⟨(R u15 Z634 15),(R Z5555 u48 48),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1796,Z6824,Z1796,Z1796⟩,⟨(R u127 Z2840 127),(R (R Z7636 u94 94) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R Z4222 u84 84)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5870 u48 48),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1959,Z6997,Z1959,Z1959⟩,⟨(R u127 Z3162 127),(R (R Z7825 u104 104) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4634 u48 48)⟩⟩,⟨⟨⟨Z159,(R Z4981 u76 76),Z159,Z159⟩,⟨Z1282,Z6416,Z1282,Z1282⟩,⟨Z2326,Z7169,Z2326,Z2326⟩,Z3589⟩,⟨⟨(R u1 Z414 1),(R Z5234 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1471,(R Z6720 u94 94),Z1471,Z1471⟩,⟨(R u113 Z2538 113),(R Z7343 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R Z4034 u48 48)⟩,⟨⟨Z694,(R Z5635 u106 106),Z694,Z694⟩,⟨Z1829,Z6851,Z1829,Z1829⟩,⟨(R u49 Z2920 49),(R (R Z7671 u104 104) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4374⟩,⟨⟨Z926,Z6028,Z926,Z926⟩,⟨(R Z2028 u104 104),Z7040,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R (R (R Z3225 u94 94) u118 118) u128 128),Z4726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4806 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1064,Z6124,Z1064,Z1064⟩,⟨(R Z2130 u106 106),(R Z7100 u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3352⟩,⟨⟨(R u65 Z237 65),(R (R Z5039 u76 76) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1303,(R Z6520 u94 94),Z1303,Z1303⟩,⟨Z2376,Z7223,Z2376,Z2376⟩,Z3686⟩,⟨⟨Z484,(R (R Z5299 u48 48) u84 84),Z484,Z484⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6753 u94 94),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),(R Z7440 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,(R Z4124 u84 84)⟩,⟨⟨(R u15 Z735 15),Z5787,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1919,(R Z6906 u94 94),Z1919,Z1919⟩,⟨(R u124 Z2995 124),(R Z7729 u94 94),(R u124 Z2995 124),(R u124 Z2995 124)⟩,Z4476⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4883 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u22 Z1098 22) u24 24),Z6200,(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨Z2148,(R Z7122 u94 94),Z2148,Z2148⟩,Z3437⟩,⟨⟨(R Z297 u86 86),Z5114,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R Z1336 u94 94),Z6588,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7247 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3831⟩,⟨⟨Z580,(R Z5493 u106 106),Z580,Z580⟩,⟨Z1736,Z6783,Z1736,Z1736⟩,⟨(R u113 Z2743 113),(R (R Z7581 u94 94) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z4186⟩,⟨⟨(R u15 Z763 15),(R (R Z5839 u48 48) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1936,Z6972,Z1936,Z1936⟩,⟨(R u124 (R u116 Z3111 116) 124),(R Z7764 u118 118),(R u124 (R u116 Z3111 116) 124),(R u124 (R u116 Z3111 116) 124)⟩,Z4590⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4933 u48 48) u76 76) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1218 88),(R Z6288 u118 118),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2240,Z7147,Z2240,Z2240⟩,Z3514⟩,⟨⟨Z366,(R Z5208 u84 84),Z366,Z366⟩,⟨(R Z1390 u95 95),(R Z6668 u118 118),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2526 113),Z7286,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3880⟩,⟨⟨(R u79 Z648 79),(R (R Z5568 u48 48) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1812,(R Z6829 u94 94),Z1812,Z1812⟩,⟨(R u127 Z2849 127),Z7643,(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R (R Z4240 u48 48) u84 84)⟩,⟨⟨(R u22 Z875 22),Z5968,(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R (R Z1973 u104 104) u118 118),Z7011,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u127 Z3166 127),(R (R Z7832 u104 104) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4652 u106 106)⟩⟩,⟨⟨⟨Z165,(R (R Z4995 u76 76) u106 106),Z165,Z165⟩,⟨Z1287,Z6436,Z1287,Z1287⟩,⟨Z2338,(R Z7177 u94 94),Z2338,Z2338⟩,Z3620⟩,⟨⟨(R u65 Z437 65),(R Z5246 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z6729 u118 118),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u49 Z2547 49),(R Z7352 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z4048⟩,⟨⟨Z702,(R Z5668 u48 48),Z702,Z702⟩,⟨Z1846,(R (R Z6867 u104 104) u118 118),Z1846,Z1846⟩,⟨(R u113 Z2943 113),(R Z7683 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4404⟩,⟨⟨(R Z964 u84 84),Z6044,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2034,(R Z7046 u104 104),Z2034,Z2034⟩,(R u63 Z3234 63),(R Z4737 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4822 u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1074 u86 86),Z6140,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2135,Z7108,Z2135,Z2135⟩,Z3394⟩,⟨⟨(R u22 Z255 22),(R (R Z5053 u48 48) u76 76),(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1307,Z6536,Z1307,Z1307⟩,⟨Z2384,(R Z7231 u104 104),Z2384,Z2384⟩,Z3708⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5421,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6759,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),(R Z7451 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z4138⟩,⟨⟨(R u79 Z743 79),(R Z5799 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1924,Z6912,Z1924,Z1924⟩,⟨(R Z3016 u106 106),Z7744,(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z4504⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4890 u48 48),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1151 u24 24),Z6216,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2152,(R Z7127 u94 94),Z2152,Z2152⟩,Z3456⟩,⟨⟨(R u15 Z308 15),Z5157,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1341,Z6608,Z1341,Z1341⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7252,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3848⟩,⟨⟨Z586,(R Z5517 u48 48),Z586,Z586⟩,⟨(R Z1760 u106 106),(R Z6791 u118 118),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u22 Z2768 22),(R Z7587 u94 94),(R u22 Z2768 22),(R u22 Z2768 22)⟩,(R Z4198 u84 84)⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z5847 u48 48) u106 106),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1940,(R Z6982 u94 94),Z1940,Z1940⟩,⟨(R (R u124 Z3120 124) u128 128),(R Z7798 u104 104),(R (R u124 Z3120 124) u128 128),(R (R u124 Z3120 124) u128 128)⟩,Z4602⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4959 u76 76) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1236,(R Z6324 u104 104),Z1236,Z1236⟩,⟨Z2246,(R (R Z7156 u104 104) u118 118),Z2246,Z2246⟩,Z3531⟩,⟨⟨(R Z378 u24 24),(R Z5219 u84 84),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1396,(R Z6696 u118 118),Z1396,Z1396⟩,⟨(R u113 Z2530 113),Z7295,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R Z3984 u84 84)⟩,⟨⟨Z669,(R Z5577 u48 48),Z669,Z669⟩,⟨Z1817,(R (R Z6837 u94 94) u118 118),Z1817,Z1817⟩,⟨Z2859,(R Z7650 u118 118),Z2859,Z2859⟩,(R Z4252 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z5992,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1978,(R Z7018 u104 104),Z1978,Z1978⟩,⟨Z3196,Z7845,Z3196,Z3196⟩,(R Z4663 u106 106)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5017 u48 48) u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1291,Z6460,Z1291,Z1291⟩,⟨Z2345,Z7190,Z2345,Z2345⟩,Z3637⟩,⟨⟨(R u65 Z447 65),(R (R Z5273 u48 48) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1499 u95 95),(R Z6737 u94 94),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2551 49),(R Z7378 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,(R Z4072 u76 76)⟩,⟨⟨Z710,(R Z5754 u106 106),Z710,Z710⟩,⟨(R u116 Z1858 116),Z6886,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2953 113),(R Z7692 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4418⟩,⟨⟨Z972,Z6064,Z972,Z972⟩,⟨Z2042,Z7056,Z2042,Z2042⟩,(R u127 Z3253 127),(R (R Z4747 u48 48) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4764 u48 48),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z992 u24 24) u52 52),Z6088,(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨Z2053,Z7070,Z2053,Z2053⟩,(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩,⟨⟨(R u1 Z201 1),(R Z5026 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1296,Z6492,Z1296,Z1296⟩,⟨Z2356,Z7198,Z2356,Z2356⟩,Z3645⟩,⟨⟨Z471,(R Z5282 u84 84),Z471,Z471⟩,⟨Z1510,Z6744,Z1510,Z1510⟩,⟨(R u113 Z2576 113),Z7417,(R u113 Z2576 113),(R u113 Z2576 113)⟩,(R Z4092 u76 76)⟩,⟨⟨(R Z721 u94 94),(R Z5764 u48 48),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1871,Z6895,Z1871,Z1871⟩,⟨Z2965,(R (R Z7714 u94 94) u104 104),Z2965,Z2965⟩,(R Z4444 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4864 u48 48),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1084 22),Z6168,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2141,Z7114,Z2141,Z2141⟩,Z3413⟩,⟨⟨Z277,(R Z5070 u84 84),Z277,Z277⟩,⟨Z1323,Z6556,Z1323,Z1323⟩,⟨(R Z2395 u106 106),(R Z7238 u94 94),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3773⟩,⟨⟨(R u79 Z550 79),(R Z5469 u48 48),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6768 u94 94),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 (R u116 Z2690 116) 124),(R Z7473 u104 104),(R u124 (R u116 Z2690 116) 124),(R u124 (R u116 Z2690 116) 124)⟩,Z4156⟩,⟨⟨(R u79 Z750 79),(R Z5813 u48 48),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1929,Z6934,Z1929,Z1929⟩,⟨(R u127 Z3056 127),(R Z7753 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4560⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4912 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1159 88),(R Z6252 u94 94),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2162,Z7132,Z2162,Z2162⟩,Z3493⟩,⟨⟨(R u79 Z334 79),(R Z5168 u48 48),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1363,(R Z6632 u104 104),Z1363,Z1363⟩,⟨(R (R Z2505 u104 104) u128 128),Z7267,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3868⟩,⟨⟨Z591,Z5548,Z591,Z591⟩,⟨Z1770,Z6820,Z1770,Z1770⟩,⟨(R u63 Z2826 63),Z7626,(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z4216 u84 84)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5859 u48 48),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1950,(R Z6994 u104 104),Z1950,Z1950⟩,⟨(R u127 Z3152 127),(R Z7819 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4618⟩⟩,⟨⟨⟨Z139,(R (R Z4975 u48 48) u76 76),Z139,Z139⟩,⟨Z1262,Z6404,Z1262,Z1262⟩,⟨(R u124 Z2285 124),Z7163,(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3553⟩,⟨⟨(R u88 Z393 88),(R Z5230 u84 84),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u124 Z1424 124),Z6715,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u113 Z2535 113),(R Z7336 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z4020⟩,⟨⟨Z690,(R Z5613 u48 48),Z690,Z690⟩,⟨Z1823,(R Z6846 u118 118),Z1823,Z1823⟩,⟨(R (R Z2885 u24 24) u52 52),Z7662,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩,Z4366⟩,⟨⟨Z917,Z6012,Z917,Z917⟩,⟨(R Z2024 u104 104),(R Z7032 u118 118),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3202,(R Z4710 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4777 u84 84) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1031 22),Z6108,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2107,Z7095,Z2107,Z2107⟩,Z3320⟩,⟨⟨(R u65 Z226 65),(R (R Z5036 u76 76) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1300,(R (R Z6508 u94 94) u104 104),Z1300,Z1300⟩,⟨Z2366,Z7217,Z2366,Z2366⟩,Z3675⟩,⟨⟨Z480,(R (R (R Z5294 u48 48) u84 84) u106 106),Z480,Z480⟩,⟨(R u22 Z1520 22),Z6749,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z7434 u94 94),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,(R (R Z4106 u48 48) u76 76)⟩,⟨⟨(R u15 Z727 15),(R Z5779 u48 48),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1899,Z6901,Z1899,Z1899⟩,⟨Z2990,(R (R Z7725 u94 94) u118 118),Z2990,Z2990⟩,Z4458⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4872 u48 48),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1094 22),Z6188,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2145,(R Z7119 u94 94),Z2145,Z2145⟩,Z3433⟩,⟨⟨(R Z294 u86 86),(R Z5108 u106 106),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1330,(R Z6576 u104 104),Z1330,Z1330⟩,⟨(R Z2400 u106 106),(R Z7243 u94 94),(R Z2400 u106 106),(R Z2400 u106 106)⟩,Z3828⟩,⟨⟨(R u79 Z557 79),(R Z5489 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1733,Z6778,Z1733,Z1733⟩,⟨(R u49 Z2719 49),(R Z7571 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,(R Z4176 u48 48)⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5828 u48 48),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1933,Z6941,Z1933,Z1933⟩,⟨(R u124 Z3101 124),Z7759,(R u124 Z3101 124),(R u124 Z3101 124)⟩,(R Z4576 u48 48)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4927 u76 76) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1181 u95 95),Z6272,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2236,Z7139,Z2236,Z2236⟩,Z3508⟩,⟨⟨(R u79 Z346 79),(R Z5183 u48 48),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1375,(R Z6652 u104 104),Z1375,Z1375⟩,⟨(R u49 Z2518 49),(R Z7277 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3876⟩,⟨⟨(R u79 Z645 79),Z5556,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1798,Z6825,Z1798,Z1798⟩,⟨(R u127 Z2841 127),(R Z7638 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R Z4224 u84 84)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5956,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1968,(R Z6999 u118 118),Z1968,Z1968⟩,⟨(R u127 Z3163 127),(R Z7826 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4636 u48 48)⟩⟩,⟨⟨⟨Z160,(R (R Z4984 u76 76) u106 106),Z160,Z160⟩,⟨Z1283,Z6420,Z1283,Z1283⟩,⟨Z2327,(R Z7172 u118 118),Z2327,Z2327⟩,Z3594⟩,⟨⟨(R u1 Z415 1),(R Z5237 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1491,(R Z6724 u104 104),Z1491,Z1491⟩,⟨(R u113 Z2539 113),(R (R Z7346 u94 94) u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,(R Z4036 u48 48)⟩,⟨⟨Z695,(R Z5639 u48 48),Z695,Z695⟩,⟨Z1831,Z6858,Z1831,Z1831⟩,⟨(R u49 Z2921 49),(R Z7676 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4384⟩,⟨⟨Z938,Z6032,Z938,Z938⟩,⟨Z2029,Z7041,Z2029,Z2029⟩,(R (R (R Z3227 u94 94) u118 118) u128 128),Z4728⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4816,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1070 u86 86),(R Z6128 u94 94),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2131 u106 106),Z7102,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3359⟩,⟨⟨(R u65 Z239 65),(R (R Z5041 u76 76) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1304,(R (R Z6527 u94 94) u118 118),Z1304,Z1304⟩,⟨Z2377,Z7226,Z2377,Z2377⟩,Z3690⟩,⟨⟨(R Z506 u76 76),(R (R Z5307 u48 48) u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u96 (R u88 Z1649 88) 96),Z6754,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u113 Z2633 113),(R (R Z7442 u94 94) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z4130⟩,⟨⟨(R u15 Z738 15),(R Z5789 u106 106),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1920,Z6907,Z1920,Z1920⟩,⟨(R u124 Z3002 124),(R Z7734 u104 104),(R u124 Z3002 124),(R u124 Z3002 124)⟩,Z4484⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4885 u48 48) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u22 Z1100 22) u24 24),Z6204,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2149,(R Z7123 u94 94),Z2149,Z2149⟩,Z3452⟩,⟨⟨(R Z298 u86 86),Z5148,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R Z1337 u94 94),(R Z6596 u118 118),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7248,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3832⟩,⟨⟨Z581,Z5511,Z581,Z581⟩,⟨Z1737,Z6784,Z1737,Z1737⟩,⟨(R u113 Z2744 113),(R Z7583 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z4188⟩,⟨⟨(R u79 Z786 79),(R Z5842 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1937,(R Z6975 u104 104),Z1937,Z1937⟩,⟨(R u124 (R u116 Z3112 116) 124),Z7765,(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩,Z4592⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4934 u76 76) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z6292,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2241,Z7151,Z2241,Z2241⟩,Z3527⟩,⟨⟨(R Z374 u24 24),(R Z5214 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1392 u95 95),Z6672,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2527 113),(R Z7288 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3881⟩,⟨⟨(R u79 Z656 79),(R Z5569 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1813,(R (R Z6832 u94 94) u104 104),Z1813,Z1813⟩,⟨(R u127 Z2850 127),(R Z7645 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R Z4242 u84 84)⟩,⟨⟨(R u22 Z876 22),Z5980,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨(R Z1975 u118 118),Z7012,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3175,Z7833,Z3175,Z3175⟩,(R Z4656 u106 106)⟩⟩,⟨⟨⟨Z180,(R (R Z4998 u48 48) u76 76),Z180,Z180⟩,⟨Z1288,(R Z6444 u118 118),Z1288,Z1288⟩,⟨Z2340,(R Z7181 u104 104),Z2340,Z2340⟩,Z3632⟩,⟨⟨(R u65 Z440 65),(R Z5255 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1495 u94 94) u95 95),Z6731,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u49 Z2548 49),Z7356,(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R Z4052 u76 76)⟩,⟨⟨Z704,(R (R Z5689 u48 48) u106 106),Z704,Z704⟩,⟨(R u116 Z1847 116),(R Z6872 u118 118),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2946 113),Z7684,(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4406 u48 48)⟩,⟨⟨(R Z965 u84 84),Z6052,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2036,Z7048,Z2036,Z2036⟩,(R u63 Z3238 63),(R Z4742 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4831 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1075,(R Z6144 u104 104),Z1075,Z1075⟩,⟨Z2137,Z7109,Z2137,Z2137⟩,Z3395⟩,⟨⟨(R u22 Z261 22),(R Z5059 u84 84),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1308,Z6540,Z1308,Z1308⟩,⟨Z2388,Z7232,Z2388,Z2388⟩,Z3716⟩,⟨⟨(R Z510 u106 106),Z5422,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6762 u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u124 (R u116 Z2678 116) 124),(R Z7454 u104 104),(R u124 (R u116 Z2678 116) 124),(R u124 (R u116 Z2678 116) 124)⟩,Z4140⟩,⟨⟨(R u79 Z744 79),(R Z5801 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1925,(R Z6915 u118 118),Z1925,Z1925⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7746 u118 118),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,Z4510⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4894 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1153 u24 24),Z6220,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2153,Z7128,Z2153,Z2153⟩,Z3458⟩,⟨⟨(R u15 Z309 15),(R Z5158 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1343,Z6612,Z1343,Z1343⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7255 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3849⟩,⟨⟨Z587,Z5522,Z587,Z587⟩,⟨Z1761,Z6813,Z1761,Z1761⟩,⟨(R u22 Z2769 22),Z7596,(R u22 Z2769 22),(R u22 Z2769 22)⟩,(R Z4202 u84 84)⟩,⟨⟨(R u79 Z793 79),(R (R Z5849 u48 48) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1941,(R (R Z6985 u94 94) u104 104),Z1941,Z1941⟩,⟨Z3124,(R (R Z7801 u104 104) u118 118),Z3124,Z3124⟩,Z4604⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4962 u48 48) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1247,Z6328,Z1247,Z1247⟩,⟨Z2251,(R Z7157 u104 104),Z2251,Z2251⟩,Z3533⟩,⟨⟨(R Z379 u24 24),(R Z5223 u84 84),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1397,Z6700,Z1397,Z1397⟩,⟨(R u113 Z2531 113),(R Z7296 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z4002⟩,⟨⟨Z671,(R Z5581 u48 48),Z671,Z671⟩,⟨Z1818,Z6839,Z1818,Z1818⟩,⟨(R (R Z2881 u24 24) u52 52),Z7651,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,Z4314⟩,⟨⟨(R (R Z912 u84 84) u86 86),Z5996,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z2001,(R (R Z7020 u104 104) u118 118),Z2001,Z2001⟩,⟨Z3197,(R Z7848 u118 118),Z3197,Z3197⟩,(R Z4672 u106 106)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5021 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1292,Z6464,Z1292,Z1292⟩,⟨Z2347,(R Z7191 u94 94),Z2347,Z2347⟩,Z3639⟩,⟨⟨(R u65 Z449 65),(R Z5274 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u22 Z1505 22),Z6738,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R (R Z7381 u104 104) u118 118),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,(R Z4074 u76 76)⟩,⟨⟨Z712,(R Z5757 u48 48),Z712,Z712⟩,⟨Z1859,Z6889,Z1859,Z1859⟩,⟨(R u113 Z2955 113),(R (R Z7695 u94 94) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4420⟩,⟨⟨Z973,Z6068,Z973,Z973⟩,⟨Z2043,(R Z7057 u94 94),Z2043,Z2043⟩,(R u127 Z3254 127),(R Z4750 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19935 ok19935)
