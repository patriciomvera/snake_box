import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s35391 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309881) (lf 6789203550022498926628) (lf 57349)) (node (lf 8191210140627507527822) (lf 79169132593168) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729259987013) (lf 1008908577555349562) (lf 57729259987013) (lf 57729259987013)) (node (lf 7181262891) (lf 1062964968028889170) (lf 7181262891) (lf 7181262891))) (node (node (lf 40133852274697) (lf 3318163) (lf 107763280150566) (lf 40133852274697)) (node (lf 837765199679471754) (lf 83567984410648) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16174882961) (lf 9150512912042392404040) (lf 16174882961) (lf 16174882961)) (node (lf 2105585) (lf 9002839845076273135624) (lf 2105585) (lf 2105585))) (node (node (lf 9731940489) (lf 89620398833688) (lf 8117414170323392626744) (lf 9731940489)) (node (lf 64325255864357) (lf 900815587817979950) (lf 64325255864357) (lf 64325255864357)) (node (lf 138003407855819) (lf 1117015861212676192) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153058410315284664) (lf 6936777489418304241676) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101715094446217) (lf 1080973874818842696) (lf 127556503011396) (lf 101715094446217)) (node (lf 4094124085) (lf 927851479636181044) (lf 4094124085) (lf 4094124085)) (node (lf 1876069) (lf 860285396771553322) (lf 1876069) (lf 1876069)) (node (lf 17249018081) (lf 93468420816916) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1204363) (lf 3227973) (lf 7231970443788607258660) (lf 1204363)) (node (lf 352291) (lf 79169937997840) (lf 352291) (lf 352291)) (node (lf 50033081294923) (lf 9150666026733141884986) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930637) (lf 1099005865245966440) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1138699) (lf 3342697) (lf 8117414162626811232298) (lf 1138699)) (node (lf 1351139265865924644) (lf 8855274908481676066840) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 63228026183699) (lf 9150666034429723279432) (lf 63228026183699) (lf 63228026183699)) (node (lf 68727597867123) (lf 120955406614536) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12013723795) (lf 4295393315) (lf 8117477220718175928376) (lf 12013723795)) (node (lf 100617327796375) (lf 981880382318706734) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057741) (lf 1044909887320743944) (lf 68725987057741) (lf 68725987057741)) (node (lf 1130536563082215610) (lf 7748479264659274694668) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 14698111123) (lf 1008919579315667022) (lf 8707908146763358076998) (lf 14698111123)) (node (lf 11806208975238779568160) (lf 113255335444532) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906676933) (lf 12819251250) (lf 15906676933) (lf 15906676933)) (node (lf 3293449) (lf 8707691946493453205524) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3391821) (lf 8560181053094384680996) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 1008885487811264528) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59928551710789) (lf 131948912148544) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449960527) (lf 7231790284410349322248) (lf 7449960527) (lf 7449960527))) (node (node (lf 1140957195) (lf 3375481) (lf 9003074050948594499626) (lf 1140957195)) (node (lf 1974447) (lf 8855337958876459368472) (lf 1974447) (lf 1974447)) (node (lf 64327135158341) (lf 1008926169741606988) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147495) (lf 8117234002149041668108) (lf 8121147495) (lf 8121147495))) (node (node (lf 83572884127876) (lf 100066497888310) (lf 8117450201319434911804) (lf 83572884127876)) (node (lf 66524816023605) (lf 981880382318870574) (lf 66524816023605) (lf 66524816023605)) (node (lf 1585337444088922204) (lf 1062926485121916940) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1007735) (lf 8117477196528920117260) (lf 1007735) (lf 1007735))) (node (node (lf 12684796045) (lf 117660831416406) (lf 9003056058540317540434) (lf 12684796045)) (node (lf 97926681115943860034904130) (lf 1117015860944044084) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638257831) (lf 12617244732) (lf 15638257831) (lf 15638257831)) (node (lf 3522841) (lf 111060607123476) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9597689991) (lf 3424597) (lf 9003001990056021557284) (lf 9597689991)) (node (lf 1351817) (lf 9150593946049359642640) (lf 1351817) (lf 1351817)) (node (lf 12322920488879339945998) (lf 119855089664064) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13577380161132323242088) (lf 8707610875103090622472) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222795) (lf 3359103) (lf 9002902918560800620594) (lf 11745222795)) (node (lf 1089973376418857106) (lf 1080947480969510936) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1108007568553951430) (lf 981902372551442516) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2039929) (lf 9002749775282748817420) (lf 2039929) (lf 2039929))) (node (node (lf 7896026202252887867526) (lf 123158389325888) (lf 8707854098070271393852) (lf 7896026202252887867526)) (node (lf 103916399648939) (lf 102258876825652) (lf 103916399648939) (lf 103916399648939)) (node (lf 106994141370981130044981282) (lf 1062954525352886292) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023615) (lf 6567779561946705330196) (lf 2023615) (lf 2023615))) (node (node (lf 188431) (lf 7600743184681767469072) (lf 188431) (lf 188431)) (node (lf 98531217785703672605851654) (lf 9150485880549023481910) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196222757368004680) (lf 1098986074036666436) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3326251) (lf 6272640672762163413028) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 548869) (lf 3473723) (lf 7453286336677250744356) (lf 548869)) (node (lf 6509830169) (lf 1008885487811067920) (lf 6509830169) (lf 6509830169)) (node (lf 1477237857281687560) (lf 8855337977568157040698) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 15906726059) (lf 14967079004) (lf 15906726059) (lf 15906726059))) (node (node (lf 84122371432583) (lf 3473761) (lf 127554489745446) (lf 84122371432583)) (node (lf 8633913991695749628042) (lf 1116976278525083672) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131955221397648) (lf 1008916274136907848) (lf 131955221397648) (lf 131955221397648)) (node (lf 7718199347) (lf 8560136001704948105224) (lf 7718199347) (lf 7718199347))) (node (node (lf 1319057) (lf 95668450787374) (lf 7305793459875714990136) (lf 1319057)) (node (lf 64325524299797) (lf 1008901980485484590) (lf 64325524299797) (lf 64325524299797)) (node (lf 9224371956933029675162) (lf 666607518017028104) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 9002812825677532119052) (lf 2056315) (lf 2056315))) (node (node (lf 828746454143238280) (lf 109964250021960) (lf 8707854102468317904964) (lf 828746454143238280)) (node (lf 68723839311925) (lf 1008916274136809524) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047258149) (lf 909832139498405930) (lf 7047258149) (lf 7047258149)) (node (lf 3187075) (lf 7231925398996240449556) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 3162439) (lf 8117414159328276348964) (lf 1597587)) (node (lf 1400995) (lf 981863889644290064) (lf 1400995) (lf 1400995)) (node (lf 99739700883462732043010058) (lf 109956800512064) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110016824881924623630630988) (lf 6272523563778688778248) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5033517067) (lf 3408241) (lf 7305793452179133595690) (lf 5033517067)) (node (lf 1433647) (lf 927825091357048856) (lf 1433647) (lf 1433647)) (node (lf 102158438020455122562727954) (lf 981897974504865868) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528305913909) (lf 8707854069482969071624) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161436819) (lf 109955995164724) (lf 120958627840056) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 900815588086579246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12839492374438441861204) (lf 860280996711710732) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727329366109) (lf 9002857861673805905932) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10403094669) (lf 117660831105108) (lf 127556905664586) (lf 10403094669)) (node (lf 11806492703664705568800) (lf 113258019799092) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15369543845) (lf 882806688410271800) (lf 15369543845) (lf 15369543845)) (node (lf 3440913) (lf 103364025614356) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221568645) (lf 3359055) (lf 8117477209723059650596) (lf 13221568645)) (node (lf 12282290311) (lf 8265069165716397735952) (lf 12282290311) (lf 12282290311)) (node (lf 59928551710733) (lf 1008919572671742016) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194343) (lf 6272631650169745866760) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940485) (lf 3473785) (lf 8560118010396182773810) (lf 9731940485)) (node (lf 1466419) (lf 83568521478168) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 1117015860944044108) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986798679) (lf 6125057699778824273932) (lf 7986798679) (lf 7986798679))) (node (node (lf 3691192343) (lf 900827140340645946) (lf 108864268189756) (lf 3691192343)) (node (lf 12416639129) (lf 95665833803822) (lf 12416639129) (lf 12416639129)) (node (lf 1585337444088922144) (lf 860280997248581652) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 974943) (lf 8117513225325939146764) (lf 974943) (lf 974943))) (node (node (lf 846764701211852940) (lf 119859854671962) (lf 129757942218856) (lf 846764701211852940)) (node (lf 97926681115943859833552900) (lf 136347764326452) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781927) (lf 909834889686761540) (lf 16577781927) (lf 16577781927)) (node (lf 3490079) (lf 8117513229723985657876) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 6936741474914936373286) (lf 11208351879)) (node (lf 1515657) (lf 783709901536215064) (lf 1515657) (lf 1515657)) (node (lf 13893197967) (lf 1117024657037197376) (lf 13893197967) (lf 13893197967)) (node (lf 1657395039200706664) (lf 93467615510536) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13892968591) (lf 3473791) (lf 120958225186866) (lf 13892968591)) (node (lf 31339638579221) (lf 963853891463200792) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798001593970114710) (lf 1080983764853276756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466164280) (lf 7231871351402665394188) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 31337759285257) (lf 109956263641123) (lf 8117459212916736180292) (lf 31337759285257)) (node (lf 138001394393259) (lf 102262903357492) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876163) (lf 860290893927120932) (lf 1876163) (lf 1876163)) (node (lf 2105473) (lf 7305649324896429572116) (lf 2105473) (lf 2105473))) (node (node (lf 86441664369572614215221262) (lf 8264825971336519286800) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127007486189767) (lf 1116992771199696950) (lf 127007486189767) (lf 127007486189767)) (node (lf 16712016103) (lf 1062958370959122502) (lf 16712016103) (lf 16712016103)) (node (lf 3440943) (lf 8117315080136474017828) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 9002812838871671652388) (lf 1138821)) (node (lf 1319065) (lf 819734301314039824) (lf 1319065) (lf 1319065)) (node (lf 13490512009) (lf 1008908577555447866) (lf 13490512009) (lf 13490512009)) (node (lf 16846250155) (lf 15838576735) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268778629) (lf 3162467) (lf 6936777505910978658346) (lf 10268778629)) (node (lf 4093992973) (lf 819738700165857304) (lf 4093992973) (lf 4093992973)) (node (lf 1728595) (lf 8043744296414825070664) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 8117450172732132589576) (lf 16443662547) (lf 16443662547))) (node (node (lf 3422724115) (lf 900827139535339566) (lf 8117450199120411656248) (lf 3422724115)) (node (lf 31339772796967) (lf 819750793988456494) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555817045) (lf 882810539452432392) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389615675) (lf 7453313345080875483148) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959644179) (lf 119859854393420) (lf 9003074065242245660740) (lf 3959644179)) (node (lf 1564735) (lf 113254932774964) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 11409285162) (lf 7852564549) (lf 7852564549)) (node (lf 3252619) (lf 8707664924895688933396) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409359877) (lf 3342663) (lf 7305793448880598712356) (lf 1409359877)) (node (lf 6778429477) (lf 900799095412162576) (lf 6778429477) (lf 6778429477)) (node (lf 129207314800843) (lf 1080973869248479296) (lf 129207314800843) (lf 129207314800843)) (node (lf 16108069098) (lf 7305541231908302716936) (lf 16108069098) (lf 16108069098))) (node (node (lf 13624254603) (lf 3506545) (lf 9002893906963499352106) (lf 13624254603)) (node (lf 11142328850567594819598) (lf 1008889885857677336) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089990970954113218) (lf 119852807913548) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136355885498596) (lf 6124985642184786214924) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 46730922074131) (lf 119859854393396) (lf 8707854095871248138296) (lf 46730922074131)) (node (lf 1515577) (lf 9150485876150976970798) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 909832137485139980) (lf 778331) (lf 778331)) (node (lf 114852675792889672658288700) (lf 8117450174931155845132) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14832328845) (lf 123158389325908) (lf 9003002010946742485066) (lf 14832328845)) (node (lf 614467) (lf 136347495596084) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 14966784056) (lf 7047274567) (lf 7047274567)) (node (lf 3522835) (lf 7748515297854340235284) (lf 3522835) (lf 3522835)))) (node (node (node (lf 11074183301) (lf 3490127) (lf 8117513238520078680100) (lf 11074183301)) (node (lf 1368229) (lf 1116971880478834704) (lf 1368229) (lf 1368229)) (node (lf 59929625468941) (lf 119852807913536) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943791) (lf 7231862342004387381256) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140973575) (lf 3219847) (lf 7453331380370105925682) (lf 1140973575)) (node (lf 92487031301390908245950482) (lf 1080947480969445400) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12544308438262509764628) (lf 136347764326476) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712130775) (lf 6936714439023520940044) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268893319) (lf 107214866972730) (lf 8117477222917199183932) (lf 10268893319)) (node (lf 136351858475160) (lf 100059853537332) (lf 136351858475160) (lf 136351858475160)) (node (lf 843877) (lf 882810540257738772) (lf 843877) (lf 843877)) (node (lf 2105591) (lf 129751768203276) (lf 2105591) (lf 2105591))) (node (node (lf 990895282450497676) (lf 136352529088632) (lf 9003074085033454960744) (lf 990895282450497676)) (node (lf 1026930679425286276) (lf 100061195796534) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642343) (lf 13154902084) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260709) (lf 127553281785876) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 8707664934791293583398) (lf 13356032135)) (node (lf 1044936279761125512) (lf 7600842268271616311320) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15101190345) (lf 109956800544840) (lf 15101190345) (lf 15101190345)) (node (lf 1974511) (lf 97865662087176) (lf 1974511) (lf 1974511))) (node (node (lf 10035172900632860393480) (lf 783715955024183312) (lf 8707854092572713254962) (lf 10035172900632860393480)) (node (lf 64325524299827) (lf 8855446045267516456984) (lf 64325524299827) (lf 64325524299827)) (node (lf 104576584825608357357961290) (lf 1117024657037197396) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905775554745) (lf 6936741460621285212172) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10330428896601853558792) (lf 109956800512035) (lf 8117477227315245695044) (lf 10330428896601853558792)) (node (lf 7010609527555859234970) (lf 5637668916) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892547) (lf 12819136548) (lf 1892547) (lf 1892547)) (node (lf 8658067521) (lf 8117306064141126238228) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564833) (lf 783705504295010320) (lf 1564833) (lf 1564833)) (node (lf 127008023109831) (lf 1116992771199762486) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241481) (lf 990902975072010314) (lf 15638241481) (lf 15638241481)) (node (lf 3195187) (lf 7231889378995314442276) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 101166076067876) (lf 1138823)) (node (lf 15100813465) (lf 837748699823554576) (lf 15100813465) (lf 15100813465)) (node (lf 128106595131529) (lf 1008908577555513402) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930667) (lf 16375513183) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 110511187435657) (lf 3342691) (lf 8707691958588081111082) (lf 110511187435657)) (node (lf 7315365925) (lf 8855256894083166552088) (lf 7315365925) (lf 7315365925)) (node (lf 50033483997203) (lf 8855419050058031251528) (lf 50033483997203) (lf 50033483997203)) (node (lf 16846315731) (lf 8707754990291166740488) (lf 16846315731) (lf 16846315731))) (node (node (lf 10134659219) (lf 1008901984982138926) (lf 108863999754296) (lf 10134659219)) (node (lf 101717107957927) (lf 900815587818078254) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605909) (lf 12818907144) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846315707) (lf 8707691942095406694412) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269899) (lf 136352529055820) (lf 127556637229126) (lf 1269899)) (node (lf 516143) (lf 123151745384500) (lf 516143) (lf 516143)) (node (lf 16443580645) (lf 860290894866645042) (lf 16443580645) (lf 16443580645)) (node (lf 3326211) (lf 7748461254658811691028) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483134469) (lf 3244363) (lf 8560172045895129923620) (lf 2483134469)) (node (lf 1368103) (lf 900799098633388048) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 5637767232) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211051) (lf 8707493781512778776584) (lf 7584211051) (lf 7584211051))) (node (node (lf 13624369291) (lf 3277173) (lf 129753781469226) (lf 13624369291)) (node (lf 11745419407) (lf 900803493458673688) (lf 11745419407) (lf 11745419407)) (node (lf 8929206034056095482002) (lf 8322187340) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443654372) (lf 7231790286609372577804) (lf 16443654372) (lf 16443654372))) (node (node (lf 10182981059645083369476) (lf 107214598144054) (lf 9003074058645175894072) (lf 10182981059645083369476)) (node (lf 35737953558553) (lf 1116988373153185838) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827035) (lf 9396019212) (lf 1827035) (lf 1827035)) (node (lf 1056891) (lf 108861046964236) (lf 1056891) (lf 1056891))) (node (node (lf 14832378005) (lf 13087244372) (lf 129756465823826) (lf 14832378005)) (node (lf 1663171) (lf 1117010363385823284) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 891817742196850748) (lf 6912794663) (lf 6912794663)) (node (lf 3326229) (lf 8707745989688981749780) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3227987) (lf 129753378816036) (lf 1105927)) (node (lf 1908903) (lf 8265123208911926280208) (lf 1908903) (lf 1908903)) (node (lf 12249124504285601103884) (lf 8322187328) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8855513644349823500462) (lf 8560027915313891016712) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301985295) (lf 3441021) (lf 107764085456946) (lf 5301985295)) (node (lf 133603213631667) (lf 9150512885654113337368) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038389123694614) (lf 8043744299713359953998) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781975) (lf 90169349013516) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 13086851136) (lf 120958896275516) (lf 14429642899)) (node (lf 94902964506261946789871642) (lf 1008906378532012084) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 942187) (lf 9932890132) (lf 942187) (lf 942187)) (node (lf 2056431) (lf 8707908114877520871436) (lf 2056431) (lf 2056431))) (node (node (lf 270351) (lf 6862873421732043227152) (lf 270351) (lf 270351)) (node (lf 47834058006599) (lf 100063880151094) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642313) (lf 1044942872669577284) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211559) (lf 9003001981259928535060) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40133315338247) (lf 3178845) (lf 7231970444888118886438) (lf 40133315338247)) (node (lf 102816082649227) (lf 783709906368053272) (lf 102816082649227) (lf 102816082649227)) (node (lf 15101190289) (lf 1080973869248512072) (lf 15101190289) (lf 15101190289)) (node (lf 17248952557) (lf 7305739390291907379208) (lf 17248952557) (lf 17248952557))) (node (node (lf 1224996691971768328) (lf 1080971122617221136) (lf 7231970454783723536440) (lf 1224996691971768328)) (node (lf 33538930286629) (lf 1080947481775046680) (lf 33538930286629) (lf 33538930286629)) (node (lf 138003542139091) (lf 9150593986731289870426) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905641238713) (lf 93467883945996) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 101715094462613) (lf 1008916280780783688) (lf 8560235113882099269700) (lf 101715094462613)) (node (lf 1548349) (lf 131948912050228) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 1062954526426628132) (lf 1925283) (lf 1925283)) (node (lf 8657969249) (lf 6567788569145960087572) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826971) (lf 8043564121643404345360) (lf 1826971) (lf 1826971)) (node (lf 8486430125394151096454) (lf 1116992771468492854) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016073) (lf 1062972121162809418) (lf 16712016073) (lf 16712016073)) (node (lf 3359031) (lf 8117333094534983532580) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 90117) (lf 3359035) (lf 6936777502612443775012) (lf 90117)) (node (lf 1318945) (lf 900799095143563280) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 1116994970222854202) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 1098993770618060882) (lf 16040960235) (lf 16040960235))) (node (node (lf 79791760533807327459983364) (lf 3375457) (lf 8707745999584586399782) (lf 79791760533807327459983364)) (node (lf 1053944579064422562) (lf 83568521281560) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16175079569) (lf 927851482723237960) (lf 16175079569) (lf 16175079569)) (node (lf 1990771) (lf 7231970428395444469768) (lf 1990771) (lf 1990771))) (node (node (lf 1187981) (lf 107212584878104) (lf 8560136028093227171896) (lf 1187981)) (node (lf 64325255864341) (lf 95662612316206) (lf 64325255864341) (lf 64325255864341)) (node (lf 120410684874907) (lf 1117024657305698416) (lf 120410684874907) (lf 120410684874907)) (node (lf 1121531563521933496) (lf 7231925394598193938444) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6789122479188201341064) (lf 1117002671837872200) (lf 129755526299716) (lf 6789122479188201341064)) (node (lf 68723570860085) (lf 109956800512052) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315726437) (lf 860290894329774122) (lf 7315726437) (lf 7315726437)) (node (lf 17248952545) (lf 8707628896098669903892) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1335435) (lf 3260741) (lf 7305757420083579682852) (lf 1335435)) (node (lf 417827) (lf 927820693310537744) (lf 417827) (lf 417827)) (node (lf 50032947060747) (lf 1116994970491748410) (lf 50032947060747) (lf 50032947060747)) (node (lf 8389533805) (lf 1099008064269221996) (lf 8389533805) (lf 8389533805))) (node (node (lf 2885787659) (lf 3244397) (lf 8560136020396645777450) (lf 2885787659)) (node (lf 1351139264657915916) (lf 837753101896597528) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 102158438020456222141603906) (lf 1080973870054113352) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727329415221) (lf 127552476479496) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14161207443) (lf 4496818228) (lf 8707773031077955321912) (lf 14161207443)) (node (lf 135801968418983) (lf 1008901980485582894) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718556749) (lf 1062954524547579912) (lf 68725718556749) (lf 68725718556749)) (node (lf 68727732084845) (lf 103363488743436) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550627467) (lf 1080977173353726030) (lf 9003056051943247773766) (lf 12550627467)) (node (lf 11806492703664705601592) (lf 1008919572671742004) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906676901) (lf 11946156082) (lf 15906676901) (lf 15906676901)) (node (lf 3326217) (lf 9002839851673342902292) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3457357) (lf 8707755005684329529380) (lf 9463472261)) (node (lf 12282355879) (lf 1116971880478769168) (lf 12282355879) (lf 12282355879)) (node (lf 42336231399437) (lf 136347495530560) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927727) (lf 81372987424776) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140957189) (lf 3408249) (lf 6936804531906789441586) (lf 1140957189)) (node (lf 16174669969) (lf 9150485864056349065240) (lf 16174669969) (lf 16174669969)) (node (lf 46734814781461) (lf 1080983764853276748) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 8559955859918876213260) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 107214598537270) (lf 8560172059089269456956) (lf 1237015)) (node (lf 66524279119897) (lf 1008901980485746734) (lf 66524279119897) (lf 66524279119897)) (node (lf 1585320401457348640) (lf 1062972117002059788) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 1007727) (lf 8707773006888699510796) (lf 1007727) (lf 1007727))) (node (node (lf 14832279693) (lf 1008926176385433690) (lf 127558113624156) (lf 14832279693)) (node (lf 97926090784102505085681668) (lf 123153624596532) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911047) (lf 990895278490615868) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 8117477200926966628372) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134560903) (lf 3490133) (lf 8707908128071660404772) (lf 10134560903)) (node (lf 1908901) (lf 1008885489690476560) (lf 1908901) (lf 1908901)) (node (lf 12322920488879339913230) (lf 1080987063388209216) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657386792662171752) (lf 6936741458422261956616) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13892706443) (lf 3383707) (lf 111062620389426) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 1116976278525345816) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 999917328870719638) (lf 1008923970718318676) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528306077753) (lf 6272640659568023879692) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1253401) (lf 131954482479168) (lf 8707908141265799938108) (lf 1253401)) (node (lf 103916399648923) (lf 900822184887795764) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892581) (lf 1062930883168428052) (lf 1892581) (lf 1892581)) (node (lf 1958111) (lf 6789140490831622602772) (lf 1958111) (lf 1958111))) (node (node (lf 778263) (lf 684626313834856464) (lf 778263) (lf 778263)) (node (lf 98531217821732469624815622) (lf 900819989354315830) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282196226605860044872) (lf 13289119814) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3391789) (lf 6936723459416915230756) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 155655) (lf 3522875) (lf 97867541135396) (lf 155655)) (node (lf 4362346513) (lf 1080943082922737680) (lf 4362346513) (lf 4362346513)) (node (lf 1477237857281671176) (lf 9150485882748046737466) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16040943819) (lf 15570821224) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268778631) (lf 3490145) (lf 129753513033766) (lf 10268778631)) (node (lf 4093992997) (lf 83571205636120) (lf 4093992997) (lf 4093992997)) (node (lf 131956429406352) (lf 1080973869248577608) (lf 131956429406352) (lf 131956429406352)) (node (lf 111830139851395719213236274) (lf 8707709954294892953608) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1204243) (lf 95668450885678) (lf 7453367412465659838520) (lf 1204243)) (node (lf 64324987297813) (lf 1080959575597154350) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956933029609626) (lf 860277697908342792) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615731) (lf 6936804511016068513804) (lf 8389615731) (lf 8389615731))) (node (node (lf 828750302635278472) (lf 113262784528460) (lf 9003002007648207601732) (lf 828750302635278472)) (node (lf 8389140541) (lf 1080973869248479284) (lf 8389140541) (lf 8389140541)) (node (lf 7852630117) (lf 909820589593149482) (lf 7852630117) (lf 7852630117)) (node (lf 3195139) (lf 7305712375291212873748) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 8560136017098110894116) (lf 7158066364012550996100)) (node (lf 1466531) (lf 1008885487811166224) (lf 1466531) (lf 1466531)) (node (lf 99740291179273090748661770) (lf 963880277192015936) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957302051044) (lf 6789032397843495747592) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 9597722763) (lf 3441009) (lf 7453367404769078444074) (lf 9597722763)) (node (lf 11142112669538808283150) (lf 83568521379864) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102158438020456222074355730) (lf 1008919572671742028) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727329169461) (lf 8707908112678497615880) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7748434236364146507923) (lf 109964249595956) (lf 127555697705016) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 7600959373956556062766) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305051) (lf 882810539720867852) (lf 15101305051) (lf 15101305051)) (node (lf 68727329366077) (lf 7305793435686459179020) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12684845205) (lf 119859854393428) (lf 129755928952906) (lf 12684845205)) (node (lf 1597507) (lf 119852807913524) (lf 1597507) (lf 1597507)) (node (lf 9003074085041038983332) (lf 945860937456959544) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3457297) (lf 8707709960891962720276) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000375941) (lf 3408207) (lf 8560199067492894195748) (lf 10000375941)) (node (lf 15503646887) (lf 927820696397660176) (lf 15503646887) (lf 15503646887)) (node (lf 59929625468997) (lf 1117005965339246656) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194319) (lf 6567779555349635563528) (lf 16175194319) (lf 16175194319))) (node (node (lf 79174300680324) (lf 3506553) (lf 8707691962986127622194) (lf 79174300680324)) (node (lf 32439284441139) (lf 963853888912982040) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045589) (lf 123153624596556) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986667575) (lf 6272631652368769122316) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838675991) (lf 107214866579514) (lf 8560181066288524214332) (lf 5838675991)) (node (lf 16711622839) (lf 1008901982364893230) (lf 16711622839) (lf 16711622839)) (node (lf 17248821469) (lf 860285395295158292) (lf 17248821469) (lf 17248821469)) (node (lf 909407) (lf 9002956940865608237068) (lf 909407) (lf 909407))) (node (node (lf 990879889287708812) (lf 1117015865977405536) (lf 134155988795496) (lf 990879889287708812)) (node (lf 125907571875973) (lf 900819985864589366) (lf 125907571875973) (lf 125907571875973)) (node (lf 15503777959) (lf 909834883244310596) (lf 15503777959) (lf 15503777959)) (node (lf 3522847) (lf 8560235087493820203028) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355835527) (lf 3473751) (lf 7231889380094826070054) (lf 13355835527)) (node (lf 1908921) (lf 783709902341521432) (lf 1908921) (lf 1908921)) (node (lf 16040714439) (lf 131949717749824) (lf 16040714439) (lf 16040714439)) (node (lf 16175194349) (lf 8560054936911655288840) (lf 16175194349) (lf 16175194349))) (node (node (lf 7600842263877932630150) (lf 3506559) (lf 127555295051826) (lf 7600842263877932630150)) (node (lf 64325255864371) (lf 8265123213309972791320) (lf 64325255864371) (lf 64325255864371)) (node (lf 1794139) (lf 119855089664084) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259417144) (lf 91268860657676) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 84626873552489231146975240) (lf 109956263641155) (lf 8707755023276515573828) (lf 84626873552489231146975240)) (node (lf 102816351084699) (lf 109955995140148) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 882810541331480612) (lf 1876131) (lf 1876131)) (node (lf 8658067577) (lf 7453223277486374420500) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319067) (lf 8855121781696298680336) (lf 1319067) (lf 1319067)) (node (lf 113812943986823) (lf 9150512902146787754038) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638257865) (lf 13557555274) (lf 15638257865) (lf 15638257865)) (node (lf 3506479) (lf 8707610890496253411364) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 6936804524210208047140) (lf 1204357)) (node (lf 1319057) (lf 8264961079325340647440) (lf 1319057) (lf 1319057)) (node (lf 128106595147913) (lf 102262903504954) (lf 128106595147913) (lf 128106595147913)) (node (lf 15772246187) (lf 15839518828) (lf 15772246187) (lf 15772246187))) (node (node (lf 110511187370117) (lf 3195235) (lf 6936804527508742930474) (lf 110511187370117)) (node (lf 7315365931) (lf 7600878297068635340824) (lf 7315365931) (lf 7315365931)) (node (lf 50033618231379) (lf 8265105225299742343240) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662515) (lf 8707745983091911983112) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570207763) (lf 95668450983982) (lf 8560172056890246201400) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 9150404811357684154414) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555817037) (lf 891817738707189768) (lf 53332555817037) (lf 53332555817037)) (node (lf 8255332411) (lf 101164465455116) (lf 8255332411) (lf 8255332411))) (node (node (lf 6107127827) (lf 123156241842252) (lf 8707773038774536716358) (lf 6107127827)) (node (lf 532543) (lf 5637767220) (lf 532543) (lf 532543)) (node (lf 7852564517) (lf 1044940128319766570) (lf 7852564517) (lf 7852564517)) (node (lf 3285391) (lf 9002812830075578630164) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 3424585) (lf 7453367401470543560740) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 900799095949033488) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 120410416439435) (lf 1117002666804314176) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906717924) (lf 7453115184498247565320) (lf 15906717924) (lf 15906717924))) (node (node (lf 11476787339) (lf 3539313) (lf 8560181056392919564330) (lf 11476787339)) (node (lf 11745452199) (lf 1080947480969347096) (lf 11745452199) (lf 11745452199)) (node (lf 981902380672499858) (lf 123151745450060) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136355885498596) (lf 6272559594774731063308) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 46732801155093) (lf 10939760692) (lf 9003002001051137835064) (lf 46732801155093)) (node (lf 35737953558581) (lf 900815591307804718) (lf 35737953558581) (lf 35737953558581)) (node (lf 778327) (lf 1004413776973873164) (lf 778327) (lf 778327)) (node (lf 114852675792889672121417788) (lf 8560172032700990390284) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14832607387) (lf 131952334995540) (lf 9003074068540780544074) (lf 14832607387)) (node (lf 680003) (lf 8322187316) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 1044940129259290680) (lf 7047274535) (lf 7047274535)) (node (lf 3178773) (lf 107762072190996) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221666949) (lf 3539279) (lf 9002956954059747770404) (lf 13221666949)) (node (lf 11208532105) (lf 79173159387152) (lf 11208532105) (lf 11208532105)) (node (lf 12249124504285601153092) (lf 123151745450048) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040911055) (lf 7305649318299359805448) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154255887) (lf 3375485) (lf 103366038880306) (lf 3154255887)) (node (lf 92487031319405306755432466) (lf 1116976278525280280) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1761367) (lf 1008919572671791182) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 7231862344203410636812) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282175639) (lf 109964249595968) (lf 8707773033276978577468) (lf 12282175639)) (node (lf 1531963) (lf 900819985864507444) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 882786897200971796) (lf 942181) (lf 942181)) (node (lf 2105583) (lf 134149814779916) (lf 2105583) (lf 2105583))) (node (node (lf 990895282853150860) (lf 6420151563962208682000) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1026930679425286276) (lf 1008906378532094006) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243913) (lf 13154115652) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309861) (lf 129752305074196) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7305658333200028598407) (lf 3440987) (lf 6936804525309719674918) (lf 7305658333200028598407)) (node (lf 1400875) (lf 783709903683698712) (lf 1400875) (lf 1400875)) (node (lf 16174932169) (lf 963880277192048712) (lf 16174932169) (lf 16174932169)) (node (lf 16175177961) (lf 9002812823478508863496) (lf 16175177961) (lf 16175177961))) (node (node (lf 1224988445433233416) (lf 107212047908880) (lf 8707908135768241799218) (lf 1224988445433233416)) (node (lf 29140480991253) (lf 9150593950447406153752) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608357357961242) (lf 131949717749844) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775456441) (lf 7231889365801174908940) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10330428900450345598984) (lf 109964249694280) (lf 8707773037675025088580) (lf 10330428900450345598984)) (node (lf 9224227824150620029082) (lf 117653516058676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892515) (lf 11006631972) (lf 1892515) (lf 1892515)) (node (lf 8658034801) (lf 8560027921910960783380) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269911) (lf 7379481334988652527632) (lf 1269911) (lf 1269911)) (node (lf 118211393151111) (lf 9150593966940080570422) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905372803273) (lf 1044946177043005514) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309875) (lf 7305676355290286866468) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 8560118002699601379364) (lf 1204359)) (node (lf 15100813457) (lf 8264979093723850162192) (lf 15100813457) (lf 15100813457)) (node (lf 15638012041) (lf 1080966172667183162) (lf 15638012041) (lf 15638012041)) (node (lf 62129722712141) (lf 1062970465587028060) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13490069641) (lf 3178857) (lf 9002839863767970807850) (lf 13490069641)) (node (lf 7315169293) (lf 9150404799263056248856) (lf 7315169293) (lf 7315169293)) (node (lf 63227623530515) (lf 8855446071655795523656) (lf 63227623530515) (lf 63227623530515)) (node (lf 16846315699) (lf 9002902895471056437256) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 1080959579020197934) (lf 8560181064089500958776) (lf 10403094675)) (node (lf 101717107957911) (lf 95662612414510) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605901) (lf 9127583752) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846250203) (lf 9002839847275296391180) (lf 16846250203) (lf 16846250203))) (node (node (lf 1532059) (lf 13087244364) (lf 129755660517446) (lf 1532059)) (node (lf 1564859) (lf 131948912148532) (lf 1564859) (lf 1564859)) (node (lf 15638241477) (lf 882810542271004722) (lf 15638241477) (lf 15638241477)) (node (lf 3350935) (lf 101165002326036) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3260747) (lf 8707745998485074772004) (lf 4630618117)) (node (lf 56628540137479) (lf 927820693310636048) (lf 56628540137479) (lf 56628540137479)) (node (lf 1053955576127045770) (lf 117653516156992) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211047) (lf 6051198663690790535176) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624500363) (lf 3309941) (lf 8707854088174666743850) (lf 13624500363)) (node (lf 16040452239) (lf 7600959361861928157208) (lf 16040452239) (lf 16040452239)) (node (lf 51132995625029) (lf 981902372551442508) (lf 51132995625029) (lf 51132995625029)) (node (lf 16645005540) (lf 7453151215494289850380) (lf 16645005540) (lf 16645005540))) (node (node (lf 10182981059645284720644) (lf 107214598209590) (lf 7305793462074738245692) (lf 10182981059645284720644)) (node (lf 66524816023607) (lf 95665833738286) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827031) (lf 14966423564) (lf 1827031) (lf 1827031)) (node (lf 1056887) (lf 8560181039900245147660) (lf 1056887) (lf 1056887))) (node (node (lf 12684894349) (lf 981902379597906006) (lf 134154512400466) (lf 12684894349)) (node (lf 1728707) (lf 117656066375732) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 909830485197799484) (lf 16040927463) (lf 16040927463)) (node (lf 3424537) (lf 9002893894868871446548) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617319431) (lf 3277139) (lf 134151425392676) (lf 2617319431)) (node (lf 12416508041) (lf 9150566924451595370512) (lf 12416508041) (lf 12416508041)) (node (lf 1695823) (lf 1008923970718318656) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 8707601867903835865096) (lf 1974385) (lf 1974385))) (node (node (lf 9731956875) (lf 3473789) (lf 8707746006181656166450) (lf 9731956875)) (node (lf 837769598262853778) (lf 927825094444171288) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135804116164807) (lf 8265105228598277226574) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 8117306059743079727116) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 113262784528448) (lf 127555966140476) (lf 12282159239)) (node (lf 94905178124558541550665770) (lf 1080963973643681844) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 876579) (lf 990896931314827284) (lf 876579) (lf 876579)) (node (lf 2056415) (lf 9003074034455920082956) (lf 2056415) (lf 2056415))) (node (node (lf 778273) (lf 684626312492679184) (lf 778273) (lf 778273)) (node (lf 47834057990151) (lf 900819986133090358) (lf 47834057990151) (lf 47834057990151)) (node (lf 108807751488355205487820872) (lf 1062957277017636932) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3309863) (lf 8707908119275567382548) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13745036271621) (lf 3244381) (lf 103365233573926) (lf 13745036271621)) (node (lf 129205167055019) (lf 819738698689445912) (lf 129205167055019) (lf 129205167055019)) (node (lf 16174932113) (lf 1117002666804346952) (lf 16174932113) (lf 16174932113)) (node (lf 1974509) (lf 101164197019656) (lf 1974509) (lf 1974509))) (node (node (lf 9731956877) (lf 1116999919636250640) (lf 7453331383668640809016) (lf 9731956877)) (node (lf 33538930286613) (lf 1116976278794076184) (lf 33538930286613) (lf 33538930286613)) (node (lf 138003542139083) (lf 1008926171620704346) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956185273) (lf 8560054939110678544396) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 101715094462601) (lf 1080973869248479267) (lf 8707809066472044118084) (lf 101715094462601)) (node (lf 35738222026805) (lf 136347495432244) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990851) (lf 1098983323445657636) (lf 1990851) (lf 1990851)) (node (lf 8657969217) (lf 7231871355800711905300) (lf 8657969217) (lf 8657969217))) (node (node (lf 1237135) (lf 8264925050528321617936) (lf 1237135) (lf 1237135)) (node (lf 8486466154191170060422) (lf 900822184887844922) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052579048063176) (lf 14094426194) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3424567) (lf 8560054952304818077732) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 7231925407792333471780) (lf 155653)) (node (lf 2214797329) (lf 79169937899536) (lf 2214797329) (lf 2214797329)) (node (lf 57729259986953) (lf 102262903406650) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846266603) (lf 14765514844) (lf 16846266603) (lf 16846266603))) (node (node (lf 9740205138888510980100) (lf 3408225) (lf 108862791794726) (lf 9740205138888510980100)) (node (lf 1053937981793255562) (lf 1008889885857579032) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131956429406408) (lf 963880277192114248) (lf 131956429406408) (lf 131956429406408)) (node (lf 7852679251) (lf 7305757404690416893960) (lf 7852679251) (lf 7852679251))) (node (node (lf 10805715081) (lf 1008913529116033048) (lf 8707709980683172020280) (lf 10805715081)) (node (lf 33538661720085) (lf 927837185984856110) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956933029675210) (lf 1564767) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410315186360) (lf 97865930522636) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 720660063086346376) (lf 109959484866595) (lf 134153572876356) (lf 720660063086346376)) (node (lf 8389107771) (lf 963880277192015924) (lf 8389107771) (lf 8389107771)) (node (lf 7852597349) (lf 882810541734133802) (lf 7852597349) (lf 7852597349)) (node (lf 141303889133792) (lf 6789203541226405904404) (lf 141303889133792) (lf 141303889133792)))) (node (node (node (lf 1597579) (lf 3293509) (lf 7453331372673524531236) (lf 1597579)) (node (lf 1351843) (lf 79170474868752) (lf 1351843) (lf 1351843)) (node (lf 50033081278475) (lf 109956263641152) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584194637) (lf 5460866824533992112136) (lf 7584194637) (lf 7584194637))) (node (node (lf 5033271307) (lf 3285391) (lf 8707709972986590625834) (lf 5033271307)) (node (lf 1351139265865924620) (lf 900803493190172696) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 102157552558725185994768402) (lf 1117002667073142856) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727597867093) (lf 129751499767816) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013756563) (lf 13086752820) (lf 115461069619256) (lf 12013756563)) (node (lf 135801968320663) (lf 1116988373153087534) (lf 135801968320663) (lf 135801968320663)) (node (lf 105181121531399715726983244) (lf 1062924286098661384) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 68727732084829) (lf 8560136003903971360780) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14698111115) (lf 1117005970372755534) (lf 115462277578826) (lf 14698111115)) (node (lf 96718788228421268288241696) (lf 1080977167783411764) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547845) (lf 1062954527366152242) (lf 16443547845) (lf 16443547845)) (node (lf 3375377) (lf 7231970434992514236436) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10000343173) (lf 3490125) (lf 9002902910864219226148) (lf 10000343173)) (node (lf 11745419399) (lf 79173159321616) (lf 11745419399) (lf 11745419399)) (node (lf 59929625469003) (lf 8322121792) (lf 59929625469003) (lf 59929625469003)) (node (lf 7449731119) (lf 8707529810309797806088) (lf 7449731119) (lf 7449731119))) (node (node (lf 5167521805) (lf 3424633) (lf 101167015591986) (lf 5167521805)) (node (lf 1974417) (lf 900803496679899160) (lf 1974417) (lf 1974417)) (node (lf 64327135158293) (lf 119855089664076) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147447) (lf 8707529812508821061644) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677910035) (lf 102265520652346) (lf 8707746011679214305340) (lf 1677910035)) (node (lf 66524816023577) (lf 1080959575597416494) (lf 66524816023577) (lf 66524816023577)) (node (lf 12987084341976450695200) (lf 1098983321835044876) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007711) (lf 9002920912068589207564) (lf 1007711) (lf 1007711))) (node (node (lf 14832607381) (lf 1080983770423492698) (lf 129757136912476) (lf 14832607381)) (node (lf 97926681079912863791333380) (lf 1117024657037197364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 891820491177246788) (lf 16040911015) (lf 16040911015)) (node (lf 3440927) (lf 8707773011286746021908) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208302727) (lf 3359063) (lf 9003056033251550101540) (lf 11208302727)) (node (lf 12416491657) (lf 9150666003643397701648) (lf 12416491657) (lf 12416491657)) (node (lf 13893198023) (lf 1117015860944044096) (lf 13893198023) (lf 13893198023)) (node (lf 1657395039200723052) (lf 7231889363602151653384) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11745222791) (lf 3408255) (lf 9002920932959310135346) (lf 11745222791)) (node (lf 33538930286643) (lf 83571205898264) (lf 33538930286643) (lf 33538930286643)) (node (lf 1108007568553951382) (lf 1080981565829988436) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13872528070710259515496) (lf 6789149493632830849036) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13745439023113) (lf 10939760704) (lf 9003074060844199149628) (lf 13745439023113)) (node (lf 138001394393267) (lf 102260219002932) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925349) (lf 1098983322371915796) (lf 1925349) (lf 1925349)) (node (lf 1958079) (lf 6936714443421567451156) (lf 1958079) (lf 1958079))) (node (node (lf 516111) (lf 7895891089861657165840) (lf 516111) (lf 516111)) (node (lf 98531217821735768159698950) (lf 100061195894838) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196226605860028488) (lf 13288333382) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3457325) (lf 7305658340891777351716) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 8560090981101837107236) (lf 77978150488493595035746308)) (node (lf 6509830161) (lf 1116971880478572560) (lf 6509830161) (lf 6509830161)) (node (lf 13490512069) (lf 900822188377571386) (lf 13490512069) (lf 13490512069)) (node (lf 16040943787) (lf 15570108511) (lf 16040943787) (lf 16040943787))) (node (node (lf 110511187370119) (lf 3514795) (lf 134151559610406) (lf 110511187370119)) (node (lf 2885984269) (lf 819738699360550936) (lf 2885984269) (lf 2885984269)) (node (lf 1080987069697294480) (lf 1117002666804412488) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16577896691) (lf 9002857859474782650376) (lf 16577896691) (lf 16577896691))) (node (node (lf 1543675923) (lf 107214061174830) (lf 7748515317645549535288) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 1116988373152989230) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956382669815962) (lf 860280996443275272) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615723) (lf 7231952416195958210572) (lf 8389615723) (lf 8389615723))) (node (node (lf 828750302635262088) (lf 13086916684) (lf 8707908145663846449220) (lf 828750302635262088)) (node (lf 8389107765) (lf 1117002666804314164) (lf 8389107765) (lf 8389107765)) (node (lf 7315693637) (lf 945860936517435434) (lf 7315693637) (lf 7315693637)) (node (lf 3219847) (lf 97866467393556) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 3227975) (lf 8707709969688055742500) (lf 1089541)) (node (lf 1351717) (lf 1116971880478670864) (lf 1351717) (lf 1351717)) (node (lf 99740291233316286277107722) (lf 981894675969933376) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 131957302051044) (lf 6936606350433440595976) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10403029131) (lf 3457393) (lf 8560172049193664806954) (lf 10403029131)) (node (lf 11142328850567594852390) (lf 963853888912883736) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 120410953375891) (lf 1117005965339246668) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434528969722038816768052) (lf 9003056017858387312648) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1220629) (lf 13086851124) (lf 129754720993336) (lf 1220629)) (node (lf 9076653869361651826838) (lf 900815588623450158) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15034196186) (lf 882782499154460684) (lf 15034196186) (lf 15034196186)) (node (lf 114852675792889672658419804) (lf 7453367388276404027404) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14832328853) (lf 123151745450019) (lf 134153975529546) (lf 14832328853)) (node (lf 565315) (lf 123151745450036) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 12819300408) (lf 1892455) (lf 1892455)) (node (lf 3490065) (lf 9002857866071852417044) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074117765) (lf 3440975) (lf 8707773020082839044132) (lf 11074117765)) (node (lf 127005875364007) (lf 1008885487811330064) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132458639373) (lf 113258019799104) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194287) (lf 6789140484234552836104) (lf 16175194287) (lf 16175194287))) (node (node (lf 1171471) (lf 3539321) (lf 9002839868166017318962) (lf 1171471)) (node (lf 63225610018867) (lf 981868287690899480) (lf 63225610018867) (lf 63225610018867)) (node (lf 64327135043605) (lf 1117024657037197388) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130803) (lf 6567779557548658819084) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838921751) (lf 107214866645050) (lf 7748542341442337062972) (lf 5838921751)) (node (lf 136901614297241) (lf 1116988373421981742) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101304993) (lf 860288693830090772) (lf 15101304993) (lf 15101304993)) (node (lf 115457138689183988937637950) (lf 120955675049996) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 990895282853200020) (lf 123158389555296) (lf 134156257230956) (lf 990895282853200020)) (node (lf 125357748953282) (lf 100060658925622) (lf 125357748953282) (lf 125357748953282)) (node (lf 9076870068535266164902) (lf 1004413780731969604) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178789) (lf 9002956945263654748180) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208417415) (lf 3490135) (lf 93469628776486) (lf 11208417415)) (node (lf 1908873) (lf 7379481339386699038744) (lf 1908873) (lf 1908873)) (node (lf 13893165199) (lf 136347764326464) (lf 13893165199) (lf 13893165199)) (node (lf 16175194349) (lf 8707628889501600137224) (lf 16175194349) (lf 16175194349))) (node (node (lf 1187857) (lf 3539327) (lf 129754318340146) (lf 1187857)) (node (lf 33538661834789) (lf 8855419023669752184856) (lf 33538661834789) (lf 33538661834789)) (node (lf 51133398278219) (lf 1080987063388209236) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710125199416) (lf 8707610877302113878028) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10330320810210796666888) (lf 109964249628744) (lf 9002902928456405270596) (lf 10330320810210796666888)) (node (lf 138001260109995) (lf 5100798004) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 882795693293994020) (lf 1925351) (lf 1925351)) (node (lf 8658067569) (lf 7748371182666264117268) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319063) (lf 9150269686876188377104) (lf 1319063) (lf 1319063)) (node (lf 127008023060679) (lf 1008906378532257846) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803301) (lf 13556768842) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522863) (lf 6789167521225479897124) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 7231952429390097743908) (lf 1335429)) (node (lf 1843361) (lf 9150404794865009737744) (lf 1843361) (lf 1843361)) (node (lf 15638012101) (lf 8265069188806141919290) (lf 15638012101) (lf 15638012101)) (node (lf 9224444023324234301610) (lf 16375513151) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13490004101) (lf 3260771) (lf 7231952432688632627242) (lf 13490004101)) (node (lf 7315218445) (lf 819738700702728216) (lf 7315218445) (lf 7315218445)) (node (lf 63227757764691) (lf 963880279742267464) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577880275) (lf 9002893888271801679880) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570453523) (lf 95668451049518) (lf 8707746009480191049784) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 819750798014988334) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057755) (lf 909832137216704520) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255135803) (lf 8117396131735627300876) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107389979) (lf 123158389325900) (lf 115462009143366) (lf 6107389979)) (node (lf 516155) (lf 117653516156980) (lf 516155) (lf 516155)) (node (lf 6778560549) (lf 1062954526829281322) (lf 6778560549) (lf 6778560549)) (node (lf 3293443) (lf 6936804515414115024916) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 107763145932836) (lf 4630585349)) (node (lf 15369281669) (lf 8265042144118633463824) (lf 15369281669) (lf 15369281669)) (node (lf 129206509461643) (lf 109959484866624) (lf 129206509461643) (lf 129206509461643)) (node (lf 16108069092) (lf 76974940848136) (lf 16108069092) (lf 16108069092))) (node (node (lf 13624270987) (lf 3424627) (lf 8707755008982864412714) (lf 13624270987)) (node (lf 11745452175) (lf 1116976278525181976) (lf 11745452175) (lf 11745452175)) (node (lf 1089988771729391762) (lf 131948912214092) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16645005554) (lf 6567707499954620760076) (lf 16645005554) (lf 16645005554))) (node (node (lf 10182836929063844724740) (lf 13087244340) (lf 8707908139066776682552) (lf 10182836929063844724740)) (node (lf 31339772813337) (lf 95663149383726) (lf 31339772813337) (lf 31339772813337)) (node (lf 778319) (lf 945860934504169484) (lf 778319) (lf 778319)) (node (lf 114852565098911132447113276) (lf 8707745985290935238668) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10805747853) (lf 131954482479188) (lf 120960372670546) (lf 10805747853)) (node (lf 1614019) (lf 1008923970718318644) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 1098983324787834936) (lf 7449927719) (lf 7449927719)) (node (lf 3277077) (lf 8117450179329202356244) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221798021) (lf 3162451) (lf 120957285662756) (lf 13221798021)) (node (lf 1515687) (lf 8265105194513416765456) (lf 1515687) (lf 1515687)) (node (lf 12249124496039062568972) (lf 131948912214080) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040911023) (lf 90169080578056) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301739535) (lf 3391869) (lf 8117414167024857743410) (lf 5301739535)) (node (lf 92487031319406406267060242) (lf 83571205832728) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 12618104422856248672278) (lf 1080977167783460942) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880279) (lf 7305649320498383061004) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429659287) (lf 5100797987) (lf 9002920938456868274236) (lf 14429659287)) (node (lf 33539064487979) (lf 100060658843700) (lf 33539064487979) (lf 33539064487979)) (node (lf 876647) (lf 945860935041040404) (lf 876647) (lf 876647)) (node (lf 2105535) (lf 8707854071681992327180) (lf 2105535) (lf 2105535))) (node (node (lf 270363) (lf 684626311687372816) (lf 270363) (lf 270363)) (node (lf 125357547602052) (lf 1080963973643763766) (lf 125357547602052) (lf 125357547602052)) (node (lf 66528037642341) (lf 990899676537126980) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326245) (lf 134150351650836) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 3490139) (lf 101166210285606) (lf 1122313)) (node (lf 3959808043) (lf 8264925054926368129048) (lf 3959808043) (lf 3959808043)) (node (lf 13893181585) (lf 981894675969966152) (lf 13893181585) (lf 13893181585)) (node (lf 16175177961) (lf 6936804508817045258248) (lf 16175177961) (lf 16175177961))) (node (node (lf 1224996691971784716) (lf 900827137522073616) (lf 9003056040948131495986) (lf 1224996691971784716)) (node (lf 64324987412517) (lf 1008889887736987672) (lf 64324987412517) (lf 64324987412517)) (node (lf 104576584825608357357895706) (lf 8265123247394833252438) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956283625) (lf 7305676342096147333132) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10330428900450345582600) (lf 963880284506996808) (lf 115461874925636) (lf 10330428900450345582600)) (node (lf 9224227824150619963546) (lf 119852807749684) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990891) (lf 990882084351082532) (lf 1990891) (lf 1990891)) (node (lf 8658034785) (lf 8707601874500905631764) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269903) (lf 783705505100316688) (lf 1269903) (lf 1269903)) (node (lf 8486466157489772093634) (lf 1008906380411404342) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16712081641) (lf 1062960575552520266) (lf 16712081641) (lf 16712081641)) (node (lf 3326259) (lf 7453250307880231714852) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 8707691955289546227748) (lf 1335431)) (node (lf 303139) (lf 837748703850086416) (lf 303139) (lf 303139)) (node (lf 1044945627757707400) (lf 9150566947541339553850) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584194667) (lf 1062977068226936936) (lf 7584194667) (lf 7584194667))) (node (node (lf 13490135177) (lf 3211625) (lf 7231970447087142141994) (lf 13490135177)) (node (lf 7315365901) (lf 819738703387082776) (lf 7315365901) (lf 7315365901)) (node (lf 50033618214931) (lf 9150593976835685220424) (lf 50033618214931) (lf 50033618214931)) (node (lf 16309182643) (lf 111059801817096) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 1116999921649516590) (lf 8707755016679445807160) (lf 12013707411)) (node (lf 135802102669491) (lf 927837185984954414) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555767885) (lf 990866691188293640) (lf 53332555767885) (lf 53332555767885)) (node (lf 16846250171) (lf 7231970430594467725324) (lf 16846250171) (lf 16846250171))) (node (node (lf 1794203) (lf 113262784577614) (lf 134153707094086) (lf 1794203)) (node (lf 1564855) (lf 136347495530548) (lf 1564855) (lf 1564855)) (node (lf 15638241445) (lf 909824987639660594) (lf 15638241445) (lf 15638241445)) (node (lf 3178761) (lf 8117396136133673811988) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483200005) (lf 3293515) (lf 9002893903664964468772) (lf 2483200005)) (node (lf 10847144912193109418018) (lf 79170474967056) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1053962173196812426) (lf 119852807848000) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211023) (lf 6567707497755597504520) (lf 7584211023) (lf 7584211023))) (node (node (lf 7453250302387237781643) (lf 3342709) (lf 9003001993354556440618) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 900803493995544600) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045651) (lf 1008923970718318668) (lf 64327672045651) (lf 64327672045651)) (node (lf 2023543) (lf 7748299120674179547148) (lf 2023543) (lf 2023543))) (node (node (lf 10268876947) (lf 981891933365026870) (lf 7453367414664683094076) (lf 10268876947)) (node (lf 66524279136281) (lf 927837186387722286) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827023) (lf 990868890211549196) (lf 1827023) (lf 1827023)) (node (lf 1056879) (lf 8707754992490189996044) (lf 1056879) (lf 1056879))) (node (node (lf 14832377997) (lf 1008923977362178134) (lf 9003002015344788996178) (lf 14832377997)) (node (lf 1613893) (lf 1008926169741606964) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 945859282216828988) (lf 16577798375) (lf 16577798375)) (node (lf 3473689) (lf 108861583835156) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4764803079) (lf 3342675) (lf 8560280132286187012132) (lf 4764803079)) (node (lf 15637733513) (lf 981863891926204432) (lf 15637733513) (lf 15637733513)) (node (lf 61028197556295) (lf 1117010363385823296) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856946281) (lf 9002749773083725561864) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731956871) (lf 3506557) (lf 9002893911361545863218) (lf 9731956871)) (node (lf 1089973376620322978) (lf 981868287690965016) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 118211661586583) (lf 8265123242996786741326) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 8560027917512914272268) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642887) (lf 13086916672) (lf 129754989428796) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 1116992771199516724) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942147) (lf 990873288258060308) (lf 942147) (lf 942147)) (node (lf 2056383) (lf 6125057704176870785044) (lf 2056383) (lf 2056383))) (node (node (lf 221207) (lf 7379382255796850196496) (lf 221207) (lf 221207)) (node (lf 98531217821735768226848834) (lf 8265042165009354391606) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282196226605860044900) (lf 1062957271447494724) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326247) (lf 9003056024455457079316) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40133315338245) (lf 3277149) (lf 8707709970787567370278) (lf 40133315338245)) (node (lf 129204361715851) (lf 83567179104280) (lf 129204361715851) (lf 129204361715851)) (node (lf 16175079625) (lf 109959484899400) (lf 16175079625) (lf 16175079625)) (node (lf 17248952553) (lf 8560117987306438590472) (lf 17248952553) (lf 17248952553))) (node (node (lf 1187983) (lf 107212048400400) (lf 7748479288848530505784) (lf 1187983)) (node (lf 64325524332597) (lf 819750793317351470) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510733373595) (lf 9150666047623862812768) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410315284712) (lf 8707628891700623392780) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88520954912905) (lf 1080973872671359048) (lf 9002956971651933814852) (lf 88520954912905)) (node (lf 4362575931) (lf 8322023476) (lf 4362575931) (lf 4362575931)) (node (lf 1990819) (lf 12819152934) (lf 1990819) (lf 1990819)) (node (lf 8657838145) (lf 91269397528596) (lf 8657838145) (lf 8657838145))) (node (node (lf 1564823) (lf 783705508321542160) (lf 1564823) (lf 1564823)) (node (lf 8486466157489704943750) (lf 102259682181178) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 14093639762) (lf 7315742795) (lf 7315742795)) (node (lf 3506487) (lf 8707628904894762926116) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 286725) (lf 3440955) (lf 7305712384087305895972) (lf 286725)) (node (lf 4362346521) (lf 79170474770448) (lf 4362346521) (lf 4362346521)) (node (lf 57729259970569) (lf 900822185156345914) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 14764728412) (lf 15906726091) (lf 15906726091))) (node (node (lf 9740205143286557491204) (lf 3440993) (lf 115459861659686) (lf 9740205143286557491204)) (node (lf 1053944578863022218) (lf 1080947480969248792) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 123159128375440) (lf 981894675970031688) (lf 123159128375440) (lf 123159128375440)) (node (lf 7852679219) (lf 103363220307976) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187977) (lf 107212585271320) (lf 9002857885863061717048) (lf 1187977)) (node (lf 64325524299813) (lf 95663149187118) (lf 64325524299813) (lf 64325524299813)) (node (lf 8191345281055680184474) (lf 630578720997998600) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058410180968632) (lf 8560090967907697573900) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 828750302635278484) (lf 109959484866627) (lf 8560280149878373056580) (lf 828750302635278484)) (node (lf 4362575925) (lf 981894675969933364) (lf 4362575925) (lf 4362575925)) (node (lf 7047258181) (lf 891817740988891178) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 6936777493816350752788) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335443) (lf 3342661) (lf 103365099356196) (lf 1335443)) (node (lf 1368227) (lf 963849490866372624) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385855918146) (lf 927851479636181056) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8389501005) (lf 6051162634893771505672) (lf 8389501005) (lf 8389501005))) (node (node (lf 5033385995) (lf 3375473) (lf 9002857878166480322602) (lf 5033385995)) (node (lf 1351139265865875468) (lf 83567984508952) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 102158438002440724053245970) (lf 113255335444556) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867061) (lf 134149546344456) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161240211) (lf 109955995041827) (lf 9002956965054864048184) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 95665833639982) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12839366271999406669900) (lf 860268902083624972) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 70926889558125) (lf 8707709956493916209164) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14698373275) (lf 113262784905294) (lf 120959835799626) (lf 14698373275)) (node (lf 11806492703664705601568) (lf 1117005965339246644) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443547813) (lf 882810542673657912) (lf 16443547813) (lf 16443547813)) (node (lf 3408145) (lf 7453331363877431509012) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074084997) (lf 3539277) (lf 111061680865316) (lf 11074084997)) (node (lf 15503581351) (lf 8043708236831480463376) (lf 15503581351) (lf 15503581351)) (node (lf 51132458688525) (lf 113255335444544) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194347) (lf 9002677715489687502856) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731940491) (lf 3449251) (lf 8117396152626348228658) (lf 9731940491)) (node (lf 16107552912) (lf 927825091357147160) (lf 16107552912) (lf 16107552912)) (node (lf 64327672045637) (lf 1080987063388209228) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986896983) (lf 9002677717688710758412) (lf 7986896983) (lf 7986896983))) (node (node (lf 1677910023) (lf 107214866481210) (lf 9002893916859104002108) (lf 1677910023)) (node (lf 11511308769138242404404) (lf 1116988373153251374) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 12987084341976450695200) (lf 860277698713649172) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 974959) (lf 115458116829196) (lf 974959) (lf 974959))) (node (node (lf 14832607373) (lf 1117012567442522202) (lf 134155183489116) (lf 14832607373)) (node (lf 97926681115941660810297348) (lf 131949717749812) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781959) (lf 891820484734795844) (lf 16577781959) (lf 16577781959)) (node (lf 3473695) (lf 115458653700116) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355786375) (lf 3408215) (lf 9003074047650059616292) (lf 13355786375)) (node (lf 15637880997) (lf 1116971880747565072) (lf 15637880997) (lf 15637880997)) (node (lf 16040714443) (lf 123153624596544) (lf 16040714443) (lf 16040714443)) (node (lf 1657395039200723048) (lf 7305676339897124077576) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13892706439) (lf 3441023) (lf 115460666966066) (lf 13892706439)) (node (lf 31339638579237) (lf 8855401009271242670104) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108007568553853078) (lf 1008926169741606996) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13872528070710259515448) (lf 6936723446222775697420) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 31337759301653) (lf 13087244352) (lf 108864805060676) (lf 31337759301653)) (node (lf 103916399583387) (lf 1008908577555300404) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990885) (lf 860285396368900132) (lf 1990885) (lf 1990885)) (node (lf 9445859000902036996286) (lf 7231862348601457147924) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 778255) (lf 8043465042451602014224) (lf 778255) (lf 778255)) (node (lf 118211393167559) (lf 1008906378532192310) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803303) (lf 1044943978019749958) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359023) (lf 91270471270436) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 8707664933691781955620) (lf 1106053)) (node (lf 6510092321) (lf 79173159125008) (lf 6510092321) (lf 6510092321)) (node (lf 15638012103) (lf 102260219150394) (lf 15638012103) (lf 15638012103)) (node (lf 16846250187) (lf 15839256684) (lf 16846250187) (lf 16846250187))) (node (node (lf 13490004103) (lf 3539297) (lf 9003074048749571244070) (lf 13490004103)) (node (lf 7315218469) (lf 7379517368183718068248) (lf 7315218469) (lf 7315218469)) (node (lf 131956429357200) (lf 109959484964936) (lf 131956429357200) (lf 131956429357200)) (node (lf 16846332147) (lf 107761266884616) (lf 16846332147) (lf 16846332147))) (node (node (lf 1812111379) (lf 900815593925050414) (lf 107764488110136) (lf 1812111379)) (node (lf 1499191) (lf 95665833541678) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 860288693024784392) (lf 1810525) (lf 1810525)) (node (lf 8389615707) (lf 7305739392490930634764) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269787) (lf 117660831105100) (lf 9003056050843736145988) (lf 1269787)) (node (lf 1548474) (lf 109959484866612) (lf 1548474) (lf 1548474)) (node (lf 7315693605) (lf 12819185706) (lf 7315693605) (lf 7315693605)) (node (lf 3227907) (lf 8560090972305744085012) (lf 3227907) (lf 3227907)))) (node (node (node (lf 872488965) (lf 3293511) (lf 9002857874867945439268) (lf 872488965)) (node (lf 3557072901) (lf 79173159223312) (lf 3557072901) (lf 3557072901)) (node (lf 99740291233317385788735498) (lf 1008916274136809536) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957302051044) (lf 7231754255613330292744) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 11476770955) (lf 3482023) (lf 8707746001783609655338) (lf 11476770955)) (node (lf 11142328850567594852366) (lf 981868287690801176) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 133605361344659) (lf 117653516222540) (lf 133605361344659) (lf 133605361344659)) (node (lf 112434676543674628493180980) (lf 6051198665889813790732) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 29138736029715) (lf 13086916660) (lf 134152767569976) (lf 29138736029715)) (node (lf 9076653868811560468630) (lf 8265042160611307880494) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 1004410478438940684) (lf 794719) (lf 794719)) (node (lf 114852675792889672658419772) (lf 107761535320076) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12684845197) (lf 123151745450051) (lf 8707854105766852788298) (lf 12684845197)) (node (lf 581699) (lf 131948912214068) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 12348809272) (lf 7449944167) (lf 7449944167)) (node (lf 3522833) (lf 7453367392674450538516) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221601413) (lf 3457359) (lf 115459727441956) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 1080943082922999824) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551661581) (lf 117653516222528) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943823) (lf 6936714436824497684488) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140973579) (lf 3187075) (lf 7231970451485188653106) (lf 1140973579)) (node (lf 63225878437907) (lf 1008889885857775640) (lf 63225878437907) (lf 63225878437907)) (node (lf 12544308438262509879364) (lf 131949717749836) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712130791) (lf 6789140486433576091660) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893331) (lf 102265521143866) (lf 111063291478076) (lf 10268893331)) (node (lf 16711622809) (lf 837769590141796404) (lf 16711622809) (lf 16711622809)) (node (lf 1153045214564941984) (lf 860290892853379092) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105595) (lf 127552744914956) (lf 2105595) (lf 2105595))) (node (node (lf 990895282853200012) (lf 131954482577520) (lf 9003074078436385194076) (lf 990895282853200012)) (node (lf 109964384813188) (lf 927841584031465526) (lf 109964384813188) (lf 109964384813188)) (node (lf 1908841) (lf 945863686705791044) (lf 1908841) (lf 1908841)) (node (lf 3195173) (lf 120956211920916) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 8707628905994274553894) (lf 13355901063)) (node (lf 15637880969) (lf 783709903146827800) (lf 15637880969) (lf 15637880969)) (node (lf 8781650092016033906830) (lf 927851479636213832) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194345) (lf 6936777487219280986120) (lf 16175194345) (lf 16175194345))) (node (node (lf 9346855575561) (lf 109964249595939) (lf 134152364916786) (lf 9346855575561)) (node (lf 33538661834773) (lf 981868289972715544) (lf 33538661834773) (lf 33538661834773)) (node (lf 67626072694859) (lf 123153624596564) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905775554793) (lf 6789167508031340363788) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10330428900450345598996) (lf 927851487487967304) (lf 111063828348996) (lf 10330428900450345598996)) (node (lf 138001260109979) (lf 113254932676660) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990887) (lf 945860936114782244) (lf 1990887) (lf 1990887)) (node (lf 8658067553) (lf 90169885884436) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319055) (lf 684626316519211024) (lf 1319055) (lf 1319055)) (node (lf 118210990497927) (lf 1080963973643927606) (lf 118210990497927) (lf 118210990497927)) (node (lf 16712016101) (lf 14966931530) (lf 16712016101) (lf 16712016101)) (node (lf 3162419) (lf 6936741473815424745508) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 7305739405685070168100) (lf 1597573)) (node (lf 10805780625) (lf 819734305340571664) (lf 10805780625) (lf 10805780625)) (node (lf 13490495625) (lf 9150512904345811009594) (lf 13490495625) (lf 13490495625)) (node (lf 1941613) (lf 16376127604) (lf 1941613) (lf 1941613))) (node (node (lf 10268844169) (lf 3309923) (lf 101166478721066) (lf 10268844169)) (node (lf 4093943821) (lf 8264961083723387158552) (lf 4093943821) (lf 4093943821)) (node (lf 63228026200147) (lf 8265123239698251857992) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577880243) (lf 108860778528776) (lf 16577880243) (lf 16577880243))) (node (node (lf 82814444134824463330082835) (lf 107214061338670) (lf 9002893914660080746552) (lf 82814444134824463330082835)) (node (lf 93696104730988573316399126) (lf 837765193840148526) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51133398294605) (lf 945860934235734024) (lf 51133398294605) (lf 51133398294605)) (node (lf 16846315739) (lf 8560117989505461846028) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269907) (lf 131954482479180) (lf 120959567364166) (lf 1269907)) (node (lf 516151) (lf 119852807847988) (lf 516151) (lf 516151)) (node (lf 15906709733) (lf 1098983323848310826) (lf 15906709733) (lf 15906709733)) (node (lf 3318163) (lf 7231952420594004721684) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 8117450188125295378468) (lf 1409392645)) (node (lf 125355399856260) (lf 9150485859658302554128) (lf 125355399856260) (lf 125355399856260)) (node (lf 1053962173398212802) (lf 113254932774976) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1957999) (lf 8559919828922833928200) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 3178869) (lf 8707809052178392956970) (lf 11476885643)) (node (lf 16040452267) (lf 83571205734424) (lf 16040452267) (lf 16040452267)) (node (lf 1089990970752647314) (lf 136347495596108) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136355885498596) (lf 6936642381429482881036) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 83418980840614172431630340) (lf 900827140072210486) (lf 9003056044246666379320) (lf 83418980840614172431630340)) (node (lf 66524279136309) (lf 1008901980485681198) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843423) (lf 12818939916) (lf 1843423) (lf 1843423)) (node (lf 114852675792886373586534460) (lf 9002893890470824935436) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12684894357) (lf 136352529055828) (lf 127557442535506) (lf 12684894357)) (node (lf 1630403) (lf 1080981565829988404) (lf 1630403) (lf 1630403)) (node (lf 7986798631) (lf 882808887433527356) (lf 7986798631) (lf 7986798631)) (node (lf 3293461) (lf 8560172037099036901396) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7231862348606289805445) (lf 3195219) (lf 127554355527716) (lf 7231862348606289805445)) (node (lf 1368201) (lf 9150548910053085855760) (lf 1368201) (lf 1368201)) (node (lf 12249124504285601153036) (lf 136347495596096) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040714415) (lf 8117306057544056471560) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154239495) (lf 3416479) (lf 9002857882564526833714) (lf 3154239495)) (node (lf 102816619585683) (lf 8855364980474223640600) (lf 102816619585683) (lf 102816619585683)) (node (lf 12618104422856248573974) (lf 113258019848270) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577880247) (lf 7453223273088327909388) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 5100822592) (lf 115461338054716) (lf 12282159251)) (node (lf 67623924949035) (lf 100061195714612) (lf 67623924949035) (lf 67623924949035)) (node (lf 942183) (lf 12819005460) (lf 942183) (lf 942183)) (node (lf 2056439) (lf 9003001976861882023948) (lf 2056439) (lf 2056439))) (node (node (lf 270359) (lf 6715299469142098378768) (lf 270359) (lf 270359)) (node (lf 1630279) (lf 1116992771199598646) (lf 1630279) (lf 1630279)) (node (lf 62129454227529) (lf 1044942878508122180) (lf 62129454227529) (lf 62129454227529)) (node (lf 3162407) (lf 8707854076080038838292) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13745036271623) (lf 3539291) (lf 9002839861568947552294) (lf 13745036271623)) (node (lf 90068884532267569981440010) (lf 9150368770466037219352) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16175079631) (lf 1008916274136842312) (lf 16175079631) (lf 16175079631)) (node (lf 17248952557) (lf 7231952413996934955016) (lf 17248952557) (lf 17248952557))) (node (node (lf 1224996691971784712) (lf 107212048007184) (lf 9003074055346641010738) (lf 1224996691971784712)) (node (lf 64324987412501) (lf 9150666008041444212760) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733439179) (lf 9150666042126304673878) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956283577) (lf 7453250294686092181516) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 84122774184073) (lf 981894683016511560) (lf 8117513256112264724548) (lf 84122774184073)) (node (lf 9224227823600260169882) (lf 123151745286196) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925315) (lf 1044940127917113380) (lf 1925315) (lf 1925315)) (node (lf 8658034753) (lf 9002749779680795328532) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564827) (lf 783705505637187600) (lf 1564827) (lf 1564827)) (node (lf 7896134315035445444742) (lf 9150666024534118629430) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175145161) (lf 1062960569982378058) (lf 16175145161) (lf 16175145161)) (node (lf 3424565) (lf 93469494558756) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 9002839860469435924516) (lf 1597575)) (node (lf 319523) (lf 900799095143661584) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 1008908579434659898) (lf 1663051) (lf 1663051)) (node (lf 8389501035) (lf 1062977062656868447) (lf 8389501035) (lf 8389501035))) (node (node (lf 7379382255801213173892) (lf 3309929) (lf 103365502009386) (lf 7379382255801213173892)) (node (lf 1351112876378849292) (lf 837753097870065688) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 63227757748243) (lf 1008916276016054344) (lf 63227757748243) (lf 63227757748243)) (node (lf 2007157) (lf 115457848393736) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 107214061666350) (lf 111063023042616) (lf 14161191059)) (node (lf 135802102669463) (lf 95663149285422) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725987057749) (lf 1044940126038065160) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846119099) (lf 7453331359479384997900) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627475) (lf 981897981551394894) (lf 8707854103567829532742) (lf 12550627475)) (node (lf 1564847) (lf 8322121780) (lf 1564847) (lf 1564847)) (node (lf 16443613413) (lf 945860937054306354) (lf 16443613413) (lf 16443613413)) (node (lf 3211529) (lf 8560117993903508357140) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3342667) (lf 108862657576996) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 981863889644388368) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 51132458688581) (lf 123151745384512) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584210991) (lf 6789068426640514777096) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 3252619) (lf 8707908131370195288106) (lf 1155085)) (node (lf 1433745) (lf 8265042148516679974936) (lf 1433745) (lf 1433745)) (node (lf 51132995624981) (lf 1117010363385823308) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147507) (lf 81373255860236) (lf 8121147507) (lf 8121147507))) (node (node (lf 10268876933) (lf 1008913531129298998) (lf 107764756545596) (lf 10268876933)) (node (lf 35737953542169) (lf 8265069182209072152622) (lf 35737953542169) (lf 35737953542169)) (node (lf 1843297) (lf 1062954524816015372) (lf 1843297) (lf 1843297)) (node (lf 1056863) (lf 111060070252556) (lf 1056863) (lf 1056863))) (node (node (lf 14832607393) (lf 1080981571400237142) (lf 8707908153360427843666) (lf 14832607393)) (node (lf 46734412161093) (lf 1080987063388209204) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257863) (lf 12819333180) (lf 15638257863) (lf 15638257863)) (node (lf 3490073) (lf 9002902902068126203924) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4765048839) (lf 3391829) (lf 8707854084876131860516) (lf 4765048839)) (node (lf 1515685) (lf 8855446040869469945872) (lf 1515685) (lf 1515685)) (node (lf 12322848423038629232654) (lf 1008926169741606976) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 70926084186217) (lf 91268592222216) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892722831) (lf 3539325) (lf 108863597101106) (lf 13892722831)) (node (lf 1089971177395601554) (lf 1008889885857841176) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 135804116066455) (lf 1008919574550937678) (lf 135804116066455) (lf 135804116066455)) (node (lf 9150697582724241866934) (lf 8707601870102859120652) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429905047) (lf 119859854393408) (lf 134153036005436) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 100063880069172) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942115) (lf 1044940126843371540) (lf 942115) (lf 942115)) (node (lf 2023663) (lf 6272631656766815633428) (lf 2023663) (lf 2023663))) (node (node (lf 221199) (lf 684626313297985552) (lf 221199) (lf 221199)) (node (lf 98530627489893313900199942) (lf 8855337975369133785142) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282160193960349040712) (lf 1062972120760156228) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3162411) (lf 9003074038853966594068) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40133852209157) (lf 3293533) (lf 9002857875967457067046) (lf 40133852209157)) (node (lf 129205167022219) (lf 900803493190074392) (lf 129205167022219) (lf 129205167022219)) (node (lf 15101141137) (lf 927851480038883400) (lf 15101141137) (lf 15101141137)) (node (lf 1974505) (lf 8707691939896383438856) (lf 1974505) (lf 1974505))) (node (node (lf 9731940489) (lf 900827138058944536) (lf 103366441533496) (lf 9731940489)) (node (lf 31339638464533) (lf 95661807009838) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003542139035) (lf 1080987064193646688) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445854497302812360888) (lf 9002776796880513089548) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 101715631349909) (lf 1080973869248479299) (lf 120959433146436) (lf 101715631349909)) (node (lf 68723839311931) (lf 109956263641140) (lf 68723839311931) (lf 68723839311931)) (node (lf 8929278100447367282850) (lf 11140849702) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018097) (lf 8707610881700160389140) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564815) (lf 819734300642934800) (lf 1564815) (lf 1564815)) (node (lf 1646665) (lf 102260219052090) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 1044950575089516626) (lf 7315742763) (lf 7315742763)) (node (lf 3522871) (lf 9002776810074652622884) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p35391 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17f491c828f212e08cc14c82f324c70a1c87f83612189156e1ff855aa4c31104227925ba23e02c478952398fa61e5c41285a7203216948878041075a160492d8f9b020a0f14225844f2471497e21d925d88b6119488c85b100ba0f82082c5a5221e1664895856b0ad2158c6d68db107fe100420391191cf6019c1fc804508da00ac03e817d020a027a92dc7d30f2e20943e68789106a169c80c85a5221e01041d68599225616042b485670ac636b46d8925b223e11041e483c509860ffc2008407224a446473d806707f20fec26e845b08da10ac21380a509d63c4c25b80430202049c04f82110401496e2d2910f0ad2159492e925b087949762d390190b4a443c02083ad0b3244ac2c085690ac60f1c1ff8401080e446473d846500ce0fe292dc4c30992496242dc85b0996131492cd12909ee449242dc85b117247b435787292251495e14d9018a4ab16cc929c25120e9494636e815f0655493e2b5856724970d84170455b8ab6447c8f0c0bb0162425c7898295051a44b42d190188ab7492c92791e1104a1e5c3e9881d0f1220d41d685810ac602840128019002236b46d88401080e446473d83f907f6116c071842b0ab618042fe9097225a02dc2d1859f203244bc083809f02aa08cc100830b02fa3e6a927cdad1b6200ec01f80351e263e6c73d923d815a48f28f0d1e1225e49362cf85a7249147861d685810792488426384c11f3644a489291e1249a44628f0c0250ace008425b81a5096a158c00c8dad1b620fe426e80e323c14936200924ba25616742cb9249a032490c8965247a24a13dc25b5245906a233c40e5243851e0a6c84b80af1e250f3e0128011079d4906012801107a548fe1309018a47b006400880ab0202489404f523b875a48847cd83c1078a131c01d9239a25248d60e18f12a44b05f40bb8200a443164401f84cd0791486e2bd856707a9485634d871f05c1484e26281130271482e36e815f09c947b627584f7224a0ecc3428113095142ae3e89083914a1ed2835c6ef0dea1d9a7fac04f07a13dee3758f6b8f7e22344654ee98772184c05d843a906f02bc415c2b3050901f608d81190401002603e80d3001220dc41583b5005a0f5401985a120b120de4158035006640d2415d221241600d4112802d046e097c2c085a70b46464488a86e32106001e2d980070bc21f6690987d68013034c03e80d501da3ba43ec906b1ef63fd42c18033006200b406580b11ed6486c7b485b1244a20a441587890f1a226c41b85df0c4a00227fac7d920d63dec019802d0196070c0e080af016200b490c840d21563fd2858c53d0cae11ba7fad0471fea0022855c8370f1a20ac912903e9feb3fd422290291ff30a4c7fc4ff59fea0a4c81250959fc20a4c7f1506b8fb200cc018802d20d642549048f72a12b41ac3ec8033005a0ed406581c1015e42542cd83d4a12b40ac1498ffaa0f308ac8f6506b8fb23dee01a803300623d9c01680cb038202bc3eed02105263fc23ecc7dd24421f62004c009000648523ecd06b006a00c401680cb015e02c47d790ab1ef6160c00480030b66001c3eb87d90f121e3444d88370bbe1894215506b805a48042d3803520d600b406581c1015e451c14990b0a0d700d4016825f01960704057909520d6094483c50958b0616cc00387d70f12226c2f086e321f20a4c84a47dda44248d23cdc79b0fb948de3ed882f910220ba91ac031006a48d41318fb6a46b00d401680cb038202bc131914324570a4c8564ee9a456034c9108ee8a467238c45351ff919e20d2774c07d006a00bc77491fea4631e244144007800e00042d9823ea45f20a4909c8cf11353ba69098ee8908722bc42147df919e1f7a916c5a107a948ae01780331db148a60aa82009ef709447bd508384a2420a835c29304a241aa855c5ff0bfa42aa913c79310b548960048001244716c41f05221805a485a90fc78d11393ba61288ee8a43b1e34415521b881a48661da83cea42f16a490052158bfa10aa909c001000e16cc11f87d70f12226c01a802f005a097c78692010b02169c2f086e31e6d48461da83d2a3ff00bc01a802d23fd483e1da83d4a41b23443ec52098b364822905c035241600b4900520b8b3a16a42d1918ca4130ed420a83d0a40f0ed42d283d4907b1e5c41e52058ee61b9a901c8cf0fad48061128236a3ff089411b859d0b523cca8fec0f923f722243d5c8af0f5518d60ac815d005518c631a85650c6147e60ad8157005547de0a8814f005547d606980f6a3e7189c062845683cb07940ef871106be1ccc5ebc80311c6234a54dc393074d1aee08e82de8d6b1aec2b386b4951b2a6c5eb8343066e2a325ebca9b17ae0cd455a4a9b86820ccc19f8a9aa3e30e045ff51efa21e12ec89251ed823a1a4c16f51eb83da07cc0e751e98422054c0c551e78332067421e51e5a3ca448c227910aa3cb11242219114a3c7113c89e51e1837208028efc1ef03ea073a8eec401080e3a5a8edd1dd23be476a780cf011da20bd479451dfa3be40bc17390d6a3bb477417e82e505f240428efc2eb0602400a8edd1db23bb477417883072001477680f82ed2199476e80990c305ea441a8ecc06900da08028ebc04f07a947568ea91d7005e00cc75751d7a3aa38ec01c8e24a3ab00c401b803d1c4d3d367a68f51089a47127a6c44f08963d328e9c20f0749) (ReplayFast.packedGroup 6 0x16648978597225a16042b5856504660a3c92192628143173c050855904e2156480c81050b420f04896470782060b1a1e7c10301950f062b58565051e490c4159096820b028473d8559203208741e78105225e16042b58567078208cc185830705ea3e6c87f90c5023a0b841b09097051a1c0e0e08f128783028473d910f080e04141e783c1223e0ec489785810fa61e5c41283c5078e110c21f84cd1e2644a40e18f9a8abb08743e6881d113608cc1e386a90bc115660508e7b0b52443c20383cf0782447c1d885810b4644b422083c510421e4445185fd0aba1564314455d8b02041489780a11cf60f3c1e0911f0b4644b42d4910f080e0ec422083c5103a1e24448881f0f1a2274929821f0b6649f435085e08ab71c1c3a887028ab3156c2d1912d014239ec2d4910f080e0f3c1e0911f0762160422083c5103a1e2444887d7020a44bc2b5856704a2156483a85d100b6090493e830f0d0e49ec16f90c48ab7087c92945598b02028473d83cf0782447c1d885a9221e101c2d1912d08820f1440f878d113a49542f043cf806a00cc936910e878347842b4856507820ebc88c846508750f068f080a11cf6041489785810ad215941e0910f0b52168480c912d08760a6c78983cf043a08cc14c830b24ca43fa1e7c7cd0f1220a492e8465080a44621e0c105225e47840508e7b080e0f0440e8789105215a42b2925e878316042b48565078e131c2609259087902863c980a1079e443a050c105225e1ed434291250aba15643c980a1004216042b48567247644a4263925b0ab60f0440e8789106a216c78980b124ce447a42dd23b22521e4c92d83bd10b6498291dc105225e1ed434291250f2600842b485672476447c058924709ee3c4c25c803b09a604148978685224a13dc2ae85570b0215a42b2843708b6119488c8401078e0f74927d231103948ee3c9924f1e2602bc84b923b088244b42d190190516071c87f523b8f26041489787b50d0a44942ae8559014200842c085690ace156c91d881d0f1220d4933c42d09d612da930c1050b9e09842d5524f820a44bc3da8687218a1e4c010844310b644b49278295212d493e927829d21fd496e226843f24b51ed63da924ba47e44b2923c5690ace1304923523f8cf618c28f6c1c72251216e2c08105225e1e4c2d0910f0ab648ec41287970fa6168c80c821d24ee00842b5856710b6425c119829705ea43fc92590c490b7168c14690188f6b1e4c082912f0b021ed480c85a9221e49842ad923b103a1e2442d911f017602c484b82951e25216e2fe87930f6a40642d4910f24c20eb405080210032160441a88910856116c8f691190b621584110885b212e43fc057829d1e2547b62b4856308220fe242dc2210446425c92790c48f6b185c3c981050b9e08b42d583cf882e0f3a3c9c105225e16042b585690aca48fc1309019043a47b43da910f0b420124896802b24e63e6c01e927b04ae41d42d992670f9a1f443c487931122216c93ec3b10bfa158242dc85b223d49ee3428687224a04a486252798e52132c357485b90b610f2939c26120320414897923f23da1ed488785a1225a0a6c7898299038243fa8f6c56b0ad20c2c17a8f9b218a011408e802a8f6b49e4082912f0ad2159493d87cd0f1221543da8043008a3c4c7cd8443089a133488f912923da10f23dad27b0fa61e5c41287d10f261ed493c8261203201041d6923f020a44bc2c0856b0ad2158c015810b24e63e6c26683c7026e0ffc20081632232027c1fc810108ca3c4c221911ea4e7042c3e98797104a1f343c48855075a04148978581023a047c86291250d0e130425383c709a649ca93dc2612032010410e8581046549a60219268a4f3098480c8041075a0874082912f0b0249e40228f9b0616488441287970fa608ca93cc2612032010410e923f020a44bc2c0856b0ad200ac93c88250f2e1f4c119830b05ea3e6c08e90c4a4f30eb491083c91f36130408f9124a4e715a42b183ff08020fec88c52718422061a91fd23f24e643fc93885a9221e00ec01f92651e2549c691f901900723c4c939927121fd49de2d185a1203201048875273a47e49cc80c8041221e168493ac299225949ce91f806300c236b46d885a9221e00ec01f8f131f3649be0d481b50401493645f88a2a47f4934937923ea4e3018c0308dad1b6206ec0d78200a4df019483a821f00c6018400d8105225e16042b585671b5a36c4119830b060e0bd47cd90ff218a0b841b181b70401499e10f8105225e16042b585650b52168480c912d04660a3c931c29905ea498c84b524d80ce446402c801b24ce443c926926d8b524062926c01b00b2019c88c9267221e1684896924d24d70a3c84b526981fe032a933c7d30f2e20943e68789105216c41d78105225e16042b4856708020f8c1e384d3098212d4892524d8aca15ac03391190b62019483a87cd0f121f5c02c821f047e0aa41425239860e155639586ae820b16042cf85a70b4a44b480c910f075a0104926810524ce1f3c3e992390f1a1e5c2aa889d104a0f1430d85dea4cf49342d390190b4a443c020821d0b3e44b42c0856b0aca0a6c14782991e26425c87f828706c2431411982f324cb07047cd4105a49a169c80c85a5221e010410e859f225a16042b585690aca158c1ff8401080e041488c8e7b1f36019c1fc8465223e)) (q (ReplayFast.packedGroup 6 0x213a3f2c8af0fc91a2e463868a90c3231c43047f7918e1fda434c8c710d120ce46388329173235c46a487191ae21c242fc8d710bd210646b8840900b235c40247e391ae1f8a449c8e311251e66471879890df238c437486591c62192424c8e31091200e47188028ff3238c3fc48a5914a22e243ec8a510f921ee45f887a907322fc41c47cb919e1f2a3c3c8cf0f0d215646788548e9b23a43a648b591da1d3244cc8e50e99225e475874c912b239c3a6489391c21d32345c8b50d15158644a85609123224c2b047cb912215823e4c8990ac11f1e44b856083d31f240f447c58f8e07a23e1c7cb03d11ec63e281e88f331f0c0f441178f62045a006c79900191e563ca800c8f1f1e3c006478b8f1600323c3c78700194b56029920e86b30e541ac435d872a0d721afc39506bd13ce29884f289ab14cc26a44d98a66136226bc53309ad117e29a845e88c714d42314429876210a2216c3b10859109e1d8842689530ecc25452d38a5e15122a0c52f0a81150e29785428b9308a42e4522d876a48b295dc20f25750f4e1da83d2a54b14dc95251d7876a475a1eac3b507a949f629d927ca55308a495452a187764a82968c20d0a8d1f5e3be87d6a4770ee491d52438772490a42dc3b910b548861d69220a42b08ac90a479f872a1e7a44ec3b911391e361d7878ca437013c90d43d1876a0f427fac3b51fe90af61cf82bc88df14f4237428184520a02142c22905090a0e11482828a0b14e428243cd876a0f3221cc3b9087110de1dc84368d7708ac35d4329873a0ca2196c39d06590cbe1ce832e89630eec258437787360dda1b8c39b06e1093e113824e850f08a414342db84560b6a16fc22b05bd12e61dd84b889670eec25943fb876e0fea274c53b09d1139e29d84e689cb14ec2724327873a0c9a195c39d06550b8e11582e285bb08ac16e42e184560b82144c22905110ff61db83fc87f30edc1fc43f5876e0fd21fbc3b707ed10ee1dc843a887b0ee421e44b7877612da270c53b09c1138e29d84e28a9f14dc2a7450d8a721432284c5390a11141e29c85068a1714e428551e78772479a95fc3b7257d4af61a692bca51708a4945520b8a76482a0e9c22b03a549461ce9250a413013c90452cf80a6481a966c8870f77231c3dd4f7d9efa4232965c51f25654b2601f83c6a58f15bc359486d911a21b23fdc8c70ff54b160cd81c88b930ad405982848b8317242e086fea58708640c552c180ca01c420e52bf80e2172c1fe40e581ca038401543c7875a0f1a95ec39d0da6054c19552bb8a5e1df42a252b9a57213142608fb2a5733f1c2669174896b0eec25a4f7da10213347be43ed82aa0fb28bbc4c522ed45e626684c522f14ade0d280db04014ad63ba85332562124c437887111c6235c44188670a8a075c26a52b3841e4aaa958c1950e2a124c27945498a5e15221e9c04907a54abe1ce8153064d4ab644388c5918e23128decfd92316130c8de44b58d3a12d21f6c53b0db20fb427344b5825212d2790cf211d6e130c78e52ab8a5e1df42a2882b15354aa61dc86130afd0dce1cd8372a54f07ac0f98182a54b08642a747e1901a1f821eac05507a94a8e94d821103e60732950c11f096d4a7e82784bb206917162e485c50ecd0b4611182d0a53b130c747529b8422060a94cc3bb023e12d294bc3bb09694a562d8805d0bc24a4e043889f913e1e8644087a0a523034c158528f8ac209043cd889886eb0e6c1ba528d8336073a945c61301760a1a944c76b0d4e1cc211bc2250b4e08da943c5870bc14a1632a86510afd0f0e1d683c2a507107423583fc9e873d0c8c0840522cd3d0e203840323313cb678981691d7d2d765ae8f2d1e6211047aa4f2d96ba3cb421f8f349e83101c2c383c69e5b11145aecf431e82112c7964a7b951a29ec9418b51068a2d72941c339067a2dea53dca8d151229ec19d8a7ca5031d5c3a78704a4ff330c6678515198d49f60aa84e4a4f70e6c347869306ed49de2238443231149d601d926ca4e707ac0f98184a4cb0894932526d8b1a0f22412c8811049499e0f581f303151ede2d386b28cfb22043db466f8cfa19bc3b35265809a08da931c8270f7320343dc52618ada15bc390525f8c7e0e6406982aea4bb1db438786210a361ccc332925b91aa235c45443a78ede0e4c107838b074d496631f86230cc9495e3b883a48a8f14bc3bc85468df71f7c3e646f38de61bec3b347ef919e1fba0c6c6230c4a332a0c4c18903da0632189c39706254956082881e8faf0e4c3eb5247806a0f12921c0b1087148ee0ce8199087148ce29d86350056065c10051ed901e1f9e47187e6a3c305540c548d1a4662122451c60b0cb12276058843a9117183c21d843700461c5c2bf485b816210f241ac5970c0e18ba415c8171053223444547d7841e0ea23dac04b00fa00aa3cfc715032a0d72323c39b0e3a191c3b347978a720e6c38f876687a3014c1e841d38d3a04a416f41d183a207ac0e9479385ee133408881388f231624119478d8b72017c1f14789842e062a2acc08507831f3c082c8d10f3d028608287d30f2e209405083c121fd0286050912b0b3a40642cb927487830284895859b221e16742cb912d24ae3c4c1e0844b23d90f06050912b0b36443c2ce85990b2e44b492b8f13075a44bc9109264820b0284895859b221e167480c8041043a) (q (ReplayFast.packedGroup 6 0x3d25bdc779041a2dea3e2c7c501e94f1e106933101ed4eee9dd81a105b54f1602d8240a78702040b953bb83a64eec16e53c18c220a1a9dfc70f0e654ef63ab86d70dba4a6428453bb8d3614229dcc045013d4ede0ab8326a76b213c44453b385961e7a9d8c51f04124a429d7c11d05b54eb60af84e6a75705542735291a5a64a4439841e584ea0792958c76f25614ea61dd83b90a0d4e9e3658312971b0694285484d971a213260ec7110e1e30729d2c239118d4be631192f8a747016c2d99274a743487c448419183220d729cfc5e1273b487c40f539b809e48b29b5c39b26d54e66022927700554e5e94892d2a72b012490c53938f76204c1d453918b8e0fea9c7c153030d4e360ce852b039d4e2e2b293898aea1ada98cc2850502184c98c5387858a18c29c2c5a324014e0e4348886a7034d5c230537f8b321ada9bed1fb26a94d6640684f49783035407a4ba7a66a0f1a5bdc63d01aa4962544c62126b1283643288830a91120e5bd8ba7141a2a2424192f517812f263128664974f0e2c5e44b9d832e06640154b0d829205ca506ca0d161a2a2423b8b9d174e03545bd93731791211e3d78846a6f71a4494c4bc58e8e135a544cbc5173a18945bd8a89179218c49bcc38b22b90c86100832105791f163d587c4a68721c44254bb1914e1992586ca0d17822c345ce80c517624d0c10680d301ea1eac44492d30ede2f225dcc20d0a912c365e0848b091e2c340748657173a2f145d88625141a03143bc820d25a2221c442888910d221043d588ad08ae03d4332841f03c21d1c23783d707ce135c5dc4b0d978a1de4506820d161a4dde9ba8548a6cb18fc069885310921ebc3f688a726c94dd631f80d3110622243f387ab115a4d9692f936501e94dce3b8838b268d4dc636a8766a6df10849b6c64508c14dae38c837326d31a5c3b353678c8a0aba9b2c2950cc94d8e0289200a6c317849afd21f0f9d4d768f3846ea6b71c741ba535981a618fc92c5357a5b603d29aac0d301e94d4e3b792d2a5c318241414a8995120b1497052298a7648a29a5c77126a14b86506934b25c14d4654d8733269f22e4408534d901a13ca9a5cb7b26961dc45e4534b86f22dec5448b9d08ee2e9c9a4c0d5268f082c062931ca5c34b845e05345827e04f4015534385822c3299fc27506bd4b861bc92f516f52e3643484d695132f145bd877b25c228345ce933f042a0de45e486212686199445888b310a2206497d83a303b2081c1988a89012e47845dc847f08f22e349738ba6a6872f149708a0d0c7e0afc58652e1973a2f141bc8bc90eda18845bd820b25c14d0604080f6a67f2f145e0877916f6083c1bc92f325f54b8e9718664a67b15249668172a677013c90c533982e64cde3dd87a8a66b1f544135333810203e4998d1fb0a914cbe0fd8182a65b1c5421084f4a65747e4196532981b2118a993c71f0a194c963659323829a135a976c63d25d94c8606a8463080a199a98fc0d3263b2a6c97b80f4a6374b943325319834e142a98bcef9053642e298ac19509e94c4e16b8326a62307bc0fd8184a61f054c196530d8ede148431392b0a61716841e65309829605ca983c19d0a154c1631e8460a607172c1fd53018e1e13d2970ca9b1022205445c88ad0cca1d0c9708732a5ff203446e52f98eda4be496841e58e221ccc0f288d325fb1f9c1574669834e1c7c28546638cd21cf433152f9910a222445c88ad25f14bee3bd8a9aa5f31ccc3a18664a5ef1eb440b4bb18a3a2ec297ac20f0efa2a6c979c81725e320a42a452ef95360a9c3f28814a5db035423052eb8f5603da974c8ad0ccd4b9e31e83d908c54b9640c88b2a5c74b742a447bf8f7e205a970c52317614b7e96992dd905222c292bd25701ed4b6e42487a4a5b3191415852d7a44e208a95bc70f09e54ad60fd818aa5634b4c94ac733252322e44425279a3f603da8fec20d018a47f4969527780c2018c10052758f2a1f1a936c7e5054d496607a866524af1ebc459524787ce139a91cc0d501ed488e41492d2a3a709cc1af4f4182521a74170455d8b221572476c6c3256923ae2029294813302643c445458eea1512474c76d24b1239e2c5927891cb164c91c48e38a724ada470c5312561235e224927691ab113c93a48cf806a3d02463c399252122fe1c99256915f0eb4936488d875a491a445c3af24451e4610e879091030ee44454793807e1e4a41bc229106d0ea61c983a8855f0e641574277844209da217c3b1085d21d610591f487bb0ebc1ee43e3875e0f8a18ac3970629090610f8240847b087c11e423f843e08fa158c39905610aae1cc82aa88570ec42154317872e0c5a1adc39506b50ab61cc82ac8467087411942d584460b52169c22305a5206e1c991d2874b0e4c1d243a387260e8a1d0c39307410f161d683c487930eb41e444a78766129a1efc3af07bd0f861d783e087cb0ebc1f244a38766128a255c3b3095512961d984a489eb14c427a44618a6a1182278c53109e11f0e40d87c2822f206c08b481990362062405c81b10151ffe40d87fe8fdb206c3f647c190361f023d7c81b0f5d07a644681e890c722344314845911a2112428c88d10a1203644688748f5b22343d647bf911a1efa006c80d00191f5640687d48f4720343d147f5901a1fd23cac8810f2921fe440887e915b22bc456484f915e) (ReplayFast.packedGroup 6 0x19412d8d7c9acf167c6c14d298ac615b43174d1f82964fd4689cf6b02dd3446303889c87ab15d4319425b9ae20f546b38d131a5234447058d1f04b6361c3708ba780822e9c1194d87880201041ce835102c608cc3e987a11a32348e02e80869a3f1d543b086ff290e120a688c7550ec2375c6f08d951a22096c6d386ff1a2b1b8c24143c1807a05a41e04d1387aa359c68a8d131a3e382c0208d929a3f01d46918d672916379c20392e11b0e522c68f94551b71347e1cd8355083a2d8a689d48b1a3e36646894d1f84ae347a6cccd15008208cc3e7921f288a1b8435a4d15a91637146eb8d151b2b16c41ce8033080a017411987d30f9e1e8490f80870bc2058c3708a7b06a2369a6c9c5b10b3e101411987cf243e177c2f0865b0dc2360e9c4862a9b03058ca274d679ae2348c1768d3fa8aa36fa698c00f00360502691cd2307364b846c0828b071e36622eed35f0bb92e9e3e7865da43e51122d6cba704650f5632e839b073e348c6b38da50b5a15b414783d48b5b0e6c1ce839f049e006414785ac9a470e6c1ce839f05ba0b6c2b7801b049d342e1cd839d1bc251746cd465d8cba375c6bb8e1d04ae347ca458de7080601046858df30882223441387d504aa08cc1738db29a1b02bc1444d0b9b2a0a3c6c9465d8cba34346854d1584ae3442686cd0d04ae348a686cd0d1a62095c68a4d319b2a095ca4d4d0d883e1d741cd8765073a0e7c686856d0c2a093c00c82809a27095c6894d0d87360e7c147828304ae3432685c65d04ae342a32ec65d1a53522c6f1465d9ae2374469484050cba2232694c0330b62101402e839f104e207c3d1921f010a177c076865b058d19760198d311c1e113c220865d0f220bcc176828f1a92360c0e08d288cbb16c4202805d0f9a1f4c3e792310f42487c4458087010a177c10280d50cba4e02698cd311b2a37d4221945f1a7d36561cd839f1b13184c05d82889a63113c2208d89015e02ec6984d8987360e7c14040a390da225a032cd7d29160e6c1ce839f0146158c2c085650ace16a42cd85a50b42093c02c801900360194144949d294636246bd8e23051e365a6c4c39b073a0b8c1cf82891b12359c6c0828f1b4936266f18e0b075e1a1c11183ff07360e7c14485b1294e48c43e5949f1116365422d85fd08763622a53c7cd1ae2529601982f50f21527e2d883af293d528e6be80a3073e0e742b1824f2943003c90c549fa4621f2c44586010bfe116c21d8df4a93b348c685949b851e3432a4cd3a10bc1523e9af85de8147028ca478d7ca92f19f409c548f84ae3462051c0a31afa1d541ce876100ea0f3420a948f25aa355c12a87051b5a05a45538a9106762b4aa4acad3292352445f454938026483a978c56d08751ff697887fca9230ce419e8c42a91f07f40f892d50309028e0518d7ca6c316249b08790a91b14d406c81e89b3f275c19d89da8b5b0a046c043d585063602051d48b07360e741cf83d5241e0f340078011002600b40298049009e093c2b6856f0b5a0a2469b8de30146351c1468d488147363c1d780a31a320ffc6b8805d07360e74171821d291a48c43c383e30226044426992971b3d52363ce80c50109522e1ce839f2913172c038824ea90f36b470b86e31c15514601e82ff02d25142a42c5f30df9520e2b68019049d5206303885aa8ff0e7c33d8706a8fb166c96a547b88ca3ba21eec5b107b951e627b885aa8ef019c1fd54758152180421654738cea18c2a38c41707a551be2d291d6a8db10541e6546b8b360f32a34c39b073a519e094869d05c55196634833d17a9518e33f82c6a8c31fb445a545f87360e7ca2952e187360e7c970545d8d260b72a2dc5a324c951660288236a8af1a4435c545587360e3aa29c0af0501514609b90ab0f21513e3708350a89b10142d8805d07c5512e2d283d2a89302740c55447807a04dc8558232a88b10042d89286a88716fc1fd54418d120454253543f823e0502a1ec7550ec21c12a1dcb5314fe0ce45b55439820e027a20cc4190b360f4aa1bc691254150d68fd8bb8a86718fc3325431871222faa17d42f16d60dfc5b1542f87060e245fd542d8ef64c76105931ca857083c1068a22a6d31a6c9b454298e221ccaa13c5a51fe9509610c81550a9e1d4427354238d861b929b6c0d926d950860aa8184a83f1cf45dc43c1810e0f04119541da4aa0f0aa0dc209283305bc3dd88870a91505e0d3871f0a114a463b79290a82b1e0438040dd81b6037401554138f02502aa08d2f70751503e388835ca81b1b6c197540b842a153aa04c77d1771501e1068bc0a80b1b2c0a68314a807052c36184d4900f1fec40354018b2a0f1a9ffc63d0cc91ed605782290f6933fe19e81490d8a0c520c6c18d19fe189c66353fd8c461cda9fdc15f09d14fe638792b0a7ef08240b953f58d861b9a9f9c19703914fc65ae88d722e2113c8d74127824e048c10053efa3563d442219182a7db189457c53eb839e4a349f4c199050d3d367a6917ea7cf105c9ca533d84124cf29f2c20707121dc419f83a4a7c71dc4387851b26a14f861cd819b04014f7e0cd8374a7bb020458653db84860af29d3c14d274d4f660db807ca7af4ebc8ed53d580a60502402c80510214f4e05793d0a73f4e7c1e253d18c120a129e7c33314294f3634986b6a79707d42e483749763224c5d853c9a3f6)))) (q (q (ReplayFast.packedGroup 6 0x4d8a9a8c5390a7a181c21b530380ce0fda956c76f0e6d4a3e361814b0eee0d141d488130f7621a4462817309ae101437543758e3e069c1ba52138ee21c3c9a8508380e24c0a2a2c52f0a3e1a942a29023a55a1b9a804c77f0e093fce1a4832c9d9b4e742ef4ec780be08fa75bc28d1cd9392e72582f505ee38ea725ce3d0616392a379c6730c5615b430286030de6361a758c5bf07f138ce2ba82869c4b0d849454e2386c20a1a710c4ed1961387630486329bff18243174df58cf618ba254c61308790f2e027804900aa014c2d285a10796166c254879b1bea13147a94df58f36131482d879b053613148e6479b8f363afa6f0c19d0a5936362968561833a1432254c565002600446bd84a90ac21e6c7628eaf1d8e36343e69203051e3acc14282a905663ac46d5c5b300b608fa6c6c5670532529475b8eb5051e25c4759479b8f363f4a4b8c36105c11e6e14d8f6e8c3702942fe8d8c8ac3391471d829b1c4912a62b285810ac600b40098011001e365430d8e550d0a044c1d9821d06161e6c71c8971094e12a426984eb07f610f47188e330b6217f42b09083242525c61858de110b91e6e14d8ea48c37159c2c085631b56186c70e8685022615942b190590f360bdc6fa479b8aca158c3cd885710b2487441c89710892402421d846508b6401c6ebc5b1080a01741f049718ac631c4202900707f235a422d9009014a17f4215479b894e12a426984eb07f610f48038dd72011186e2b185811c3a1a1408985670aca0ecc6ff830906060b7c170879b1062217445084a70952134c27583fb087a38842d8840500ba0f842ef897118e210843e4861b20993886811904306c2380e14a8ff28f370c3c3cd8dcf1c060c6480e9013052a0d847f64e039fd60a547f183611fc137fe2b185811c3a15946facdf510ba1ee49094df58d0a044c25384a909a613ac1fd843d20b2411c81f8dd7889210146384db5880a466a6d5c685076636ac6da935f07661a146da8dd70d0a044c42e84a709a60fec76a84051705375e1d986851b6a044c3dc879b026e05a476782df061e0c647648dcf8b664f126dac30b06120c0c16f82e11dbe3b44767830f06320d847648ecb043e16cc02d85ff251d36ae6d582f706163b326d5d35f1db136566ca8f529b2f16c420285e09b2b36548e6478ba41a1e2a6cac29b20b53636224842a9b0b0c6416f4d7ba39235e682b829b1e9d35be22783c49ad71b749fd4d698aca158c23283f91acb006421d4d61807200cc7174d5fa5ae0f226add20d0f9d355634884f7254109be0c2826f030d35462ca8d4d808208ca6a5c777074a352647286e69a8f1fbc3e64d0ba8aa342a6a2c1150d1212a2685cd0b1b7d34d62cf86b89a1734dc6b881391a160a2ca2f8d849a4f167c686c6070c65342e1cd8d0d1a4e352c1768b6506aa342a693c39b060a2d941be8b709a1b0a2c68584c3099a343414c8e0e9a1b34346cb8d8d1a2f167ca2b4d0ba8be3522472c819119915563bb86e7119a20641d443d58eee0ea209dc79b104d04e609c813b11ca51a41cd839d05b64ebc16e810b0d260e3c6bd8d6f1ad6351c6b4855507aa35e2472c39b073a0b6c16e80130ace48022aac4cd007e0c242aa9497117504ee09c813b0b0a16446eb82631ad504ee09c839b073a388c2c3945d1af6098c7104139859204e42ca85931a1504e609c8df31aa24e0409d8d451aa237cc09c93810276349ca348d4d1a6904eea3488e5027637fc68b8d4d8082387268bcdcf1c4104eea34813b098613346e78e0282770104a34826b1a9a0c2c11987d30cfa20941e383ff242604ec6d5816302d2345c021809f1a9f00640654d4d808236546a68233292e1f4a6a6c39b073a0bfc16e86931b6923966af88e504d63532472d4691aaa01046ad8d4f05f208cc3e888a527123594260868511ca37d46b0538987360e7434982e31b37008400980ca9ab751a41cd839d28ba0cc46aa80411aca366c26082330fa620941e48df51ac2112c0e38d5a9b2b042c6ca53819aa201046f99469020634d46938e1d1a8b373c6a24e1d86164d7a6c3c5971b0d373e1cd839d28b935466f994690592373c6a8803d1c3a388c9afc2330fa619f49094e238592342a70ec30b1a1537d61cf8675058d155626286850aa937ce1cd839d275d0f562b383d49bcf188492c4ddb8cfe17ea695c05b010d04e61cd839d275e04e2144c6e30d5904e66ab8d2b008251a414487910fa619f409c92131bf53726009801b287104e6020879128d20e6c1ce813928ba380a09cc7d30cfa044c261813885130e6c1ce839f06160b6c16e80210aea1a4c1448d451b2e0a3ca3f8e229a570b241cd839d1a564ebc685830b1aa134aea348dcf076634ac03285b30592087c1cd839d073e0b6c9d782dd1a16042c0108d510d0615d401e84c505121e446c287cd10aa1f2c25485ff0c0213ac6ed94811b9134361cd839f0c1234326f0c7d50f213716042889f0bbd36e6052842a9b4f16c42ef4da58d224a5a6cdc301061635326bec233266a0f12032cd7d04b201926cccbcb067a30ca6cac11307360e74a3482e30d26380a6c9c035078e49540424d878ce617ea032cd7d04a201926c1c82f0f8d35de01a8827103e1e8c90f8087067a4a1a12dc39b073a0e7c141948305010196032825b1aee16242c38d6a9aef375c2ca8d7684b7) (ReplayFast.packedGroup 6 0x1a94abf53b18a460efc22c45458412151435287412761230e46186e69a27344c37355ad86c20a0aad5c775071a189c35385210e6d56a63ba8548ab4f008400d80eaa72f057c19752ada72e4ab2ad2d0071f1610140ba55a1829a135287ac7530ebe1bf2803d0f5200e56848324e5da9a602120bac1751cb9568e39787410dcd568617b830b20195526aa48ec6909b2134231559f868a0ce45fb559d84264542205c3bf0815566e0ac84b6a67b052499e559982920c4aacbc38725751ff63ba87fcab2b1efc8a055938d86135a461c8b911851ff610487fcab231de42a4558f8ef21502803d0f51ee53e2e7c59006ab1b1fec18a4f4383c2118a3fec7fd19fd3a6e7a18e9aab1722fc9a793bea063101c2029030ab1316c49b0558780820f22ac2c05d2a7a369aac1c07d02c15606362833d0dd555fe2918736a3cb0f9c32c4f11a3ca3c6478684411e2155f62dc83e4aaf711044574f6b82e63dac373557982be0cb2abbc01b013d55d68c18401233555ce85f90af080242d2ab8cf591e6a100479e556f806600e471c556d9eb238e42028f3ca3433aac8c6840323413b1e2dc8ec6a1d73f4417990eaaaab0494aaa4e73a3923d3c22791809c970efc8c14e479d4a075e8c18403233505d61168e4b1c8e0bcc739417182ea075c0b8556b8ff60c4a000c001078955a655c8c25068a31ea6cfca11066e280250aca151b3e0cf41a189fe942b2854241833513d9559e559834318d1411689a8e7f080e4452803d0451ed20bdc80340498092027a826d03b1dbe110c826556580c613a2ab1ccb50c4632e2ab0c6231889557e311862518f955760d38376aa6b54d4826903b087e417aaadc1c728153dee3628f7b27b9556602d9532aaaf16cc6d594cb8fb2177a72ece4b1cb9477606284211e7d3ab635394ca9d373a8c8ee8e8e9d2b3a6c75684011d2955561b182e0aaa71eec3fd88c5062605bc17b86e6aaa31dac35386e6aa9f110481a554d8eea405e1048548a02b405480b8e4caa97110444655498fb620bc3c6554788921182a93c0112a4d551672e84032089550e72a9035080640fa80bc403202d55060188e50aa7f0f6426b52bb841e54fa8b5c405080e45aa415d2bb1056206aa9fc77d25e6206aa9ec89f010954ee37191ccaa73090c196553784863fcaa9ad535206e111481955358882112c8245533806a54ca209c41300ce3ac2a99c0852a634954446552f83360dca78fc825298d3c7678f84411e3954b6a96903308923b4aa96c44f08823b5aa95c4431e4d54a605780caaa4f006404f552582420b7aa6dc035080e016c6d594db0109548e10981c8aa43019c1fc551f8d0e04441694ecd9d9a0f12a8ec8c10dcd04ae0cb812a8abb0eb42ae53598ee24d62999c20526650a262c282888a8b1dac2a253f98a2a4fe25d3c587174d0f0617f83c0a7fb1db49fe53b18ede4ec29eec20527b94c7e105931eaa0b16eca8254f9841a53e2a71c03d29c5546e2cf862ca95b00eca5654e98b0e53a2a46c39929194dbe06c936ea65b0654996551984164d52955c20d255554562ca9514a9fb056ca7e4ff382a63fca6b0c0411ac14e3610a938caa2f08648f048d5875a2352467c3ad119d206e3be881aaa2b01041e25513871e066c1bb54c78b0e531aa88c4f708794eb636e93acaa1f16ec2de876686271b1418953b5a5a64ed4231550d833a1422a85c2ff060639722b8c5710ad217eaa84c06f07ed541e0f981ed0395541630185970afd540e2e183f8aa031d943af853b02ba139ca7fc06b040153f6124832ca1c343847c682ed1edd438618282ef20153efe2d9823e9f173e2c17a82f31f7d3e2e7c5830b21c143d6a7e90f506163e3aa7ec2f505e63f72a7dd36905c1454629e80df04014506103816ea27b44f4225844122a144f68a0844522794c8631e80d5102e20543d68851115a4c8407b54f981a64f2496854f78c461db433254f581aa18f423154f3817213f421e54f1815e0a1aa77c51325a14d6628d870f277e4f8c46e81d526b153b625994938ace524aa75c68705a128363ba8209141a500aa74c4012591511e0899446a9cf0d8414054e590ca2302a71c2ff046519761e3865d103d53866eb882f0fa5537e02a9216a8a3162417f945100160f02a47d48f046553760b18140a9b7480c3ce54d9823a535e02581408b5b01042d654d580b617843ec823ea9a302bc1424d3ba9a234eaa69c7a31061388625d843f1c41534629b853d0cf6533a9d0d3a10bbd533e081848aa99b0b7c1bb539d867e05bc3df83a4a50f4e7494354cb8d5233caa64c2c704aa0af2a63c407111953160c081409aef101c6bb54c38d2634d2a60c20f0efa0ea441592ba89431e1c25087caa97f12741ed8786a78f03549e354bd8ef24b8aa5dc2b3049d52e62768d44a96f047417040478b4e011c90054b580be16e41f054b3890e0b14242478f8f1e20e430d54b18f721e4aa57c4410bfa21649138839104610b400188ae8b43168496a54ad88860f22a55c11d29531a4c17054a78a6e14e429654a58a7214f421c84370022528e2b2920ea93f4d3c397549d8b4e4992a4dc361071d525e08e8140a9171a4c35c548781b24d9aa41c1130d0a49d2a40c77b0c7a082c974d2e9075151fe96e8666a89f1dec1d152e9a5d220529fdd34f0e614e2632d862ca703047c259535f8b46)) (q (ReplayFast.packedGroup 6 0x1654261944688570ecc215883f107a003424d87c6ad4b077c2305699a39610148ce55239bc2548ab40c7790ede31aa476c51111d9590e2ca9698abbb1dd4b2155998da65772abcc33d2b314ca63229328aacb00cc3c855038dba55e2250c3b3094152fe1d794be8de7165c3794321873e0c82941d66925054b360339564a17f5a04ac850a588d6540a851c29b1fd93fc610492cc9de73b2c8524ed19da20a6c14a8ff09da33bcc1478ed2937f26fc4e2849313693b2e7658ed09de3418c85f8f589d970a7414982991d953b468518ed1051e3bc2851c29b2d4919662dd8658a0570f9c9d64f25a0563c9414690a2ad4705cc3df83a090f721ec4104d7d8b2a01046be51c19d920a447f04fdda382130c7ee5025a04a3b4298bd3172d454b7e3bc92df0cc95a86b5096768ab31624202805d0ab15a9e80e8f19051a4262b52c295053a3fbab4ad6a52d294c5e98b8ff7052a3b62b52c29505363922b51d0b91ea20a3482c4e37ad424bea718ce31080238da8d1c4070806468a947c207251d5a86972966aad3f0a5c1458ee2ad3b3c8c813828d213d38a61458e28a04b40842219024ad370a44724506580be49d2828d0511ee213148304fe58b2241927ccc05b00ba3f927cbcf971f4613047cc56998b1a161c83151278b12163c2ca918ca21b443426684c3224d443688b84c522195a5e34286aead2b38a41478e2695270cec54950bf851a42fa75bce391d6e396ab49c05b0ab14c5e1479316ad23163c2c19056ad1f3dbc0b490188ab300cc2ac8232ad1b40ec857828b22895a2e8fb818aad130a2c8ae5687a306473426091b8ac9f1a74b274e41807a3902b42c58f04655a0e1a28acead031de4a3f4bcf867a2f3a689c33d1a254b8e3bc92e2acff081c1a29676acfb3c9414d902aa14b3c9c852828d20591ba63bb86e9075112ce09384b2a5c71894971567b84ea521ab3cc5d90ccd3f267e484c11f6959de3bd83a8aceb0cec1a28a9080ff01fc0b9558fab1e4b7696e86629e77100c79d5673a5e61f5ab38c77b0cc159be2d99360acdb4b9497d566b8ef61992b34c3b7076a1072b33c4572ccb2104442566395f60ce45fc51e58b864792ae0c18f2b814fc62018f2ea52307cc0fd80bd23ed45ce3058467086d0d7618981dd06b92d76352851f252123967a984492359235e5ae93f111ae114422691728dd32394374566180be0902b2fc621285159760f6854eacb714ac9835659a1f2441422090faac871ddcb214b3f81aa034c59f56578d4e1dac105834128624fd647293f4acab2df419b8bd8a1873e5486182f32025594e1078548aca322e4396564bac962a92b27c129096d4f3e9e7964f145a0d0c4ed564f867e0d044f653cf890628041a289d495fb0d0419d8afc96270ccc5894d9fa79e367c51653cfa79e0d0419d89fea79f4f3c241557d80be55f2b26c043013d592e1a18b6aac933ce42028f4eab6f1d643af95b6ac8f10046d356459ede00e475f56438ed6319ab20d1192256100488742658ef60e92129c26504a60cb2b1fc041007a3ecab1ec7770749453e791914f088644fab1dc4431f7158e67ba82f7201d58de34982deac6b0bd47c8559f95320cec5595465ab3e51928cbc62118853a868bf8ea10806465a875d0eb20ad58ce8ad913f080e3a1ab18c02105c1559eab38b78ac5f170c1fa56238ac6588aaa7d54f208d007600e8019001e09248fc8072a19b0bbc866562da20e3e5417b90c29a3f1ddc1038d1e957f2afc1a28c9cac570d146405629a32e470c2028ea08e77575c39d56278eee5882b12c5b32109579e1a2834114fd543e1a08be0a5074a0c2e1841c8ecb1d943ac87630ea6543caf396238aca1962b10c7711a01587e2c69532ac3b182c21d561b8d261edab0cc0ad01560802b0bc00f002203aab0ac06b07f13d0e36183d91e86135ab09c60d0509584605b8200ac1f0bd4876560d880e38d2b05c76b2c131484969560780320fe2b02c5210a2a2e5ab01c60d050558064368816abbf052c36183432bbd57fe2ec91c8abfb018c0b055fb8c4618945cf55f98d4a344aafbc6b52399554e0a486c52aa557d64288816abe700741fc55f1812e054c1a48788abdf15bc2ba8658a513081c3bb94310a460e246a488110e8222e494448998a6a4cb438a88989a2705243628d12aad70cfc24147b1aad61ec26a4c34527ca1a9c6a455ed87ce1382af5c22704560ca2af4c60d29a122664388898abcf16ec2fd55e58ed61a9437352cda59a05b2a95d1532a564512af1d3ab2a42545aaf0d12d221e113c78955df82661aa468955dd84860d2cabc55db82aa025c1a78788abb31394270815d07f1575e1dd83b709c157562fc8704aba7214497355d18612416aae7c2f7201550660a58a0d27ea1314a0c55cd8e2a06542795041a082100c81c55cb8472501239dc63509cd1bb634886b68dd31bb439d86e8ab930d3c80455c38ede570aae3c19d039557160758200a0471dd4354851d2045570e2908540ab83124428655bf88a23cbaacdc4e72b361382adec0b3050956ee6528c8f0d522e3aadcccd10d522e7a9a1d32d26864dbaadbc50d03e613a2426c0d9029a2132adac6ab090556ce388835aab63231445c95a290c7148c1df81330d5656bc268886311b956be29186ab0e6d568e35395a2909b0f64365884ca047408c2a0557f8ed6) (q (ReplayFast.packedGroup 6 0x5e2c6fd87b3043e1fbc42a87cb0f120b4c6a294410b7216dc1ab931510ce4c8aa58d4b1104d5e2e34385ff0b1a0eb4032821f0882112c6f58e05016213dc21c84651bc616e43e587b38f661e4abc4c575096d5e1e1478d7126e23684343858d2f0e0f2401a82611a315e1e2ff858d075a019410f881d0f9616cc1318e0aa6e30ef414a81388a7714ec9b85785a6d20b8a6f3c76d1bcd5e0e2b3862aaf03057c36e8243065d5dfe26f83fcae330dcc38c86b8adc7519457b40f9808a5c62079c0f303b203e2375c7731026205446288ad2dc61baa3e1c39702921f0abbed0550996416a42fc1f103fa0612268d2d309a2217c442565f8eda597ab86c5630ade1ae296ed2dd25a10d761c1835cac2323449b752238ef2488aadcc28101665842a3fc6d30e094dde3bc947f2dcd44363bc93769f2f44347cb4903ae1a56d4adc490192062404015577baef655ac569577b86820d14540577982e24e4e1039392aeef04543c45775954e2f3419a8b6caee717a42f7857eab07560c10057718af215ac3194efd9dbe0a2c77e576f8ae615ac2fd576d853a3b3a609c38b06fa304abb5c22d208243741798fbaaed316342c3859123a13f962c38fe4aecf443c89284c31f354d662109358aecb18943138cf2aec718943138d02aaa355448b357618af215ac315575f8aee15a4315575d8ada15942fd575b8bea1dfc1a58704a15f1b4c1954f35973a0722768c09d03111e2e76890af20760a3479a423f8f1608fa07fc0ff2c995d6603e8045028206b491257579fa6460c26191b8ada3081c10589e8909b191442642d18b660c442f0889b24061fbc120800b05a1015602a96d0a0cb087c8325755815e49a2ba9c5970cea18b2b7cc7710c465be498d55b18ee20d0445f88132b622042956c76f255955468ce84c123291fe6050912f224a1304262910f25aa3e6a1aec33705961b14388835d118255421aec7f910060d72ba8c72f0e861982ba7c19d042a14ac0e6574d8a322382b9cc08102d91f1606987c490e31b44270486790e2219a0d2c1a52e715c8e0219722ae9702d421d574982aa5d1e1088184ae8b5d04397572fae6a5cbc2855743834e1c7c1b9574191be206454d573f9c02130c6ee573d8da2491ab9dc5a507995cbe1dc859f2e5d5ce60d0802aae6f5cc47034f7b867a3dea274c1fb09d14c9e0d39326ae6b1c5c38d857ea5af164496b40038a6a14c40015733898e381ab98c4cb1ab15cbe303857eae5b00ecb909245078918063368766815314d429880a90c0210bab8dc4272e361492b95c77f2e531b4437e4db7853236dab93c0b1019510a61859564800720b49188839103a10a400183c4ae4b544427b8021096d5c8629a85312e411496298852f0a494b5e26083c725ae14c4299868509455c8e058802a915f14c429984c10d0a5c8c45745258e521492b91d2d70945109e29a85310bfa109a1eec5350a660f72b90c0a508510f0e01f84c307865c7e96b971d8a6214cc08984a4ae3747fc43c5719823e00aa9e2c05d07bd1e2634482d0811302243c453838bfa10b26bbc5b300b620746bb920327891ec6ac8938309ad0ac606c82b0821b043c08681110f615c5e1ce86d30ecd12a605d84a8ae2b01c4b8b45e78bda179c2bf51d98da21bfa856c0150046032a854d1d9049d4106b8a830b05ea3e22732d0a9215a101473250319e5e3ce42008f4e9ca7394c8189040ae2f172c1fc4e539cb239442008e52a7830da49e057159ece0bdc8025713a6d20b72addd5bb2e2356d45c186a719192746b8889b913a21aa449a5711ab6a26dc353892eae1f3f5c7dc843f1f8956d635295b48d331a6434a8766ae1b32e45c986a7196d3d167a28f571e6e38847a54bd797ae0d7ab85c68f0d1a1d9a9fac20b0eee4fd41d457098b4e1ae2b83c70f0a321cb2b82c20b100b0e2c54d435b900a0d6a96cc20b06fa2a6a6d8c0d925b136b66d88dad040159ce3be9672ae07205c4148bb8ae031d1c37556ff8b2e17eab7ec6cf0d9a15fab7dc3a903c2204c3dd93c2a7bb082c19c939327b95be63a1872eadef18fc46356f58a564a92a08c20b28215bce892912f0982443ab78c6c30dd55bbe1a6930eaddb17cc8045411a82203dab75c6d32a6d5ba60a586c30eee0ea440987bb10d223148a09403098a1b9aac9c14b2b254f0e10293c28f7f1efcb3b56e78ef22ee2b72c43308dd5b8e3a38666adc3431489782f520315b7e26e806f07f55b7636884e6895f12bc28656db809e166c90856d98ac6159caec959b096e006c1fc56d787ea58bcb6ac5c70ecd3036a178c0cada749cc0e556d18b524842b67c7810a9d5b3609f813d073e0394100819926895b2e94582bcad5b0954b5656c9841638dab63c06b07ed5b161a491e8ad87082c54d4c0d986a0dec60656c184161dec9908a9aacf31dccb3c42b18c8a4db4b5482b0a8c314d41cc864528c20ac27a1c63d0ee6176433388ab116221a47a156bfa82203d2b5ec153030542ae01e8233215604d29bfc59923e317ec2b7937e9e8721447a14b65a3e20e1c1be8b64a3e347c45b84fdd9fba463aaf9c5732be55aeeb5d8b6b07162e3ab5dc387071a30d2b5cc63d1c6d5ade31e931aad6b0354a1656b380a64862b58c60f086d5abe9288f4124155ab612b8182ad571ddcb39c20f2ce55aa642887eaa6371dec98d83a2a88f) (ReplayFast.packedGroup 6 0x1d3c38049678b72598247cd0b1076e0ed420e82630cfe5d7c98b80250aee0a141ff82bf004a15dc858975f262e0a141dd83b9050e4c9cb2182a905660ed41db88f912ce460c845919b20b24fbc763813b2a2923e61dc89a3132e27148ee88f892cf1894311899a92c315dc317495f876a0eec4aed2b9230a3f5426191ba92b7161c4754959928635ac4e049478c7e4b8a253c4a712cd249610680f4894f129c3138958894f2574253896112b64ea44af85150ede251c2a08885117224924adc4a712c21dbc4a3850f12ba256c492c72d0d5624924b1c5f50dfd256e28784a712c21dbc46e88290a81254e106890da7924b4a0f2c38503c923ce31f92de894f5e344af895912ba129c23b895b084211f4b3444a7894e25644b1975f0c4225741da83b907765d5c0e193ee894f256447989632ebe188425348f3a2e211dc4ad44a7894e02fcbc6895f0a362f2448683b9235e10844ad847708f211c44b188f312a61db4a19978b2ddd251e1dc83bb0e22251abc9c67b2ebd59a64ac83b50772254c1df916e97930afc5e444a7876a0ee446b8958885b129c21649bd841a4b7a4bbc5f92cd125261dc83bb12924c9c4bb493f876e0eec0a4814b127e35ac4de57919ad624e2a14c62328515e3e3ba85409c5338b47148e26af0f18f4a5e5171876a0ee4bc6847d12be254c210851b2f0e45c2bc5c3b5076e467c201918897930b045e45787877e25725e4d78712b2590c4ad89630c7a23ccbc5978f11622f22bc7c0d510a24c14210895f2f1b14ac9d4578b8eda259abc3d64309155df610c96ceaed7083407b87ab11125b9aaebc6d12bad5bbe45887ad01e5590e32b9642928f251c387932712bd590e1db83b901d211baae3c1f303da0732ae2c3b5077656a2a72d4e50af615a41da83bb0d6256a68da917f0982471aa9dc3b7077653ae0aa84e29ff33fe4850d16121420a3c8144ff9a9d63fe482f552d876a0eec8da917f09863f3aa75c28b053242eaa72d3a929ca270c28b8994a9cb4ea428e851113214ea60ce93a8a9a71e0ca0551698a46145c4e44e91a30e3a442029168a163040c0128017019526a607490b0927724ec6b589a8a97f0b0414254b1860e402a857c34b215d51b62f9972aa8d34cecb5981caa8bf1b0c1a2940329ca1b9aa2dc34d271d512631092dea88308449f0504daa5a41329fbc2112b8d2d761bf8b5c86b71c441ad53d3a07a445c17f8fba9f573eac816830b22c940468088307085940468088f7705e23d82808c2ef061240429dac7670a022c329cdd22503954e5e1bf9428a083171c36894769a6f410469b534d84124d32301c6030c0a1d9a9b8c149067a4fda9a6c0d90c8a4ed2991d6192b894a1e3559286a5c33f547b782f51f194ab618082f922bd4a1e28f92ac9c0b5df47b74df39be6381419c833516f1494681a904f09863dba910c1591ae1449e34884b69f271d7c3a987049c2f449cb21903b0b0640e2707d0570dc6416a705d53b239138165438333156537ee10896cd030d37ce5ad8a99067e2f526f5cfd3099a47326f1cf4709823d4a6edc5c70da20ff26dfd4590ab536b601d8da18b0e16cc76645ad8b2a16b26c7d21907960f326c4c1551ae31b442724d69841a56a26abc72d0cc3496c33042d18d0e0bac1684d458dba4e5a69fc407250e531a69bd76b2079201e38e83768b6f0e0c16593b3100e4e9a24fc44f0b6e43621d9c05d076648c43c3849f2899228e23388a29a33172c12a9251049d342e00c80112871227e44f85e09a0b1194b8a4b698176184c1424b0d8d3212da3dcc0b508d210e23d9d4d31a451e262b28dda8e4f15bc2b385fa8e4713ecb5846af8cfe1222356cd6908ca4844007801125e20fe2342c46507f117fe2d286b88b6f537c14d900a8b6b1a44277c4f7096d129e17a830706163e1a216c42d05e60c1486b442d9f5a0bb47c944138432054c1a49448875b1b4cb774391a5ee03ca1abc3392d4108ee2b285750d7104de19c8b0c814708ec0518e0f026e35c2169c0b1079d07fe2cd946c8147028c6e881ff25c2363c0518dd1051a4e6c69b423b8146537c6e841ffa9be35c209ccb6906fa2df2051c0a303fe02fc0f881f728aa0722051c0a31c1e4d7c09c41ff8146383c09c945b1a6d04e66b880a31c1e0e7c0ff81391a6e4f4c6c781c1051636fa09cc0a31c1e4b8409c41ff9ae20ef468582971a7d04e61468d8e814704e40518e17026e52746b84137826e0a3c6c74139826e363c14a8d36826f51546df945f053a34da051c0a3099a355c2638e05026e070c69b4137814613346ab84c71c0a071414e8dbe814716341d6839b073a0e7c09c8d8f1b1237ac2fe844128be34dc01d88d5014a2074413882323fe1ee4452842d0c36116c0ff8d5701460bdc1848da11b7e0b742ba95ac814721542fe8065043e34141c8823b1b4251a46fd86850226129cb4b84ef297e1f2c35681370d86564c39385b5014508ee3f7821f0d0e04443e58787047653aa0ffc065043e34141c8829b1ae237cc6d086870f9616e42d985b70b6a378c70584131a32016c0068115032607fc35686af0ed61c8c394934d112d07fe0fe81ff03e207dc17582671b5904e609c9787089e112c69b81c31c0904e66ab813911aa52c49b88da08273355c2ff858d077a0eb40328d3702723684343811105ee52c491084410896))))) (q (q (q (ReplayFast.packedGroup 6 0x110c8aa44ed8e1e1dc43984311a1ca3c2422190dc845f08bc95c83b507760c448af902722ae44fc17a84c1125d0c4627681c30622197414b828b1df1197695c8ed905223fda276c22f05924ae44af9011125d0c460128577050a2f241c3838b126907e60fc876685ab0a6c813422f84461b842bd85690d6d088e95c83b505aa088c11784ed2032443c2ca8041062113b649783190052005ca6283b5077613b4a9684bf099245d21d5cde31e5d08be16a822f075619740e290fe8cbb4ae480c829724690eae16a83bb045e0ed411183192ece09b41d545db85363c4a1d5d2b920320ed488783b72c8216b2117c2690631088e16a857b0ad20ed41db8223045e0bb411882f305ea0eac2ed87cd038a3ecc7cd8fbd12e61acc37c8fd1080219723e6c1c51fa9176e11182f3046208bc16a83190052005c27694c506230ed41dc83bb221e449488f912923de0c42276c3b507720eec7d98fc11f8e3f3c27684bb12e90eae18c8029002e24aa188c43f1abe52e2111c2d505924ae418c8029002e40641119027298a4382111c3bb2572413c34482d52032088c18883ab20b60bdc0e28f6e87574ae447f83b7207e0ee482383b5206a15ec2b48577075607147b786b30df2415c4c085870b6253a440e881f0f96487c2fe85db27124162188d2b911fe415447a897485ab4ae40128577076a0ee41dd831105ca0ba417390271ede40d4823904f11fe045434481c520aa23d421f94b910ba2164a5787f510724164a3a8ff727a20a1c5e4835306660b52188c7f106320c443e6825711f11f3618887f125720c641db826d0fde1f3444d8d51207e511482b47ef876e0eec90187ef12ce5ddc8ca431186320c4412b8df504da422247cd2b907763f9c84385952eee351c6a647f186320ed43f8831111f11fc61da83bb22ea0edc8b383192eee1fc4906896711f1397e36983289beb4ae41da83b71fce42045d390849aef066c1b84d23a29210048ad4d1f822642aa4c0d03f0802415a255c5330a6212aa4bcc00d107e10ba4bad3a9135525ce2bd85690d72257a4b0c3b5077246948c2495b860e0c147ea4949aebe12769f7849d22de11247974937a18a0bd4897492ba1fe53147d44911869a0b7a47fc3b507764a7c92881c520a91276220849c91f3095c84048f587720eec82384ed209d12762278f3e863315ec01483b5076e0c6474d826b04b2127418788f52232421418882df21bd23d624e830f076a0edc18c8e9b04b209ac2bd802911ea100c887908106220b7c86c48f5876a0edc18c8e9b093a0c3c12c826b0af600a473d8e5f06220b7c738449d876a0edc18c8e9b04c6550c12c826b11ea23fc4888e4711f212747474911876a0edc18c8e9b0ad219fc4b048ff876e0ed418c8e9b0cfe23fcbaf8e4691ff23d41da83b706323a6c131954304b209ac1dd858f11f23a3c74f8e7b1cbe4b8c4b3829b0fb6480c71a88250f9a0f24a7184bb1c86070c75048f98b1e0ed40198403221e42044b392030f9a5a1414d94e305f23cbc7d981c1227d23d61da83b706323a6c33f82632a865d7c8cd829b21623ce2477c7ad2a311c0e14e907a893b0ee474e84412f263a92212cd77298d0c6647c83b5076e24ac95c831922ce3a3c81a8033084a08c4381910f094e0cfc1a088eb093a4602381c3b7077635ac4ba834b0692260c25388ff0eee081caef8972893b0ed4135825923ba443a212c3b5125615ec01482df21b20bd42129184863323e495c892b0af600a41da83b907761274823904f063224dc16f900b0596252427690550e06409c0e2925112e51c0e80582f1084a416a18cc8f925720edc24e903f06324b8c4958703094e0cfc8ee834104b2256c82b470387764ae48278703098225ca381d2b920320eec82788ef1a3d127647c92b906324b8c495849d1222348c17382f505da0bcc2bb8d1f21fe44bc7cd88f52a3644b414d870291eb0edc1dd8d6b12ea0b1425388f527ea260c4b7c6d32eb5244647c92b925c60c6424e892b13020b041628911094e23d41c38e97102e37d4414873d0c8a25bc23b965312f13a5e25382c511ea082c1d0833f23ba0d0447f8259064657244c14df581a6129c40b880f0f5a1f9c157828d2a31260647c92b925c60c6424e892b130237d4b218bc9057e090c4b7838711ea4774b5a863d05364c6a6fad2b9004a15dc14290b12ebe4c5a691ce97076e437c01480171a4512762bd8029002e0edc16f849d21be3a5c691cdf529ba348a6fac3b921c616542b485770f46209caa58df521d93a5e1dd90e71f1a23be2618972893b15ec01482df125615a4179849d0d724b8224ec93712560b2c4a482ed05ea0ee41dd842522be46b48dd84ed038a471a212c57b0ad21ae218cc8f9125615ec01485691caa0c6416f8e7105ea1ae475343199caa4f2473d859525c623e449583191ce20bd41798d1e863323e41db83bb1ad625d41dc8e9d1d3e3a5c477857b00520eac18c82e11cbe0d4c02f8949093a124c1e3881d24621e1c21294b4a7930eec74f88f9125615ec01483b705ce39c416f82e11ad60d4c4ba8949092625ca971c0350082395295cc569002e48028eec33f06660d0447f8937075a260a68fc331076e0eec6b5834b069225d44c184a71a3e23fa8d7c58d2a9546967a98443235945c61da83b9077645bc26091a4938b54c404349a38eae) (ReplayFast.packedGroup 6 0x23fc06f86e1044643142bd802905c2241c1db83bb1ad623fc89283b9264e26fa483c96f01bd2406365898291ff0cc406f857b0ad20c6413688fd8d72156a47dce3711620764ae948998c7e5844b3547cd818a03d2012c0df0052007c012801706321f3423e898112011c363bf89628d6f5a5475b4571880e42ca23dc77f058d11768fd8874874b1e04aea43958da60cb21aec6a906824fd2161c0351389037e161899b01be11ec1ae88fb0d4a1dac1d285350af615a435882c3076e0eec3879707072a15c470a88d308ba26dc449447b88f60d7428c80de88f711ec35b870f01bd1ade2bd85690d620d7447d86a51c2a0e541d2857108ba1dac29a83b707761cc446988930d861b1435b8d6b058624e235bc2c3131d15c61da83b70776554223dc57b0ad21ac41ae88fb0d4a11ea2a0c70d0e1622421d2c35d11f60e943528570874b0e94161899506ba23ec3ba85710a3e1504bc7888511725c1c06f45718586266a2a0c54101bf0b0c06f83b90776252c99389908a8323ec1ae851f2f1e221445c87750af615a4358870f0e6211ee95c829920b50e961d283ff06ba15ec2b486b1058623ec4cd898b0d4a11dc4cb85710bb2472a1d2c2c3131611c44b6435d931a0b0e161835d0af615a48b886b7072b0ee48d642c385865e341618d4708ee0d7447d857b0ad20ed435883950d4a5e4c8e6844123090e564e48421134d0b0e1ae82c311f6037c1dd83b9072a4c9c1ae857b0ad21ac44a886a507490e566a3839508f614b42b480250aee0ed400b83b90c66032c46b43958a820e544cf852d113123b6362833b0dcd226647d877506ba15ec2b483b50d62269c352870f1132462a1cac8fb06ba108447f84a7072a24c244bc0c5280d15064e1842113410e561a0902286bb26e41dd83b901be253499389ab127623ec3b58627072a0d742a08477133a1084bc991aa8a835d7c49a81c726f226d438785311792245c1cc88fc872b037c4a683bb07724c9c296835d8af615a435883bb0772037c4a693271356146c4e8854081bf037c1ae862706ba037c44b88ed127623ec3b5978d1356146c3888395262a21bc4698385277d0e56bc689ab0a621c441ca8421133a590c23b8917136a23f631f8bb091db225c1ae88fb01be1dac2bd85690d6227444d883b511da189cbc9919091db1c4444c862707725e4c8d948998a42110447c95c28a8315a42bb83b5077215021d2c3a52b89225e1ae80df0a4615ec2b486b12b8a0d7406f88fb0d4a15ec2b486b1074b0e944b04541a362462c2208633239d0d7647d80df0af615a435883b707761504bc6898d13221a941ae8d6b131e124c8dd486d83aa2f5a2a0c8fb01be26344ca8541094d0d7647d80df12720d7449645418e22083c5ae422f9306219cba640df93360edc1dd822f1ad6270447d89b90af615a435882c301be272447688e10926273443988692806241c6fa8de3126a0e960e1895e81bf26e416183b7077608bc6b589c10a663a5c47d892b072a0ee4bc6856101be27343ab89a70eea15044438883118a224c322891f17920e94a9b8906874b083c3ba834528310b0e28793a922d108be4dc83a5139a5e344cd9169074a2734bc689c911f60e544dc8e97128621b44d3899b05860de4495932d10e621a43fd8983138254ec4839579112e273c11794d2912f0e543b9889890db14c4495964308ee247c4e78f090ee622d444b87c110da260c4e0953b120e11c423c892f067a26249e188fc874b26e429f83a50a5a53921d2c8fb0eea14bc1618e9712560e549d480df0a1e269c2a088831126191448f837d17910b0e4a18e9711f624ac1ca82c32f1a4ea44e6850f0a5e1dd406f89a70a82220c447889310321914750891e81bf266c47d978d139a0ee41dd85610eb2590c06f891f133223f2161c943137223ec4e48e9d139a0b0c28b899a8587272416187730eee273c5e48477123e266c9a189a685870b0c48f83a51e13191431f89a708ee273a1d2c1950a623a5c4958395116a202c99f42c392560e54b218bc9134e0cec784880f074a082c47e82c3139e22644cd4f0990de4cb44cd4e9d939206544a18e9711f626e4288978f1106223c401835f1d3a2064750cbc90676206a74ec275123d3a5e1dc83bb0e121c542b089c89beb15ec2b486b12b8a26e26f1d53b13820ed41db847708fa269c4c483bf07b2459a6afd13d22a6451421f91609a9b1dcc2ec8f7a9397081cb3b493b91f60edc1dd893a936f1b0c3629791131d226631e8898934b5a7c8e04999841a35a4062937c9307124cad0493b8d861b1449d48ff876e0eec36186c511fd23ee47d891d820e0c6247dc8fb1306272c4cc89b70a3a08342a188890f5603149aa891d2c86501c4d249c7a45e365a4c1c9991a9a11dc4d289b7076a0ee423e8983077e5e344e3842122dd35364cc8d4793020c624ddd20104e126062b480250aee0ed41dc862f24d212723f7c0d50fdd037e1db83b901bd24ae1db83bb0d8624aa4bbc20d221925d6104960a92e71dbcb81970492b3083c3b792f3074d2526428880d08425a94980493d847236c249ac3b507722522497c3b70776052c0a4895892571b144ac48ff937635ac49e48f9aca2221247ad2231161217610881c903e6061a06fc0df08dd21661a78ed08feb1dc4a0847f187b24ca23f7c42126091f3604e89768cbb)) (q (ReplayFast.packedGroup 6 0x1204a538e089b9b0cd45e945959aa2165499a95869a9f18f43bc86649a8700f49b04539aef6310c553834316d914de61e85151889120624085370a7234ee6978cc1199614646594d2f9a5e147c2888cc49a67052ca0d4d2f997214546584763a0462e7a29ec5752f051206240853d1bde111c69d4481890214f69a88d2e8903120429b853d299e34ca240c5390a7a120421b8def0cf6111470944818cf612023adc00f1a9d12063b1875b1a5e185469984811a8637e421f8dde9a87112c2228dcc8903013c2b28ff5090254a2699cd331a86111c6fc4d3388a211146994d2f8a7214f492194a52162377c2288d2ea163112c2268d42a15b48641e6800f0ac60fe2853c52129813f8e06a93668a8f144c2a349a5934a41a4773828d1fc519e636595a08c0319e43005091ac720c2cb1a50879eb60a348605085a79a047483c83ad0281271e4e3944c9c2b38540ac84e2a0f7069c38f837506e62da4832c1d3264d408eb028b990a362ef2808c27501a61fac40b82af0e7a4b62807c5f50ab53fbe29092b29fcb0c2c7c24fe18eda1884a194fc18da21c027dec29520cd360690f8dcf061e36027bdc6212d4136062f08d81010d08968569771044a3cfe11493169e6b26840c24f098b321ae2781c06f29fd3bde3b686a706821cbc9a7944e9dc714842a34eb7939e072a750c211254e072274ec63d0c4a38da74bd02f05ee400a073c0e700553a260f081729d0708440f981c91cfb031c06489a09cf31dc4313838b2b15385627093ad0daa0b7a6fdc1ef00c247826c1cd8307c137d6039802a9293146c31e89489bc71db431093be9a931d7c3a986fe9a8f04cc19f814b2b2a0e8268cc52128911796102808124ae59e22f1c053287d15462f285510bc5170e2e196d497af48dc7634bc984b20af22bcc5791201005e00b8dfa81f3005c07c4ba7802e5dca5cec0172e5d2d7600b97229513005cb9a41a5802e06924e8c0171e69273e00b8b9c939b005cb7e49c9802e5b324e1c0172655270600b968a937f005c948401d802e00724dcc0172a09037600b80dc936f005c9a247b5802e1ed24dac017250926c600b93989357005c91949a7802e47e24d0c01723ed18d600b86348057005c015457f802e15fa4cfc5d9284526769a78734804f0e0c9d94015804e00540a0499b851e0a6c77149979d920a547f04995a0de0a347764991840e5a8a4c7c03b1db517ce2f9898d8da240220fcc1f703f1262e3b68a889313082c1d448678ee2219a48ec3851239260e3b8939693030de4808496d80e234624b2c4432e59250e104894292c71df4b2949618b8e5dfa4afc5951fc902260a88088895f083cb6841a1834212ba4a8c77d2d01253e05793c08d5b103435640e5802e0aa40eb80e4929b1dacad1494b841250624a2c3372aa51576020855c928714742a149418ee23522499c3432511244e2fa95c8893f436c24f8f0290db031431292588d670d14b39457d8c7e38da113c227044a08a4bb88ef3020642b22b5c7110ee24e5c436934a844f089c1158229071635dc489422783ae08a44b28945129e0df413a89431282089c1128fef045642442be856b0d6624cc17a90a69287075c1148965128a253c1be82750456250c8484945845608a46bb42278456089c1a58e5e92870b2c499493f87fa107249dc1552db924e67ba82e9201d24d644196e692631dc4b82491b81aa504248cd67125ca513a06fc20b0ef6037a48ac20b2ced244e4b283851289243e0fd82bc9217596c29589098e9e502a478c20b2d71219e1bf96c28e0f03549b941d783ae0afc0eb82c12ec2089411490ad262d15e643388e0845f1b2c11741d783ae23c438341d791e20b1c48489191226246c31285790ad618bc1128229002a11e423f81072be6243c90881d71d6d2426485891312122452478c9131212242c4788919122b4acc28e891491e319ec48982c511e2031449882250ad6008c2bc8229002a11f433f8477121e4844af9843b0f164134ab88441051e3bda498c2c5215924264858387121124ae3b686230e5d24763b694288773069c1dc49118ad615f435c46518ca20af239bc77728211cd639b87390e6920261ec884910ca118c3a3953e88bb1174a0447158cae58721afc1950e2a0d7c15287e5101124161b9837111ff1844a68466b8cd619dcb8548f78b6616242f045e78d9e17322bdcb6b18562f2c6168c350b6e2fea2bbc77127f60e8a2b4c0170e321c742f344a78b7241921dcc22b04521c7c1bb43b7802e07ec07180e7031603e40c343b58ef64ba218cc5970c55088e1118e83080a450a111c40308023a2206fd3212ced00a610387bf228100962c883c6802f4ae418c801711fe037c37083b5076e09b4134892a803f4064935912c802f0ee432d85690aee18b400f8623002e23fc06f86e10af600a4111912d122243b200fc3b90cb60c644c0899a802f005c00f890511fe565c253401f802e129c1dc88ff0ef6565c1c38207127e4e7409989b0802f0ee432d88ff01be575c00b847f063201d44c08471004a262c4c788f70296081499c9238802f007c00b8319123a027a497c779283524b6202910887730ee447f80df0dc215ec014831904460b7c13490c4925740648879119174e44aa48fc51d2981245e3bf94848773037c1a583b8920f39e42008e7c8777100c203911a8773) (q (ReplayFast.packedGroup 6 0x143c95955a3aa6256841cd85c32b420d9c7044c139ca6399414d8e2e97fb304c5fe83851889568614182810ada581a5f0cbe115862a3c19d8aa48c0b1814319559f8da205826ccc2d7071d2f866cc8339068a2f8255dd62b15755256612967318ed5246a4a8be92cea2a9a5f4cbe92921060e0f881fd0305565e82c960f2399508e1bb871928455656058846e8b3b16749b153f19c6a4fc479c558b9a525bfaa23c169288d561e21f91aaab071d7c3a987008e3b1c6438e8ba6aaf30e6c3b386d98c8e1b6288ec76103fa139a30ac7570c2939fe88a8e7f080644729d4d3a9231555d64e686fcaae3181c4df555faaea4722316c59f0c07180c31655318c2254c230ac6150db555760908ef4aaa71c7caae466b8b3e19ac35c53fb83764fea195c32b22194ed600c93b4aaa30804aa5c31f0ecd54fe0d7915323ba003c065553b89020ff2a98c369050554b634c9296aa2b2ddc3538c64a69b2c9c55b934d1899541614082830022159490054ff8ac642a2a7dcf4f0dc63d4a3dbd13d0f6d539624083faa9bb158c9b154cf8426072aa62c5c521510cae3ab836506553cee3a783769c63407c80082f71ec538be7178e31080e3ceaa5cc48107ed52be2b79296a7df06cc46b4fa1a03a4fbc7d04f2b9d4a460c20391c89c5f3cac79984051c5d38560e98e14a94f314461c851318a552962648fb0a90b3ec426691bc9b9b2ddc6e68ab08db31c642bf453b8a761b642bf53f9971e2b1419a8be2a6474c8c63252e1945e28a49fc8a2a85a3461488790d923020b4484050c5a5c24314ae7905a93ff28044ea833913fd51d62668f52a72f4e5c636528784124a1aa32d6491c69515e2028f38a8930134a94544588e64afaa20c20913b550a637189c6a8471c742bf5391a7223a92796cf2d1c693ee67ed8fb9080e3912a0cc6992813049c94b4be997d250227e2d63b1f893aee75c8ec508823aeaa04c33d17994fb631393eca8031334265917e9cd7170c1fc46db8db61b5c2bf439f8552075c1cf827906ce26841004e599d5639ac1478e58a7f7366c065816122a5183e3078766a7eb481c2ad4ff19fe2405a144c8a505114fbe17990ca9bd737ac8c153e18de21bdc3b351c1842247029ecd057206a100481f53c99caa415c20390349a6f34dc0ba8407200d4ed6010816082e304cc0b853a986ce08029c4cbcb066e30ca942d3891d0d3c3e7158f0d08063c3a8d0c06f250945ae05980eaa27743fc8ad86e322bd3a4e10881c89ccf119491d4e65a34245ac74984011d3115c6732913b0ae2399a89dc401080639aa742c9cd0dfd088e1118e8522754e767a7960d1e5d0b46371858505a12416057890505014e6e774849ca7331b4c37f539797b20cf455b539182d23f4a9c4c1691f513e0673481691f014de60fa81ef03994dae0de81b10401452e0279528a16342c40da806d0f693a168a584071d094da610892289f2b441c1858f94a6cf11bc2454ecd8b0e3b329a8c05b0b6637129a2c303205d29b658c8a6d068a2cc29a1d15301954cfe2fa877f250225bc2e2824ea67340242ad859f13994cd64e78200a65f0474015532d8b4a515a2c7c58f1dbe160c76e458f8b12163c7ac532b8426066c0e55271934249c2991c33717a54c8619d8482a62b06942845301817a00aa97fc2ff0606416a979c12102c14ba6a32959f2dc52fae625833917d54b961ca832d0b7a17ea971c6d12bb14b6605c80b5221142d6185915e9deb439416f4e039c063bd479e828d21693bd6147829b1de94b26544850aa5730e6c2b48766a53f0a64948c2971ea14316970830b20870bcc8774ed585e60bfc8624e039daa380c821419f8346067c01552898e021b3416f528589be4e428a4ce870806452292bc17702fa495c0d490b297d30ce41a28be8a4ef0df497a526f83de4cba935c39d02a6080206dc0e301b6123274bc21321b510b62168e971ec9498e9df92ff256d495e1129153136d495610c8155030d48f607282bca46b0acc5b4523388ca4afa917c06d00d208026c2c1290d3a3612912c4070b59485e026921689d713ac25c5223a55e540c25a520d8b224b223c9c4cd0f26498c0124fd9804205027e6c1a904013f26272927d02b205027d8cfc91fb23f342638fb09fb312ec25e8fba9f933f247ec51fb816e08028fcd55f18f2189c65151f7869e0622346c43b0872183c28446018b3e34d411d868d0d1e180431651f18da21c12781d68f1ca919be35891f10d1a1a3c337448189023c0a2e1c4810b85180624086008cd7120433551ef89025c4a8eec48126454706240939a8c07120430151b389024ed2586c481161946c62409440802f120400b51a58902560a8c5c4812b7145c62409784a2d31204bac44b3890212ca8aac48129f5272624089c8a2a71204b0c469989021a6289ec4812e15446e24096d6a1531204854510d89025c5a884c481244919be240866e8de7120437950e589024da2871c48127b1436e24093e08f6b12043da41278902049a4d8c48113610c862408320a18312049b550b3890249da858c48124dd171624085c4a0d7120483546478902191a811c481247901f6240807c8ecf12043b3420189020802709c2112a0e061a704c4811e060fe26fcc7812e5137be2c385de92e31a4c4b84d2b8066500492a80331a55377e010828693af275c19989da8903) (ReplayFast.packedGroup 6 0x3a415e5445a88a1072bd2c41d08e60ff2551c38b06fa2a8a7ffc6db06513ef67708fbd1ffd020e01a80829fdb0a4c14c8fecaf47040c8a557a18206123abcfcad10c462b52bcec62315f55836306861120d53bbeae98eef1e31426684c901cac17582c785960d20395586ab08c40af370a74796576d820654a2b05cf0b2c165db2468d3ff11a253d2bccc815115a5e2abcbc5b31a7d4d5e06a9356af2b3b547cd579385ce0c048775791856e584a47ac8f50cc53fde7fb8293204d5e3e37a913d1e115e3640c83a6af0b0e34bc294f6af17188c33157858e8624aa956d2ad204e0bf482d4f959f2a404abc1d01921fe0c1c897577f8c920b82785cf0b20260a6c882575985be074c91050e796ce0dfc5e14c0d981a3222089c1110226439a8b3c0072cdd3ecebac8fb2a103459ca5a9080aef70e246775759a06a0bcc86c567da1d23f3c1799054a85f3ecc7e384bb1f9d4a7e14b8f58a2c759f48b15291aeb20fea606d4c118510e0e600838318cd2e1ea178c0d171d22665c38b7f16d62c045c588991701437694890dd253d5dde82c8fd305e643b2bb9c38525615d8602182572479523e2c485b3291d5d7e3b1960eaeb7413c7b784c520b5437614e82d4a00b413c344900a9de7164c8e84ecb9d963bca1b4c369071d0d8e18d8363040126064c0830705da43724c0d03d05e24012216c98108595d6693085c2a16307cc85856a5837e06cc10041a5834a1432a3fc1c1044d45f60dd81af040118563af86148c930484b5245cd8c9217328bbc07d02813ec68bb8fb1099645f2864c7810d693f163c0947e8eab1d843aa86fe9f3f3e7c80d82f321913aee75d8fc50892113c7d7424d849a179ab9ac60b086d5cbe2ba8436aa232e24b398b6a89df54442ba84eeac5758dc3498125824a0484b1582dcae5b182c21e561d8d72183eaf7913c8c17182c30744ad895a35c2440d61d11015ca65d694c116e15c8e11d951aaad70d14ab54eb980823ae2a90c74326954bc623292f12a415c663c086fc910322043b35717a52e2572b89d1811fa213348e55639807658e275cc039007a3ae2b85c7570e9e1bf2b82c4e709c205642da56e9897646ea819d645006e3b6276bced7206640dc2238ed2a06710fc2218eda9daf3b5c819844d209142c60f681c884b7096c8584e798a3639e21dbc1ef076d57e63b595f886af081c1ab49d1844e27424e4c21113915a5610396e89dfb101477e555d83fa55720b8c34302e11e4e01f87929bc7146c6f148ed8eee23b2741c2271d052f2632b8bc8933f1dcc4cf545f8eee517a989c69b2d2925860ab93128e2f01bc4b041a18e2e0682b81c4f70aca10f40108567096d58c61b085670aca58c414356ff812a023c04d82250055171611c85c492f30ec44bc56fd8eda355a11fc21f047d57e619e95f88abf066cb8c43b38abe0eca1abc63f06ad5be61c596f8821b0e5c086494b8eea252a2b5c37f0ad55b4e10896d2addf0bd48464d438b66350ab71cc43188a1a9461c56d7860a0c1c7d156d5a2fe46142658fb2accb319c61f852318a55296aee876f18d9114e229966525a545f625f94a522f9239647291cc938757ac4e156d18686315ab66c341067e2b8aa87c33f15854e269c483332a1d5ae61a0833717995a9e6648b99068230fa6e6c34506762a7254bcdcd2d4e2a141998a96ad4f0ce419f8b58951f50ec199833f151d44862209120ad4b049410054cd844e03720d1c02103465332870d0e11f52409c17990d2a93f33bc60c837f18a522fe3b8949f117d521628f8c44a52b082455351bd8a424a528bbd1bd290a45dc7d856a3824e2c3294ac76f252a570a47cc76f11f24b4ab4fc5210a3a316229dc53b0ecd5a7610395b1871256c2b4ac36505b902e605c8438818f031c064802aad1f0d948aa4e979d2e0e3ab45c77707455a26a0b84b52aa5171603285c4ad0315b42ba86df0c8d59d62e194e4ace34cac1c753efa4764fba6a3c2071a8d4d3e3b8872f269e4f92731c28d1cc559a687f9019052e3c4ab30c4b512b9594e82086feaca35a74b288ef905163b62b28c291052e3fdab24c59f0d61518606c94609d0b180474245dd8bba1e42b21c2df2a2558ee61c92f519651ac689e86b0ac7300fc7575635939e02f295cc9cd257158ae1cd8200ab0b39b472d54cb80de05541fe506fa0de3faa84ac5b32996373a834d095051e0a6483453518b124d42736d62b1cd9424e8499013051e44124cac9951fd53ff6147829b1df53bf62c48efc9c933ff472482931c9d3ff614782991cc53bf601995849de73bcc77e8291052e3ff294fced9253e3c8a777ceef05263c2a963c563258d58ae1458e8aac335a2485c5099a1320a2c882506fa0de0a2c83e56118c220a0ab07cb9929822db2253c3af094d4a468ae929120b1583614b8f18ac170a6414d8f0aa3c754c48864f1da3c63c72b03cedd052a3feab02c281276a462aaecc2850aca4842aebd3b5050a1594908800f002605828f1c44923c557568a28e8b080e458aae9d5d3053a0a4484c55d3a20a0a5484955519c5e15c414a8e64aa974414785844f21f10e765b692f517310d9eaa5839d2a620d9caa8554b873a0a0c8c586112a95573e72a829b1c69428e75291c920b215648cd4ecfad4e3b3c14a90a29d9f3b3c1478eeeab9344b42ed9018ab8b31dc9598c24ab73)))) (q (q (ReplayFast.packedGroup 6 0x622772cee517113c366128c7b06822dfa772cc9d068230ba715cf171e1a38ac7728587006a435e02d85b3252541b66d2850c9f0f0804a9680b50d192fce5f9848316ee0cec5ac4ef9941228ac1a08a609d2328dc5018341143d3a162418b7106762d5a734ce6906060bac7c34e699f5a0ba486b4e0988da38226e8c0d326e536ce24082011c12038c0154dad89020804059802a97e74c8c199834117e51b6e36d930e86bb30946388a3118f631cc1ae8b7e93af4e244eb4d65a5ea2c1662196b916d92afe05991fa93af120c5a9833b16d5243eade93a880cb19ec03246ff95c62aac1a08a828be7082c9f140658cfe019437f85f307fe50f423b906c900f275c4ff45f380ca2c1437f847d0be51d5648783948dff1bfc582867f00ca0b143aa8477100d26ee7328e2f08a2113c748492d8736505cb9a490787ea0fdc2b68d64900f0ffc483939d100e031450a490787fe5244403d7b91d351d560328b0508fa37ba37fc67f04e21d54032867f058a09c4a2486ff160a201c7ce955b0445201e23b83ff0f275ee453d46ff960a19fc032878308fa09c46f7866d293a4e622f9c96f0cd9121e2b189ba877724b41dd890686cb0b146128b29146231ec3bb879283e339ec55f910e80cb07c40328e69090e1dfc72f83950da6055c37f83652951019673484870ab6121c734806504e208dc0078807046e003c2f94d0f9cca15c41478e52900f36b433641f1890e39a42ad84871cd2343c3aa9459100e07dc0f881c8900f121c33888069b5b402474d8a8f8d9e469a403c77f1b651d56a4e855a8cdb50ec5478aa5066a2f2a032ce69090e19b4032436586ca19c4886466d8da6397c3bf86ff0b471a4cb84827080cb39a4243877f058a08946e88d0f00ca19b4a2a85a324020b041c780110026066c9e88ef5100e3a12032cd0f1cd2121c3bf82c50cb601943aa8dac9cef11a410040659ba2343c73484870efe1b84162865b00ca36b4a4e804d23b2442a6e8c67b1a1e374473484870efe0b1416087551e222da477747559b360134a4e80cb23b21d5400c80b102c23be484c4dd18cb639a473b82c117fa41ec32d8e691cee431c1c6975e80cb01946e84db3a27a5c22687ce6904e101960328d0f2f2e36ca885c0cb00324fea881c38b2595431e62296731995424e3b89744a1030db4bde5073ae8614b2836c77f20124a0474d86d1223517ce2f990090d9e5e927cec5710526399278cc2c50cb6552c73bd10321f239d420390729c933924ac24e738c16216a734c5f5090d37be78c95e72a1e120a5f0c0ab2b292f5ea3a8ebe957f100c88c498997ae52d2243c67b090d20be55f8c2e8bef28dc1a289dc890f262413184871d3639dc58285f714f6536c232849d0a71121e73b8b05131217dc162865b17c20b04131830f2ad21274739848716d2116c2328e6920da16cc6e787db240620bc44d8def21013c66b258c329cef3c644c4804d04c617dc1628e9b019600647ce95031ced3e7653d8b049e3326240268b050bee0b145f095030ce2121c0658019016202ac2378e7787f6158c9324b058cf62624131865b1b5a262413197bf160924b6889892d1ced3be60de9152960b2624131804d2125262633f82708f27262497b95188bef19ec2fb4763a22244cc7ce8793218d17de3b18ef90bee11cc1608379058a4f3c57980c525ea2c14290912116f92bce8918f1915e62ac278cc343067e319278ad1491e2a113422791309e2b3c642258f149df314e42fb47638ec6442c77c45f7a21617dc32d8daca37b4f7c1ba96b08ec711cc8858ee9093a14e43b15115987e5a0c66447638bee442c2398ee90cb60ffc8398bfd2cb246f488a86690ec546f632d83ff20e65964287960ea22b440478a829d22613e1617883091f09442e2fb8271009a0b1488a80cb0032442c93285632f49448e2418b77068a2a12582c20d0a8622243d59355280e2c74538833f16092bce1a08af2a2432adc1a18c6ca217540c53d5099a132442c2259120a22b17dc138804d07fe424e162865b019602c48495099a22a44c421f9122a12744ac73d9075221e44b488f80350b6611047665073a20639d487c9073006a36827f6c6270e2246f2551d0991fda424a54fcaa3156e0e1454f57c1958e4ca45375659871a0e1c622554bacb25c9caa557bfa25639ec203910ea5274a4c2ef510ba22211148855149a22a44442288f0c9c7f3a041858e3e9beb452489f445d8102117205ec0bd137e37d2954d6b30311430695490c12515556e3c1955aaf7b184439057bb9cca38bc14e9632af735c54a6d57838c920b7a956d2ad2f05532ea65841caf6f468423757b58382089c73e41fd83e207f40c557b3aa621d9a95ac1ef25695ec62df94e49817302c619927719395ebe96a818884fb09f415e56cb8cae26a407496caa4f3034c93c54dbaa060fd4a8485c706593c7e6d594db0fb6031478f57ad96d21272bd3c3290e2e0c9a6add0592aca356c6d54f2f85363cbab0cc6572f4d469e36883faa1730ca48d083269b5b39ec895910f080e578483a912b1e2636b4887509f8882469a77ccef9213e42e4148915ca13f0a7414a909e9df33be47a882931e4539a67528e35052a39a2836d06d21160a547754ff79fee586414c828f213d3fde7fb9058af5747246dacdb51d495ea672a8405207d515ea2b8e34af4f) (q (ReplayFast.packedGroup 6 0xd14b4a51f18f0247c2402c771100909f6070827c895b05642564bc981d22f22115c22b265d25f611282c512f926ce11282c513654c0600c96349b070ebc6c152b98efe4ae297bc1af27dd19be2cc866e9def0e2477b4b9d8b3e2e7295dc7592d1d4ac61c4934e9eaf1b549504f499ec61aec8ed4bcf868a2f3a760cec11eae13147a452a7ad36393a93bc9cf039d091e12382bc9d0b0954b0c82c69b7f5e443b34381870e0e041c68c04976b047435d8fcb05b5217e42f8bb4977b26a416344df89be0802286c50d0ecd2ed6939841d284254ea5acc243058d14462888dbf17592d3e0258d9b028115e62bc851116ca3a147804579a54e2d445a7967316ce2ef45da857916b12d3e2418bf3067649dc5a752a79d0a5ca294dc3492d793eb61a482de9daf1474b3385488cbb52dc35d815323610bb632e82ed1dad3e56121950289831304b4b4a6994d2120a7b1cf631ecb3eb47ca93451ec93e5617e82fb1eed3d8e7ca96d7203e0c247b1529381264996046802a8a771d4429d5237841a2802911d2f518d13eb617f82f906023eb290ac24f04e139a6734962ca3f71d44b2e51e5883a11c41fe51dda996062a8ecc4172f5d29a66b2834514d1473e5bc8345150d42d632482da9e8f42d44ad95d11edd3afe75f8f53098a3d1a8dad1e509c1469e12a8072a3471d0c98d50b59f5242d48135151a2a2123a8bcc21903092d465b08b7516a215e45b95175881a4eb28b8cfcf238e13148da516d9c56477c0395159ad323a9a8a8c40d26cd348e691913ea29b06dc0d590b292bf004cabb45938b26257c81e858520714526052823e9f4b3e9418591469ed71b140a48f6a86230e6c16d42ed860e0bb41885137a2d2072286fd1512971436686c840321bd419683282dca24702cc03580eaa22f3a9c2608e9ea1a71d0c96f4f8da97a1d0c95842f185e2457c7ea82ef21dd38ae1138e2b2da50bc6178830905ee434a178cf8d05e23ea2888c7750dcd442e1878350a1a31e04aba46038a96180a812c035007e38ea28ac515191d3c065b892bb175904ee09d8dce86df11b420e432f9fb205044d3811d065d07e618d831d06de07e4100465da04a3c047ee84430cba0bd486840e781c6039a873c64922e139dea798e76a19f41dc0c2504fa09e130482d50bd83420b6a84cc1790401197632e8f28a0ef06e40d682009f770c141838fba9fb300447ec43eb87d611b423293009e6f3cdc8ac4fdda042433c17a91469f971a6c9ef4fb796ee2d645848a8506ae2efa1b7c20106de5dfa7d3c9a7065d3e7616e842c9f0f1bac4e5459392be164c2c4918e9e8b2dc45d796b717413c36b009592972f2e5cad44e81a42a54326dfcbab0a262e4a5cbcb97098e36fa5cbd6e9230914467408b970a222e62643cf0d07070e0c1c4837b183d145628a8c869e6f457c263913e9e335dec6294f0da1ce2dda74ac51d2909141e0ce85069d03147428b8bbc9c57073c0cc89b68f8b1aec16f814f03090e661cc87c49bcf18f46f34ddfa46e259a3b0c7611bbe0bc4a584ddfa1de0bb482d4761a2be434c17a90268a771d5c3af87610a75049609282de9b7f12f48ba4d6595fe2c941a18a6a97e306d49a149c5837a06c48ee437f86fe4bd2496c1ab254d243e7ee91791f9613047db47639d2a468c8b68405231d1436308836d1bbe45c20c1ca890a1901960c180650ec6243c6df8188921f09c43b1c5f5030507f62208fa7098645320c1c67f2216448c032910b03060ffc108867f03fa06ac0e0838f073609c416093630ac6159c3b194e50d0219c48f486df2f6655423b1d10b03fa19fc032813d027e06ac13893630aca158c160838f073607040c183ff04220b1411281551b66243caa841fd80ca442c0c1867f0ec609c49b1856307fe08440fe926723c25394bdd476380ca442c0c1867f035209c416092650ac61594a6883ff042207f4b1991e129ca3e721b2cf191d0a0d041998bf0830719ec7158065058a060c35a83650ec656ec4968f0d1d2203147ad8f5708963cda496c13f04220b140d480cb015649ac4eb476386ca01940c186b5027e04f4715821108fa47842398763138a0de40d5838f073624b4957930f02a6488c1b087510ebe4ef47c388d712065a9c6978f45239e0a5485e492d873619fc5f9827124021a0433885630ace54b436f892d11ae35924e2c21123d6062a3b1c18306ca19fc032813f035209c4888920086cb01940c1813f1c5619fc0b182c506ca3c54b93909886cb1ad44819139222e44dc83b8e810b0600d402d89c4830738ac03282112d7a0d944eb80652536084495392a306f2053c0c1926f24525af423e86b517e64bd434086711e3254b47d84365858a0894032929b042238ac95381cb017e19fc3b18271009a268416080b121320d92899cc2918e228cc647870718fd1d8e032929b042238ac95381cb029e060c93792292d7a4a8c23e84730d6a0e3c34086712a5a5574b408fb1282e1d8c44e94a7213244c6b398cb2a2474d7c1385113acaa31b2715c67b0cfe01941388e2b221606b49b191118ac608448f4911113ad442e0c480649e333a145e8833718ad38ae0328e2b038a0622715c65b00ca058c33f910b1c560b0413882111d4204fc0d693631e321594889852d08fa5aea889d5d3050656f4935907aa22347840fe841d09025e92885c0650386) (ReplayFast.packedGroup 6 0x5ec41dc813f0112080493581c528fa098c15f82c507de502ca0984790d2a1d3cbb7975d2b162e5c98a843711ae536a35dc4850b2e11bc5b494a687df09ac1628097042e0afc131813d28fa0de40e280fd125a49ac04483ef027e560c2bcc4850b2e11bc5b4931687df1c9c35d9297172e0d94b708f0081330ee4041813f04d6098c16280990b2e437404185f90d6a020c131826b077251f41ff85f908fe085c04b91e123d2071416280fd08ea04f412c82bf02c61e147468b9706ca34aa1dcc083012e54ea1b5d4b12b8a1894ac78b89165e2f74617863f06662462041c09701050bb609e83ee8107040c17683b92d660ee41768217010615e407e836b01124784b8683fa86d7085c0bc91b1040206ac10b82bf069e097c8c5836b1d9515e604183b9027a04fc2bc885f24ce47a410b82bf28b209c485485630ade23f4963457992220372041c3b905da085caf882bf1cfa5224041808923c209c4a6e83fa810739f41dc813f027a03f410b82bf2be20bb40bc825f0af246c4100918b042e06ac7158059033a4ebc0b182c501da399c04192a10a7a3b2a041cb9716ca58cc0418b829cfb0bb41dc80fd10be39f42ad821723c2499c04482bf2be20b147418271242a42a494c8d29172e3a6c1b28f159e2a31c2741c55b2be23bbc9b14e7d838a0b14af8855b042e0afc04486bb23c23a0c2958479270e39f48de8f351d365aea79ac55b2276088ca208c7a9ddf028474d89d69cfb39f49978e9b113347e444c4e83838a156c8398e7d265e3a6ca5c4e7da6c64d7c2b392990ab654147778b65290a5bca42fc13d027e085c0bc82550af208040d5916c8af30714a669076877347dc1dc4433971e2e2c3108b7e8773085c0c28e8303120de40a9833124e64c44a1082ed02c60b1435a825f0c620ee41e68d8f0ac616042b394e50f8a50242198479218a15e4a6d97651e8915e68628fc72eb6044c85544338312097cb6986b50a1e43c21dcc217030a3a0cb6982c52622062412f86b506f20cc4a1082ed077214ac23c84b32a12257474d90f68773015cb69863103120cc493994210f0a1214296838f07721c7c2198f3485db0bb410b84750af2217c2ad92cf23ba359e2b1856f11f9217e1a782ec8af347dc176457386c242d21f7d7b51f9a0704a6642ed842e0bb48f08475057e0fbc09f857304e24afc8f4841d24ce50f22b9c475042e537ca6543ef9da20bb61a4821708fe11d42b98179020603f415f825504be41dc8d88201231642d40d5819d24760bb4206916c85db085c715805907fe058c16280ed083a0fbc9c085790106359c7654083972e0bb45b280828ae711d423f8349042e0b14988857329be103408182bf2da6143c35a86310f0a39bc8784573842e0614741847508fe0b1420e885f0ae639f4b6987850b860e3c38f852ca09f413c81a553b84d606222cbd7710b2d1a5694c8695282a4852a2ace472a860a6c9f8543d842e537ca1e920ea31f170c1fd50f7991630a48c790f6a81b15bcaaa940c9c6705e47194433acea10cca2a552b814a4e0aa88cbe5196e0cec61c50f7ad6e31fa7efd09121ee419c1798fdeaa1f16941e854ff8aea52daa6dcc71194e32d46578f43196d52c661892f51935507664f92f518694c86b8690a89c9f0a7472751918d6e1e2c2038ef0a31f31c43128c8a9d1b5024af7952c9c67015c4df436b858a359a05bc0b706d638ccbbf4e6f8c9252c24c0d7691302463c2c5918c9303160c2c2919081074c844c08e6f01060bd47464e6f9302020c7375321a042020c7274bf786660d045fb4d2ba0ea443c73d8d2b20312d6e9908b5a810700d4a0e80828c5f112cac345978b2e18ba304d6692ca2275c30497531d35532e0c4826326c6158c8ee4eef84c65414b1989d71ddd1aee35d856726c64852a5cc9d72a2152c6bc195ef0621529e35b878b0806380a68ac3031a295216aa889d6a8eb13f405c5455893a3a6ca4a5445a1060af4b0c962ea8833c74a95543da9fe09c2a1dcef10d6e101470152158ade159c2fd9214a7f7420c13850f186620b1407690c5214657ec87851ab8b1216142c19066a1e32de4a608bbe8a0b505c94582870e361412874d0e9238e0bd482a4ffd88a2111c8d546eb8bb21baa6ffc29d1db918be3178dff2ae13bc677896071ffa3bc2779c2332d0a3bca7ebd05f1fae0bcc878534b895e4d2a9a2c4af268a081451553ef9bb606b42404eff851e3bfa9a2c4af26962ac284ec76f0a913f76147909c873308141cc4fc3889611047e14e15a75a38524c0c9811fb93e761c78f9c9d2b5994b4f8e95187114de29b852126893a5674a9664a6970834a204ef587164d2a188c3111de94f5e677851b19cd2fc60258bf0a7a3195c24553bd944a59cc52653898e225dca549ca9315511ece3d98dd69ce33a9c73882f51ca94d9e7a98f0505ea3b6266dc52f0a6614d466d45c58b8a093a9a7c33517b14d1629b851318c148de91b8b7690875114032473388b21ccc42188daa6872db44158b98a5734ae45d68bc30a462e6295cd2b91726147c5cf52b98a3a14845d950d5a2be455c2628fa8a0531e043824cfba052435417391008ceb19d499c4ceb8bf2156a5f5c5130a4233aa28bc51d0a2e148c67d45ed8bda4ae25e7cbcf17d54cbe9eb8f62a37b3ba48de424d8caa0932978c41125e14aee3a792baa647))) (q (ReplayFast.packedGroup 6 0x44743b384f92d453b162a7878309113ace7fa83d32da51bae37589149d2f09640324e8d911207849754e8382964f0a2aac2070d860d142aa4e8181a618fc2f24e7d8da60e92737c76d0c424ffa733d7b92759398e31e8f7a9c570d147c34e29840a02043bb83452df65042404c0d5247220243d24e0381aa08141a2967f1b7f5a8440b87ad10a2551c07a4d798c0e546a6a1d5eb06521a4c2bf4d2ba78236fa666ceb31d8a0a3c7574c139d7258e25eec33f13212e565ca8c3f040e2b3a5cac20f25292d5661f8acf067e2e62496c92d1e992d4e19c833f16a92c0e8878d7d203124fea2193fa925b24b4adf9182925b11342258f508d0b16fc20786849233132422585948b6b049c2da49118a56502a47ec767063a47ba451c08b24cd227e11489a1050e0a1407291b091330944032485f85ee547a426c06101d50bb6176962523310fbe9398219090211dc10c942107ed0d9eb19939d052e4f221abce29254e0a5c731431baac2189c1ab4213a0fa3c7c8a24057858a18c4135805706360d2c08182bf06ce0fbc10980831fb214b483d82810d39084e0818213057e0d9c343869d84be3b2a1f7cdf9010634c41099413035a03f48d2436784be0c6c02b81c528265c2c1c7884d0356084c08182bf06960cc404180fd21c60d9c46b8b692c860ddc2ba869d1d023f6421e436781fa5c2c1bc82c5262e2da42b9850b07de0d9a426c057057e0c6c04180532e16483ca4b81410aca544cade90e287df431c874927f0c46565a1b3c51107dd085e10b8a85040e2dda18dc26b270e097c18d810300ae020c10982bf1fb20d9c07e83511d9602dc14090730d0d0d9e18d810300ae020c10982bf1fb20b1407e8351262e584c1b3431b84be015c081808304260afc7ec831b01fa0d4476580b710570a1414086112a5d0c6e02b847f2d6611e40418213058a095407e835106363a6c35dd5bb23f2473234ac61105091a1e8f5928d2315015e13580568c5b2d545c88b95109a2c0a306c44522dd1826482819b28a511d67d2902087df0b141f7436baeca558a1abc62518d5085e104820f14f9015e9c3825f0206015c86e408588f211fc8564057810a0f5c0848103057e03f412a825f0662015c1ab83ff08ea085c370834b06f20e3c995850f06d64c5c8e490591fa6473484585732122350a10bc08506ae015c0848103057e03f412f82c50f0a085c98b436b81060b140c6836b0c4e2544959934c842f103423a82c52a624ea42e1806f0e2e085c3b384dd0c1a46d21abc0570212040c15f80fd04be0d5c1a5837906620b1474b95070a1e4c5c2b990c507dd0d5e02b80850212040c15f80fd04aa097c16283570c1211ac98b83678f0a0d9a304d3172752129ca84435781060d4202bc0850212040c15f825f01da11fc23c95f306ae1e046fc95a307ee0fd4a8490df1de2003c2b191ab2422015a1abc47908fe021408480fd04aa020c18d835080af1adc02b919125ee1e2c4e780592a650c6e1ab8d4507ea5424a0690de810b0214081825f21b902de18d80b6894f35140af80b7816e0802042c25f0206042415f80fd04aa021425386092189129e253860986364ea498b44a781da129a1abc31b1d2d02161bc825f0206475408482bf01fa0cc404182c501da0d443708357010a15cc9d4860903e6072c28783ef87de18b431293428c5b020c1628fb7298229f457f820911e50216a1d8e031de2021435b435781060d4437091d5058a03b423f84790f0239bc304862d18262dac5bf8b0114fe2e2c5a9862506ad18b604183510f0211fc37e86d1262e575c9d446099f1605d480395a5010b16c402e80852356227a253d0a3094e35e4bd4829b28ad17866559487166d129e8ea90a3262e5a445b485e105363f9c805905b1ede40fc8238687022202942fe84a68bc33bac71a96931db1165ebb18cd10c4633322afc083058a4fb404182c52f3d121670a92f287df2de44158bbe87734394840876686d70634415956085db16c42dc9088842f11d449f40c98b66090205ed53d0bc1020e05182170106032417683b8813326dc0c3409783564262044cbaf176618845c94083877204f409f808304d6096404b82bf058a03f404c836b044e0fbc2cc90850abe4dfc2f4978f0112499c8529603114602f21f7c36b01320ee4041947d01fa04fc135826304b2085c04b82bf058a0fbcaed83ad0c1241dc0d684852f6214ac23c87810b2e39bc8ed8ecb16d22264aa18e4705323c74afd8b9a8c13020c1b58263042e0afc8f5928d23164e1c765448581060fbcaed836b044e02641dc80fd027e09ac10b9077035a2684bd89583058a1214b72852c87df0dac04c83b9010651f407e826b04c6096410b8097058a1c9c32e92af07de089c09f8217011249da1f7d077035a0554bd8860921b90dae04c83b901060b140e283ef26fe5df41f78083058a0ee404c937f0dea1bbc316813d01fa085c1358097125a48a46d297b1027e022410081c506f251f413182bf090a0dac72386bb294e1d642338229262a235c0c695611a5e4aca1b5c099058a0fbc04183b926fe1bd4377862d027a03f410b826b012e24b49148da52f6204fc044820124d607141bc947d04c60afc1b545798d2a57121b5c4850b9e0dac2bc93170eb2119c114931511ae1a566978c7687df085c041809904d6025c49680fd2452) (q (ReplayFast.packedGroup 6 0x314477901089df5c0c9078011002613ba82ed1a908923d3c82e91430532071c8ad5143a35211148e1505da35211042229143230e537c82e5143a35211048e0914320714776081862ca28746a422084491e66071c8a191dd289248aa8eec4410892040c79951c1a38246a28e5d22124160b7a8e0d1c10b52415a8e0c44923ae537c76e427d8ce2123a011c02304f907de0fa81f6a15b028c85651b78b0e591a7dac0e91f692fc60518bf097d714745f551a58146495a3dac0a30f69465634a9318a047028c811431d8ebe0c72095c14f02553a5e1368e96a1031d7c8404c13877a304a8b6c0e32dc943ae9a290cd8a7e4d2a3aec75d257542f6a7788830fce497c28994f9111222b43bc829528653f360da8dad81463f32197c0112601005600a832e845308a46d6505381c249a2828c22724ed3fb61c28fec9bbf377ca5a474d872e1dac362874c9eef2afc1424f4b869e156a760c6b51f453af67608ebd1faa12fc7a54ebd897a132c75e4f6da0a23db47bb84bf20a53db625e84cb1ed9426e9c28270a0cb020c2474f878fce0aaa2e3c2f91af907963b681e485233b747fd82911e49139627284e30b8e0fe204bc211012d1dd67c387750eee30ba7c3cc9d0efa30ca7a2c20d26624262667cf450ef61dc46674f4598821db46224ecd851e426a75bd4351249049ea3c84f70aea1ee425b81bd024d0b4e02682d29c430b143ad4e1581620894021885d13424daa6c0c0432e4d34462328d10995f074c83293272179303e8ca8e9f080a46da274d5b70ac211bc3ab84e890bb5934030806326d5209e5bf833f15711e8e0fa81ef03951c4e84196192d8e511231ac02b090218d4a80907a8db7056c193462d84be4d8c2b2862d036a028c36d85c900f91b6e31694d7036a06a405780a3009604f489b462d84c2097c02580cb0162028c5f881fb1b3651640e181c1036a4d8c2b3859d29be156c5a796c523c250248d88c0d0a0e2d941b28e208bdb2074413881f24061e8c6c041918e260b3c0c844b5977e0b14504447b89062d7c19d8b7c849715fc12586da8737385425a438181061222176ccb91962303c5f285b7195d09fe1088083044a024c046817b2d4a3ada137c2110106089474993f3252649ca09cc38104de04e2056c211010608940e681d124e602b40cb804324c909be1c2838b16c1068e10881a305da09bc0d191f705da068c0fd839b0422516c0cd808302f609744d1958304fe0ddc15e847b2ab909fe04881a3073605ec4d1862d2b060bb40fd8211010608944d0839f04fe17b4163462d82f6020c42e90cd27bd0e6e17681a30df209b40c442ed83460d3c0c480910422068c1a781870312516c2ad928103f61c147a2885d07363e4c7c3877f227a17fc80486cf008e0d8432d814f02aa066c041822513420e7c05d827f21524ce46d2885928ee420404182ed2c825d9c89942ed893a18b41768c3906662f92176d75721d60bb47d992512c7e0a6c8188ecc9f0f068c1a781890122068c108834f030e0624a2d855b250207ec3828f4510ba020c1cf82c69e8b020c8664705833645b22b4ca4d256628920d1c34f0345123663e8c2507122dfa0d1c13f027a066c1cd82110106089489b8019091a3e1c0d183ad0da6097423d870483470e6c0cd848d221215a4108813d027e44dc05591df0106089400c8f871e8a470438e81a32a261a4c34b847b0e0112367a282110736066c09e813f226e15a4bbe808323d247042fa85f9234a2f2424651c18ab64a0493d81a29e8b08441cd819b027a04fc89b8569015e02cc13c926b238246947c9855b26423d128d2c0830bea0b1a89bc083044a26c44e04569827a066c0418225038a46942b491b1236a070c0e2813f027a066c1cd8211010608940728279226e27028dac083058d46c60cd8bb506e1469609f813d03360e6c1088083044a0eb48f4926b245e0394073916b04ba4a049ef45698efe15a41b99079251115a62b49280a2df0acc138516dac560dda88ec06529be09c22e0d70d0b8144069b98b988cb319fcb06978f08d60adc32c41f783e607dc9d444df89be1d9a872c6d1240e1bf20fcd0e503f143f687e829b05323b9a87ed07d052e3bb20f2c63f0c46079287dc5232cbd09f62bf89b504f932364ae8c8c863b1d4418e8310938b1d6c4e250f983de07ec0c350f78042004413c923ca1e3133490650e985fe511a86fc40d2675433602195289133098412f8898a18f097c130825129be0192856c1a9036a42ca704c1bb1c1245f27d1cea7230a101c8e54f85872224526b2cf85219a3e8a53bc465083929a65348d6506820cfc53b509fa13e471237fc6ff215a5b34b6850ad89060d145b850ab8026486284cc0f5124a4d12095c13d02553eee25783a888eb3eec23a462d8c5a2dfa848c2250026006c6cd8eb6a1132b246388cb7147a38a461c4fc394422c6c6218c411d022a9a7dad44513513ebeb878fc31f6a11147d74cbb8a6614c465d4245848a0b1a15cc2c7057209c243dc87b079142160818b4e9c0718f4701508183f65eda83dc4e709c61d443ab850b161940860228186981b4a5c5cb4515981a14546444fb7841a47d27d2d6cb058d3e1e0bb89c89ef72dfc0628a0283f307e40924e9784d63a5a7a6c1d3282e4eea710d0fb21fa440471090f89e8b5164bc782709e6b4434acf4f1d89c2) (ReplayFast.packedGroup 6 0x26e40358720937304f409f8083044a08440bc90cf01ce5acc0e1852b0f72122433d867f093a3a6c61247218422020c1128179027a04fc0d6907701ce0fde24083f6886b10d43b345b7a7024c4425944e789ce53ac7ab974889cb31646278c5117fe16dc5e8406b82aa020c11282112e8e433c09e813f035a01ac0738db309ca15bc9504435a66210d439047cdae4614f44dc855b106a11ba2e0c0650b820b0412746d58a56020c112821102aa478492a813d027e45a46fd80e709ca4a842b786d52bc51c1e3838a730f9a410c58f4959af3224c20b9c081040a221c44487bb0f5605cc0f0870c8f9b1f3458f49498d3e37e23e6cf6d13ee1c1c53982050f9a42dc1d0881710221eb445c89590f022524596808124722cf459a891108ee2c5c5a4494992b211c423e8b3d12922d1258bcb411bc62d124accb43216e4bd24a4cf6d13ee36fc59a47079eda27dc5a48959168625245a28477163e2cd43838b3c9293188c3b687cd2efa143c4a48b2d1eda27dc0d18b17166a0e14388891d018a237446d87330f5a22b407984072f1525665a48959163d2d1e0aa8211244240848f04949968e2d143e690fd16861e042388b35167a18f45a494f711625bd44a48b40a1fb2d247b689f7041a1f340d18b17070a1c449868b34968f11f45a18f6d13ee11cc59a8b3d01aa2c7c3be87cd1eda27dc9a3837d03462c5a583d1d708391f3658f87cd21fa2c1c23e8b42960f59cc58f8b07168d43f67b682c68f9b43f45a38b1f166a1ddc7b689f704162cf406a8b070752205c3d687cc9d63120475850fda1fa2d0c5a38b1f160e59ca87ed0fd08ee2d1287ecb1f1eda27dc5968b470dd62c1e1a08b069edb0afc7b650bba1760da4b194b5784e60a7a54acb57152a0ccc54150bb870e0e2c5d94b57867e0ce45ab42ed85da2e4a7b6d0bb21fa2d0c59a8f6d010629cc10382c5168a3a7423c8b3ca1fb4bd47b650bb9eda42de1c38b06a0870cfc5834fe5871638da756cbaf1d5a33c27e3c62325bd3db615f8b1e9cbb375c02e8e5c9ebf1b4432b924707ce26a40ac91b310e13b2687e8ec891fb0d8447e49b5844a0b1c4da94c89de7333414a829b1ebd3af63c88ef29c6338c475e90431fa93af617a8fe48cab1c4c16342478caa091a25fcf6d1d7a0a3414d84be8997132c8b88fd5097a3f1a25fcf83217612fc85b4127940e2ebc5b896b51741028e05181268cb3028c32c4635814618d29b5c0a32b39137e05184dea2ef028c8bb5137814644da13fc0a304fd38560518e14812f028c04b485d8146217296cc0a325b14536051914c9c13028c70449c58146271255fc0a3157d4da6051953ea69b028cb24507b814641ea695c0a31a551a1e051868687df028c1f748fd814623f28c7c0a3231d02de05180b683f3028c0fc436381460d8a253c0a3094d16d605185b48ae7028c2b943b981460ee2867c0a3219d42d605190b4a697028c9f7534581465812286c0a30a19180e0518602a0ef028c83b50e78146439a73bc0a31ced39ce0518e72a687028c9b54229814608a26d9c0a31b654a460519290a683028ca96533f81465dfa99cc0a32f614cd6051978ea663028cb96464981461922997c0a32d494c860519408a2fb028c8be488181462202305c0a30c154c6605197348c1f028c307466b814619aa358c0a30d614c060519674a5ef028ca7247b781461eda735c0a31cd54bce05194c4a5d7028c9f052bb81464da2953c0a3267d180605186008cdf028c3374481814612022e1c0a30b8546ce05191b2961b028c586518b8146462a8b4c0a322d112ce05184b2a2ab028c8aa51538146454a34cc0a30d3144f6051913ca237028c88d50a9814642a2884c0a322111bce05186f2a1c7028c87149b1814626c2471c0a311c542ce05190b29357028c4d5506b814641aa03ec0a300f91d9e05187668403028c10052978146506294ac00f2ed94a4e17490eea3cf13248f35289a52e028caf78698a4ff0b9c17f8f8ea4f70c047ea470d840a4d021a6d2bd0e1a1a4c35c8599075a0d34369808320122d6293bc1a3071d499610896ac83df07bcb565257814608448a9920c8e1b1b4c1d6834d01061c345ac511984320ffc0508e7b0312062ca8b92d502a2443c20384032256510c88c4137840e04da6dfc20b0c7a03546df8914a45f028c69880eb22ed1b663ab86d8a457573c752481b922230f2132c2651036331a914c3452c79015e051809b00ad2a46540833315212d4e5a99774a443028c1089334a42b028cb0e490788ca241a2d4c5a91fe9483610889d0a3df07d42348182a3d7522490592bea3cf131c7ea51c78146015a817c36d2c213d6e7ad91c7205e0a6c8b251c7852e0a748334f5b9dc23d6c14c8f289eef028c7bb4d4985f20b9417d8f608f7f08143df93c2937326e46a45141987231643108c5485ab0b548ae4e0f9c1e4062326c64d27a12f3e05285fd27452b669c991408f1f0ec4052878e95272f3c5498ad8a2231aa43629110a383022c048802aa353161c9cf40bd80b600d42c385b3080e02f28c3d18705320a2c7c151879eea0a4c7af47dd8fba5a3244ec465113936862038da0899745c426584bf2375450eb6a94010992471a0cbc1970a065e248f34fdd904a1894a6347dd8fba0a647ee47e9ab1a1fa2808c27306e934be5f58d2e9c9f389c7278e5a91df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44c09a4089920656d40628a0e80c3020c0304073802e11f404e9179029e05440c4808304be09ac20993112e9201ac108874f0ea65324039841d23ca152ca3d856f015a3034b2d87c506f20186862806080e7005c23e8083013a06249888753299245e4039914b216101ce00b847d010602740c493110ea653241638211071e0e7c027854b2da501ae00b88590d6901865b88b9317662eac50380890be5005e035826900d608440cb81fb030e020c1128061136e4b6412281c50daa070c00b809922d601cc0fe96bb04960e042fa855b28b219ac765424ba29e0d720fec06b0422065c0fd8187048a071436a8099260601cc0fe86b5049604e4176424b80d6065c030821103f6061c12281c50106089400b809922d607d403993df23624d6c6bb87570d363fcc129824b04ba48fc2d542ed84da348a0fec1a3070217d409c8d22832f091436a807300d6020c0cb93030972071c021952904da0984244867b03fa44cc69193d905320a2cab941fd80d6091417684b904da01cc1308083032e010ca9481c701c6122433d8e15017e1b5498182110a5612ccbab925103fa0a6469141fd8106121c14c81fd0fb912e60cb8083091201ac12282ed01c608440c381f31d2612e41c744e58106089421b8283137d12e633f806b048a0bb40718211030e1b540cb930302a614ac25980730106068c35a895d22660d94b20448798de309463e8a3101aa1dc41c5931c832f01ac04882450a960bb4035821101c6061c041847703e614ac36a819703464a44243838f1d25121e70a8bbc832f0914108806b05da038c0c3814f0106089401584770daa065c70a80af1f6a0b1a0cbc08308ee01cc035824505da038c29586d5042212cc35a895d030e054c1b281970c625782176c083044a003c00c815120ee49c2122c06b011601ac10880831d8a091404c854f0ea6534c1128b4701c6061c709814f00862d74015846f015e1952071c083044a04fc0bb922081330844041822503f601840718098848b09a4035422f81060894048808b2441065e6388c39196e32d43758a3c80e74e54035c21100d601cc0cb96b32e9249cc759856325ed065e0398211032e08bcba49273267108be035977d29a6065cb6280730b7e17ec2cc8727045e08442a7874f01063b14232965b0ea24a8493e8b9726720d940cd82ec832f08bc0cb806b2efa240c760422f80d6534c31881970422153c3a780831d8a01cc232965b08da5df40b188d71b361d6c117908307f6510c2b1856f097209140c497471f5e054cae392c713023e8c60689b504be15cca9a8d371a3e3ab404484830bb246fa122c08317e218b40bc8270845f020c0aa8bf12e91065e035977d29a61ad4117407380d601ccb6982110a9e1d4c0418ec5262211bcba39727009e534c0a79273031250943a7977d032e14246d293210e4e3a6c117c6310d75065e2a787531d8a11bca6984a910b615942ba89b480e701aca12821101063b142a787530e9e5df4a698225027a04fcb5986b501ce11bc0cb950d172e12a41179221048a01ca117d6b3027e04f4bbe8211010608940f9815302f226841b28be1039e590c393853d07763c520cbc13f0106089409e80e708de08449c0819722da2684100406b8a5608bc0aa806b09cd0b961a786b4845f121c0c4834f045d07260e48fa922ae4cec261913e845f121c17282110a5616dc11780832b761ad48dd8d8f12ba32346478c851466595c5c1448785ca08440418225027a04fc0e181c52d66121c2728179219e039c1a795bb0d6a0d748c28f5322be110c5c391bd235913961088083044a4ad40c591e902a20fbc3c081a30b822e1c24487cd23f245721f7d5bb0d6a0fba243c1ad05ca084404182250e424bdc99c91e90ac615b4b8690d12b760fbe4eb912e85cb0844041822505ca070c0d696b307de420c39092f7267201942b1856d1a525c348688fa3120e127448143ef85ca5acc04182251d360fbc95a867f0912121c69487cd1b0d121e17296b3038a37d40e193f1053a391a1f7d6b31d3604fc09e8211010608940bc90cf01ce1aba172c2110a5616dc93984e505ca49cc272953b1d350b96ba381510a96053c9889273031208bc295821101060fbc97b9339214a4c0494885630ade068c3589717217626d2117c52b04220b940c497492e8e49cc19885b702a608bc24384e5879a51ac6c7856325ee303a243c52b05ca5d240c483312e8e054c1178151042216dc2a5848703464a4474d86f912ba13945b84487a4e6062421a895d18ae121c1f792f72672450462a8d292bfd121e74d86f31c8e19fc8a04435a58e19bc97b8e9a845f30a46158c35185a2f2c480822f0d9621945fd88c10346579461942e5842214ac09f81ad2d6626e436a8487031605442db91e90a9610d42e086b50af6446474d8365160a19cc172457b9852275c3fc44358a960844295813f035a5acc4dc86d5090e47a495a81c50106089424484350af614f43e686df1b0e3bbc301457b842214ac09f81ad2d6626e436a84870b6e47a40c581c50af644646fa8e4722820b9458281a317f90b9672381c51bea070c9f8854b0a56143c24e844f22e612a4747955d236243641728b508af730a46158c35185a309461884930c4246e221ac56f0ca611bc25491b1086a1b3c2de8e9b13ae15ea243d08325ee4ce424349b98a56) (ReplayFast.packedGroup 6 0x960128d3907ca099c904804f1c324f9c90c94df081a14d46ac8e0d1a3635cc1e48de487cb040c1f244158a6a14cc9e243e58c5a48fc7088d7305320c1e0e08dc084cf374c133858b2e663862133c58b04ce0c1c01a923f1c32149470342678b1648fc70c85310a5e37746ea872904ce21e429442679c3248fc6ee858b1baa1ca4298852f0a5248fc6ee80251a5a139c43f88bb04ce18b40e085f484cf3864918923f1bba162c6ea84151b961ca418385351aa6099c6e3846519ad099e29a853300ba375c1f28dd90aae239c18583031ada099c6d44415888a5c6a183cdd30b163864b99841509ce162c91f8e190b3a386c68e84291aba18b46ba81c11b861cac1838bb2885348fc2c58e1b09ce00fc2148d811be1167691f8e190b3a00fc292459d882a139c2ce80411ae618b46ac459da47e3864292c5251c21139e2ce8103004a139a2ded21f236d16762c580250b3a16f22facdb71ad914962c885248b3b00d470c97330b3916f60818d2c8b3b040c70c8591004a48fc6a08d3d0a4b112c43d85248b17374c20a8e190b16346c01a81c31ab216f42ce92d721e237f440e84f72462490c1fa84651bc916761ff8403080e37942ce8e0c8be700d401f8d088b3b1194342947529661534240458b882a04042c583ff10ba46942ce85bda47e38647088d591bda00fc26684288b3b040442e8e15002e11a4a59458b882a38642c584cd038635622c5d23f1c22105470c81c31ab200fc96b84291bfa12fe0518dec88530e7c922957a882b009469c43c9a9c210a2012ce190b42009401d844f115e37f42de80251c3216842c5844f097e0f242ce8dec879300ec2c5844f0792208c43e84151c0d167629884f7196100962d080250b3916f60128e190b7a17ccb9997372d6637522f9c5a1004a38642f9859d9ba601542ce45f3899a356414e81c51b811796299852f1979170629a85332af916f670c8025098e5cc4b598dd28b4348fc708441588a21492012d23f1c2200942d08dd3082a38322d0c0251c32162c2998dd3081a105c6f28d1b285236bc12f859d853635ca012c3ff247e00ec2d080251c223794209c4b9082500962ce83ff1c3216444b2923f0a6a14c429780252e6638446f684f7089e32a42388cc0804b168401d83ff247e3864012881d246216f42278e1f1bd2106c1fa8d248b7b14bc2db8471196516de29a8ca68b4316741ff8e190b2225942d0923f1c3214d429897331c2237b427b844f08ca32a22d0ce190b22259401d923f0a6a14c401288231c2237b443e844f0a4a119470384f7195116761ff8e1900764b5c6fe457b8a6a14bc162847308fa32ac0628a4889cf041c68344e59a3609b470644bf88865c8492294ac8973493c1ee44b78f023f02258c40107b910de38f965a884f00ec209c58d1add0fd629a853300ba100c1ef439f8882109a192d0c51e010c7e192831f00c90e066cd891116190dc6317860d23050cbe84f917e84df1d2c197826f18810d76040870d266e05b2197c535186e14bc23b8c3e84df14d461b852f187e11c46128531187a079c1978a2104de2a9c2f282ed18850cbe29a8c370a5e11e461f42ed8f022442137c52f002e30fa129c7e9118d092e0c692f50635091eafd8b9b0c4e2f1a122d0db267d07f604182c51be642fc54b4197aa8a40f20c3c2db29260b720a8d4ed096104d609a809d002e14b40a8859b25aa5b4a0a8c0170a5a08440a885a1039607440cd838e82a3005c29694df0422061c0a8813d027e4b542b18565113e4fac0cc80b3012e49ac138916f2151061ea6f931682a3005c29696d2826b005c29694df0422020cb5983cd2e764c2ca3490910aca159c0cd84b727d212fa089d379045d02e61fb83f52236066c930408999aa4dbc6744073922a57d4a7a406184165afa00bc083002e11f4318821100c204fc0a7807317e202249c68113026a5df4946905123be073c2388139011a499c05c8187081a469a09ac08300c201cc09f813d002e11f409a411380e6005c04e825f25850226030801708fa020c09f813d042201cc0d58113040101ce030813f027a005c23e8211010608940fd815302a205540bb89a100e602240e281c10a9e1d3c163838f08e20e7c19796432d125cba039d3630b3a537c039408980c205e40a7801702ee33ac0a981fb027e11f404182c70112483c2b3859b0cba3d248b784831aee04e489d40898106084400b847d02a601840bc8177058e053c6758225027e26840aa815103f618c40cb8bb51aee091c8ed813923ca2f240fe80bf03863cdc04441fd80c205e41088017010611f4318814f03f60544112813f134233ac1638ecb032f1ed405d82790272061ea2089031eb5053e030813f027a020c00b847d044a4b3c35a90c904765c34a0981a308e224440e18437286e362409a815102ee26fc27291e5056e4cd209ad0770227039416340738ac64792035ce93033209ba030c06b002e11f41088083013a5d240c4917924e6104c135825f00e611c448885b700c242c405f8113085a02244ae914b21aa0dc409c411382a21f14aae921b250502265d98b710716049a030c0732816005c23e809d0312097c31881c7262e005c23e809d0312020c12f80732816071c8ea837904225d2448885b704d6104c1a7931100d618c40b1857300c24314bad8ebf1d7a1f4c33e80891faa)) (q (ReplayFast.packedGroup 6 0x56c25f8e068007078c6e984031a35000629a85330b1a11041cf800323fe0f7c40e800083cb48fc70041e3804a16948eb815a800b056c012946f1ba6056c00284c30976356408ac1c31c0d0016002881d2462078a002c5310a660794b8e8115094a128c0028553078e0ffc201815b1ab2346c6d1804b204642b411541e590ae48740f1c3f50b8212c468d8d7f04ba38320adcd39088a056c0f283c31bca078c6ac84c32e3a0f249138e0d104623542738e1083c700940f2826703c615341f28dfc878700940f2826703c615341f28dfd03c6079423282670e46152c2a69475090239ac23e863107fe056c2228d391ab2384422783c287cb13dc3dc85b484cf34e422283e5089e078c133847708f20fc2133c2670b6d0fc669c844507e20f9422781e304ce0794298848908ce119420984fb284a422465887810da212b48d944139a7211141f2844f03c6056c2558cba87e3099c0f281e3004a14d4238847d1af2162c65343e59c22078c01281e50c0e137ca054267888a099c137c4c91c0d099e0ad8d5883cb07940f1815b095507960f18d39088a14d42988ded088632a423b8cc30c6233143118e1083c7078c0ad80250d3e1d2429881db03ce1cfc299852f03ca0744a83837904ce162c6608cbd033a4fdc9b58acf148209bc54d88170f5a1c3463b973d199244546a5426783ca0094298852f0b3e18cc3028607260e0f9466041e5a47e078c0ad84450a5e0794133819d086a0fc465984131bca11b495d8acf1ab204cc5cc441383ca111429783f118ee3844209840309c91136340876687e311142fa8d3884cf1114298852f1982325c1df8ce683cb14b40f1847307fe143c2228d39004a1a7c3a587450a5e07942808cc71996188c6fb96fd0b0e25920f2c1e308e60ffc287852f08ca13dc0c6815b088a0ef4012869f0e961d1439f852f1ac637a4b9f826719da355c67741e382b611141de8d390a6a14c42978cdd03c632aca59844f03ca13dc66983f12e7e358a1f8cd3909fa00920f2d4b30a6a14bc2988cdd033a056c69c94cf0971078e2978535088a34e42718caa82b7111469c80250a6a14bc0ad81e303ca110c22783e51bee530c2cf8d9d038a41cc6dd83f1182a38741aa8d8a87e3078c0ad81e507ca009469c84450886113c6fb8de10a060fc421a83f388e618c21f8c1c5044e167c68b818307e213a20f2c025089a1a44b8481e503c614bc29a8cab2532140c0ad93070eb20fcc2bd846e87e7009422686912532047c0f185350a5e32ac4c98503033a14ec0f2815b088a0ef469c84dd07e20fcc1f3936b25922e7463b93b90b3214949e441e583c614bc29a8cab004a113434892990af6009422686912532078c29a852f1956140c0e28ccb0a1e056c83b84dd02be26a42379079166e192cba18cc703ca30422bdc1fb08da5b7435a453ba57604fc073444d82b6078c281852f0a0e264c29a8cab0bca34e40128d8d0d1e1c6c274970907e215fc2cf844c8a07140c298852f03c614d466e815b08e6140466045038a6214bc0f18ce7088a325c1df8cc083c7005c0f1444d8a4a35ca1f2c4451a72110c2268df083c7056c29a853103c611c423e850119520f9429a85310a5632a2280c4451a72110c22786311bed078e0ad84451a72078c271c443089e48fc6fb41e38a62078c63a852b03c614c42718c7483c704b40f1852b09c7056c1f2c9092cb5078e29a853103b6078c0f38ca9159a11e41ae8a3e82b70f940ad84310049138600b8d3088634324a0543e582b60f942c5859d02b60f942c584650862179429793ad17cd10c6232846908ce056c1f2858b0bca04b422283bd004a14bc27094370a02140c8b68431132614ec27186d120d61cec022857a8a7714bc4c985e5004a4eac884853b0b3215ee53b8e9b18ed138e2978cc9004a1a7c0ed873f1a262b3a270c46502b60f942c5812d0bca009434f853103b61cfc29784e110e2138ca75875703e6142467c8d1315d513ee27091fb09c5137e2cf86770c5510d6299852f086a324a0adc02509be119c232815b08ee13ec6bc8e1089f700942a5913d1bca104c7848e0c82b7137c01284451a7214c4299852f02b632f467a8435089e10c464984730c19056e26f846508ce056c0128d55025a111469c869f03b61cfc297970510e253ac3a8934d1c22113c5678be71a26332226fc0251aaa137c27d88710d69137e27d872328ea15ec2a6854b0a561ee48b984de8af700942228d390a6a14bca598cab089e384427ec6070af6546a0adc0251aaa056c90584fb8a6a14c42998cd90a56336a0adc0251aaa11141de85310a6611946b58603086a056c65d83bf19c110d6299852f197a0efc671415b87fe35542328d6b09f610c427e846908ce15342a584791cee49ac886815b277210d2301c0251aaa11946b584451a7214c4299852f0c0632446498c73086211dc227860daa363842301c0251aaa11946b584451a7214cc297847308e232f431885f5889e38422cec5350a5e32aa2c5c4451a72113c2268e1a8a53068c35a44139a72111401d84010825149614d8e1089cf19cc41a44b98af6122a255c52b033a08540e544459ba6111469c94df1ae60a6c70880250af65c8a222d73b004910a6028854d002e45da20ac40d2a1d0f761ee84151a410456344811509550f96693802487931004133c4b929d1) (q (ReplayFast.packedGroup 6 0x1d64ac18ba70d223632012c2bf058a09ac3b282c52c4657bc35c958280170b1405480c703820cc41bc867f001619ec3bf82251b36071caad867104be095401285e7029e1bc41c795790f2e16948938e730991053e05482c5035e071c6cd814f018e0cc44b7867f00161dfc37e970b0d9a590c8a581da829f09a406340dd90e21a44acd40c7815225bc33f82c520124a0436686cf1b360374b2140a9858219fc162814f0eb64a9c88e82c50cf619fc0a78f93250225bc80486cf01ba366c2ad86d104c249a46c080a9018e027423e84170a5a0404274414f84d2072423e840f069e25bc33d82c10cfe002c3bf82c5044a107402790e50702097ca94875b1b365c9c4e7831102c22fc44e283df2e16142c0a743dfa5d616940ad438187be43d20e4c40f069e0b14a5981c910ba504a0e4c671081e52cc1a7867f0efe0b1410a940b07020722207c96f0cf60b04005877f058a192c5f0825f1b360c444158ff687bf10742d28b068393002c16281b1169e4cec74d91332d7607220fcc04f24124fd20edc77f083a3a6c37e972b2e1643d4a0586cd268214246068514822b1ddc03040eb881a1a0408a889901d50456162875b08e62274058923b09ce15b438b83fd09b61a3416089c481d70b04206923f022a11f400580eb01961a040ed82c51b3648fc7fb882b28a6534418e864683b702bc206811508fa002c91f8ff701d70de40e386b503ca0404b1d40cb88e610342088065257e032c05580af058247ac26e917d0cf622647fb40cb88e610342088065257e103c96082c501960134338867b0d020b048f580eb09b613748be876711fe3fda08ac473081a1044162804b022a019406592bf036a454c26e82c123d5045602582c5019602ac08a8fd88017002c23984fb009606d40d483df2dda076c0fd817922ed076e1628bf0801719fc3bf82c509f6002c2738005082a012c33d9009038606d40d481c1282609f4a59846d2a5207e41008d7702f250fc28381da80170894367800a882b089420692091fea10542b186fd0017002c27244fb89f60b146cd44fb8cfe14042398e211bb6245cb8683fd21be5bb43bf84e708fa13ec33d949d06620b144b782c12c6e3fdc1bc81c7071e06ec27e93688a03388427d90df0cf61dfc27284e70dfa402444c970d06620fec1fc847712de58dc7fb8379038e0e3c00184fd8cd21374264c1012ebe58ec7d9967d099250ba27dc0af09f611cc6ed8917047652fa27dc0af0efe429427287670c2252fa274caa316aa34bc7fc44e78c162272272c7570da2463a271d44b0ab5137e71c8e27053238b2266cf6f099a416a261c76715124cc2002d1a5000912fe0198e4089770b14112838f0db2544a25cd3df027112c6b2681af037642ca256c2ff24f5129610692791ad10f761ee9155004210fc32444a38e1a211c9d8444581a61c32221d06920dd10fe15a8280861b0e1c1864435a9a24372209c6710ecd0fd60698f4487e3003c00c801b226e34c21efc4811bb50f7615b960282274a8cae38112800300043a6439980020e621e4c00117610f0e00087c2821b0004086439f800222520f4c00103d10dc60008798865f000445a43078002224a137c211157e227a133c05b0b6617b212ec0632771079e09f922083cb5b548a191e71f9d078e000814d072e221c44188690f32570433c41db8272357cb19857882b71a3c35c414f9aee04e485090e10a2104560bc817f1b5904061b8832e81bb0b148a580af0eb649a4a5d8064818f067483640a98eb65934820814f17c252ca012c34b0621000e0d78e088003099c2d080010006009405482630cb235cc1478d9081530004001840f077a16fc01285991d2e17ea000c0011bc9000e0008de5018e02a40f1815b04ce03747068daf1ae637f48748d59022a37f46d790e91ab2101c25d800281bb078c6b980250152099c06e8e0d080e040206ec0c71b5e099c054815b1c1a101c0ed8d7d05fe03720edc15b087e112c6f68d111c21031e13380a903c6056c7068d73018e37f40ed8d5903ca12ec08a41e59bfa076c6ac84070005031e0ad802503ca3564025937b023e070ca1f80c702aa05fc0d4822522a65c9c31a41e5880e00940f284c9020309740808d171c2107964679225103a0bcc9018da303a636141878dcf1afd02a605482691a3502a66d78d1b04ce38342c381e302b635cc054883f0faa3544a7180dd85f20c1c6ac40a982b600046f280dd015237b20f1c025293a056a0edc4c32e3e233a06ec0b125e1031e08f804b28fe06a40da80c701ba05741004101a35e49141cf400b80de006c02581a9036a36ca002d0ad2771000e2c38035078e207c90f882310fa207442a815b017e1d2c29881db03ce1cfc299852f00061294251800b0aae364c0e081c30bbe21b492c85270532370a001c15b038236f414c81e4800300146fe80250d22000c08081e307ae3a6c13383c304de143c69a825d00023842137c10104ce17cc00181e307ae3a6c1ee9231103a0f242c383c704de35621e4c0031c190f0e0ad804b287e0094348929907ae24ec35a41018786056c02180051bfa356408091a5287d0f0e1338003000a056c6fe8e0d09620f2441684c910720974054c0a92eaa3642133c1e31ba5000e00194731c21000e13681e31ba6346c00180010b1a0fd4918881d111a112c0028dfd04bb) (ReplayFast.packedGroup 6 0x14e400f41f983f2180a302c11b003d180e0ff84df0ab64b3ca6f803d082e10341ff86e1247e007c30186070c0a0bfc3cd46079fa246648e48ea300ba5a441e04605ab12466c14d8f388c073c0c82c903f20ae3954b4888ea89bf51acb9d855a863b0c74a89429789be393c14d82971d1517ee01080af247917d60699519263a17ce3d2873d25f917b623294b328ea1c8c2a6854b090239aa2bdd56b15f60d0454544e186060c047ba44c3aace55ac543834115ed11a610582051565106e20d8468866f0cdc57e8b1309050cde5888aff066e2c92234cbd516f20cdc634441b97ee2d6a12ecf870f49069654d92fb0b69046ebba8b531521038e3c09398813f420c74d409988ce130a016c02d0066026476c402d805a38d404cc02d005e00e472a403b80763584728802f1da500b604c847108ee041c01e802d09c215ec071409984d20974083809912be106c9408ceb082e00f408c811f00360084112809f005a08ec08d8469087a41dc98a411b805a06946c685ed11ae34ea04cc269007a097408d8099221117b62f68f31007240da2f6c041131d027e01e802d020e097408f811d013d0fce4d193352501027e00d812b07e6027a12ec107007a00b42f6417782ee09722f6c22501ce05042f2c177045d038e071809e807b591401e90328bbf3ae476980371ecd176e00880191fb227422c6c1c1044a010c258826924e113ae3b39281266a1c021d9c6d313850ebe0a580288733101c2c68dcf212a3f743ed42d387620b4a0b9c17317710a463b8974109d9089e3b588c30e6101f6792829105160a5c77d402b844e02bc0d481b5045600ac48282b500f90bf67d490c305fe0ba480142fba2c60bec94f906285f70a646ff42e1a47e4372169c02f0b062f3a0bfc083234904ee3489708821b04ec46740cb82f205fc7bb40c994f6007a050c02121ee0b8204dd4b721ee08aa01ac2fd05f63f5200fc035003e39ec91f924924d2572201ac01f04c239ea00fc09b006a44ac05096db006a44ac04d8263221e48fc8969019003e0a6487f81c1038e3e6c89489190a223b52050c035225607fc01a912b04c6032400f910f0136032c88f80b1006a44ac2fc85eb0cfe032489680a125165e44086844b1dd212a48948471034e071c3c290c0821b032489683ff006a44ac04d82632032043458140cb806a44ac064912d07fe026c13190190196443c2208b03003e043614c90ff03821444bca40cb806a07fc89540c9806a51cc895409b819600d4131912a806b48fc896803520ea028404d8251203203240868ff5221e007c14c9235015e0acc14090ff223e07041b084411f363b54581410d806a41d412880cba47e5722064c03520ea094404d923f0142101c8878ff52b91026e91f912d0b9e026c03a803520ea094480c80c9083a176c91f914b003d032680c809b225a0a6c78980cb003e0acc16340a781d6107201ac0a7006a492a053d11f0142029c686912c814f447c11c85cf00ea029c78982d304e100d62fe8034814f447c05f86170bbe443caf094c7103a480c6d5829505522da484b403589d6173c11c807504e20ecc1d885830b66016c10f94df221e00d420394c72c3e34fc1618da1103a03b4102865f240603246d5814901a64d941d78f13073218b40538f9b021a1e1a1d7d1ff014a186c1d794f489d7173c11c807504e20ecc1d885830b66087c3e38825298e537c88743b388923c4c22085e5221d0ebe341805d075e48c48ff8787076651349c1810b224a134c27545e78d7e1c2c350876b060e54722f2c0a123ad026e0818f132256026c73d83ff058a03b4318912d0b06179488795e10536556492990188bcb0b14318912d0bbf0a6ca6f90188b8306ac0db82008b7711c466a458b8082409201fc03f007a55021dcc56d0f11048615f8a871f2a2edc5bc8a0b02420ee42c58b8a8773052c040899107162f1a090ca0b1f2a2edc543814b16f2081c12191cf09062f1c3698e5f072a1dc4402858b0242205c5c5882901022ee44048bbf174a1e0432b9619221a0ee438f91548b172de47ca85bb0b16120c1d28bbf175e440c5e345bb8da6162c24145b7ace207422dac7770ee2340a2d0cfc318490a367798ccd1eea0a347c1459f95ee32840408a648b3b0c2c256912e8b333dc468a90608b172ebc5bc8a8726462eda16fc2db1f960b7a184c3091ee9141605d8505095115ee07482c68af34c9c26d87968aa70274933453b858e09643284535a57e136c8f545338a42148c56f453193362652297c0e32419149e00b848e863f0c7c2e245258162145602783ce8a230d84a7880af0aea10fc0dd933e8a171aac7ea45099b1e303a01dc03b006a010471345078a0e12b471f45079c9a542c71d4503acc21bfa280cbd9066a2ada27ed6ff22dd13ee86393168493092436d44e98a3a03149be854289cf147c56444e584d2471a264cb3919a236c420ad1ed1261103e33f911c8703052c102808110110da696d87f086531d0c71b43198c463bd20fec76d11562364ba841dba9ee0e3492d93fc8393390c94e8e9e82c30da4975414f87ae26a2054d32112b90096012825902060b14131864f08ce0c6413580a8818f5cec24e40a9a8d6195c23c864f0b7618dc3af85cf01063cfc06385ef2b0602a46a188d7172a07f4ae440c7893a437498b95c9292256b419440a98c9e)))) (q (q (ReplayFast.packedGroup 6 0x5c09a80fb187d04d600b8b77002e30fc0418a2b018a008c749819d0422005c629813518a606749f992c518ce0e0c3558f21224e3ca207dc017010628ac370837918ce039e06286270ed6005c10880232a2a039c39a88d911ba23143d680f300ea4a6c5f98bd30d8a1b9a073c0171d29001e2d980072351036ebc08350819706d4011804b22ee07ec07d8bf0813f122c815848e812f09ccb0c407d819a077c8e982bc804704f409f808302c6008c04f834f030205e404b80db038641dc07280cb01ce1ad4916935f0b2600ec1ab807d06ce095416389a50cb6435a073c097013e032c06d81c30d39032e09e813f013e05e406d907701ca084455f86950195036e04b809f02f20d3c09e813f0422020c5f8928d01b6097c16086310d6a04e47658f5b04de4a2c481856525aa510206dc17f012e0844041809f02f22fc4343869c8197025c04f817903020d2409e813f042209bc8c5857503361f141b94097813e06ac1088097027e04f40bc822901b6070405ad23f262d025e04f8083044a04f409f809701ce06040118017019602d4a59841d294610ea065c09f038a04f409f809701ca0d3c06d81ab03820d240bf8179236a0e3c340867120f65a04065931682ff19ec8da40db84be027e011809f1e96180409e809f0046036c7a5821101065bac0d1813f071e03942f291e11b4a499ca2c916f04e204e494093af09a2005c160848f02fe10740f3c5a523b105fe11292bf081a0fac91981c30ac233ec6af8d3a81b7036c1088023013e359c0d18f4b29564af423d823b071e5164141827102fe3b2a06dc2110046027c6b381a31e9652ac95e847b010608ec09f8017044a426c33a809d011605dc4db80db03cd1346268809f0346005c041853d17862df4507813925551346268809f0346008c00b80831e961a7c29e81390bd61c449598b608bd71dbc39888dd105217ac91b92d28bd7237c40c820f153514f600b92b889a3005c5bb8771013e068c5b38711190e020c50480231e961a7cb61881111724ae4398447ba152228c12743f199924bd4621409f803e14f48f4809e87df0e2497a42c3841e0834516409f8586027c29e8023025a005c04189d71b3e0d945f9820d0c560b44ada851f09a20ef420e42d188f6444c199834117f10b0e29e821123c20b0c00f418b8422062a161c3ef0a7a5b141b2840d07de14f401188430a7a0fbc011821124ce0fc49418083044a04fc0c592b52d8a027c35a813d002e058c3c292972aba2e5c0e181c50c620eac4c0968705864afca4482b307d50b0e1689117089e0b0c02d870287df027c29e96c507dd027e29e802307fe027c2f58271218e18ba2f5d08302aa17aa04fc3ff2d6614f401185f104e2084404f45f187fe008c02a8e9a8bd704f409f8083044a01c4b8a80e703cd027e1ff91e1013d14f604e8083044a022c0bf89b702ee27241088abf04c20b1c293c67b262d09666768cd32902314a011c527042202741359267027a04fc89b826304b25b142f885eb0bf219fc2e780170106518c011853d003e367c5f9841b26ee18dc87b85df071e437216ac2d51e4518be00b90648a4f020c33f85268c5b382c00f462b8efa52922fdd793126d07be0fd81ee89bb00d46b24123824613722efc0110bf516d660985de897f1dec2da443f816610fa020c041097d186e103922883ef169437641eb83d607da30bc1bb26d105ee0bd8e328c233cd43b3460d85d60c0c7b046079faa43bc1748e3089bb1374a5796de8c07147c63844e78c42148c263d5211c6d12f63b7960888c702043fa81e10f7d0f6656a8aa707160f6455381d925662b3a1eccad503b2139c56741fd8d7e0c1a0eccaa703b22ae41b48ad115aa188c1c581fd13be23c42388ac683fb076423f8ab883b32b541b48ad10c462b243b68aa70716076456986a50bb207f446286e50e821d1c330872e8633484c0ea926283b32b541c5836915a2188c31883ff0632277c23c8ac70c7a0f64a7b8e3728d609b445881d910a2118c1eb8e4687b32b541c5836915a2188c31e94f71c6e4c6c45881d90662214497391f115950c663c0821515aa0e2c1b48ad10c4618c456483ff0eda082c49888f112b25b244088ac70b9e1d0c31b863f11720c643978a6f0a1e146434f84c7097a03a45668df9033a4a5ca34917a80f301e4068941086d30da45678aa71592440c56a436986d211dc5634369954e0da456987770cfe0b144ef820b08b603541ec923f0aa60cc41ea8817101e21443f3860707fe015439b806100ea02fc16086032f8209cc1eb943a87b30f64303c47d15710f6616289df01aa2a9c1b48ad30cfe082c1ec83d715aa2b2449886a5102e1eb407b80750d6a1d8a1ecc2c513be116c5538ad51262205c42882c12f810da616289df08ee2b1c005847d15720da433f8aa70416181c540923f00aa0f641608ad52862205c40788510fce5f04301840504e63bc2303c2c513be11dc563800b08fa2ae41b48aa704162a041ec807515aa50c440b880f10a21f9c33d82c11132180cbe0827307ae529a1ecc0d50fea2b521b4c47d0cfe11dc55c833123e22b2c0fc8aa705822b1c1ec8a6f2f820da442980750fda24f40324369858a277c23b887506d22b1a301c9df14de3f8c563455383f2180c1608607013a3b442a9840f25aa158c10896c52151181e9f392a88c07) (ReplayFast.packedGroup 6 0x402c175905a84b306dc8bb4193a7364c5a012c6b50cfe00942fc848903260b1a012c5f9004a4cd20e6c52107b1064e37786f504d6195c275416b886a3fda08fd1871f5100fe01f8f6680f330345cb811f03c900be03c80cb149a00bc677949f004e0e9431080c5071e18c47934079975a314c526802f183233bca4f8027071e219c40888b9101e200c3888fa912560bdca0781df26e60e92017c2c7175a314c1c381cd004e314c3bd8a4d02d6058c5d6833f1f76205c428880f04160e4c4d689af0dc209bc0a5807904b2334c31e8dbf11e25ad406a891b29ea11841ed8583014a00bc1b88d97113647fc3c38193270501e60b58c53175a0cfc0e680270ef6058c7dd88110fc601e4074865727b609e413980270bf233bc31182a1045a090c1a5896109f909be0b5807919c640ac13741cd804e314c3bd8a4d02d6058c5d6833f1f7620443f181cd04e60e1c1d2818d090b031415241cd80f20734671816b18a62eb419f81631e3209bcb9e8f5f07ce07cc0ae84851e7509be0138c530ef629340b18fbb102e2144370825919a623c448d94f50b06271a0e6c16b17da009c629877b02c62eb419f8fbb102a22b440888b90fc6204c3fd880f0d964e9ca02823905922eb4629877b072633bc13784ed19ce0734aa944ed8e1e0c1c31e8cd32c32073613997850c460bd41504079804e314c5d6807902d7068c56f4079949a082c1c392fb102a22b440888b9102e1eb440987bb19121dec4d689af067e020438680791f0a078406780c302d604bc677800d2f0a2564a7b85850d46174c31c87c881131a7c4954027804e2b8400b8ced0112293c62a820b039a33ca013cbaf011231542898c8b149e0204679877127ca0cfc4098817101e20443dd88290f5a200c45c8e83177221d46728ced0e0e009c7148cf0804f085462a8cf30712144c04489b30f021b44acc96cf12222fbc244850f19d2195c27680270ece1a7c60d871d2e15144e6798c550112293c2898ae1002e33b410681cd839a143c3b792d3111e2064402451398aa144c6768cf30112293c1d2937301aa16ea289c089149e081462a83a519e612f4bc6888e865f204c40c87bb10d223141c1930900ba0cba035c02300d5073662a8089149e005c676820d0efa0e940e68ce90a264b4c4478819074e33ca0e6c3a5002e33b40118211033a073467983791fdd17c60aa973c8bd7083480b8e8d1fe1179629091fc8bc71dbc290890c8113020c5708c55175e0cfc0448ced0bca33ca044c47f074a020c5708cf30bc6315410387710bd60ea4853881719da21441d28f6d0f0211e448880888bd73154645808315c233c42f5928f19c917ae0418ae119e233cc62a8771040e178c64583a51eda0ea48538813102e33b43dd88c510a217c45f79581026e101499485ea8be317c4a8184e58d6a13922f8c3a519e6178c62a90a719da1dc40418ae1040e0ea440787e71eda08e46d885eb88f233522f1c0830bc5179685383a48bc72b8462a833f175d164e0118ed08aeb1ce43a18666865f1dc41c996f12b26155436185851b4e16c4350889b243e48c43e585411116190419745618046178a29ecb190a5f59cc59745078b6646a2201c067231d065e1988507095a065c1818f6908063d9a26ec6c90b72135a268d16d2dfd0e9626e8cb509a231c461c83a503b2081c65c836b071638dc31e8471194d0e9661c83a5226113761d28c3909a231c423e9130874b30e419884d118e213741ec8339068a32e45f28cb707161b4c1d2963a89bb1344638809d026a008c108929b2a21134626e801707b232e42978a3d09a232d461c8b93067e118a297cc3901060f6410384d1196a3db431f8cb906d63f9226ec4dd07b230e4898833f1725137626883ff20c9134626884dd02c614bc0ec8cb28a5f0d3c0058c390046068c7098b652b71137661c8cb709ba32ccb55834117251376268816303b1134661c82c5147a0f64102808105821c1c43a87ab102a201465c409380465b4a046c08d012614ba05dc0232e9102ce05980bb08dd07d60fa935c889b123c13e844c893f3b3489c447b804647da1f5c95d0dfd0eb63ad80172c990e0e1038f0d07a9076600b81d886cf008cba343579f7a0a6c77f42dda29a4ee2141d28521fd09be78c8bac8453047401193d483df156c24141d3867a3daa0d9ce310c0e0c0430641ab89ba39a20d0d79d15ed061e74d85ed093905fe75783031dc105e64968e73020104f60118211039903ee0578d2a81cf020c00b8a2b187e03ec6328b7718ce0e3407341358046216207dc02310b203ec005862e81f7008c00b813506f2314c5bb817910ee202c07d81a3180205fc62f93f718ce1aac09e417f8f3e4ecc16492bd17a503ee00b80fa82f3005c633801716ee314c35581790a1e05fc0d18c01030e317c09ec13d002e30fc0d18c01026a06cc5bb8c53004606845e9945d05962164617973b077e48fc24f41a1804608441d681ef24d504f600b81a316ee008c1088083044a3f5409e82e921de516c7a082db216a0b74010856f0aea159c0d091ef0875061e47095cd18b612446c4413d8046005c0d18c0116ee04f4629834d17a60b2c87781d3030e3e5a0bfc01718a62ddc09e813506f2020c515802318ca1ad461f86ab018a189c78d957f095a49b446d4179827a04fe0118e12827b005c1a780fb98ca)) (q (ReplayFast.packedGroup 6 0x226c8638271075a163c6d38ef085fb540c0af802324c90bbe1c58fee8597309c9ab936e857f3f64917424b80464fda10dcc77184a123497a42178a42599c25e420f80460622104c0d301aa2caa0f3cd99276d073e1609488839b16242ee418d942e28bc19c89ee830f25b495f414785fa35247cd830505de40020a2c59d1f3504261a781450bf204220a2c10903ce156a084c1090ab6543c2d283d3031104262cd83d1031210642714107828a051c3ca410385960ccc1bd835b286103f61cd90c4817b133481a40b9a1a623e2042ca8d003d015e02b8085010602e405e8b55058a311404183d916da596418d9287187102f605c8057017a0cfc5cf80b900ae02140418b55017a081c40288171052021405c833f096a405a05ec05701060f6205cc057010a020c16280bd172a02e428780fd29820c6c6228f8d188103f661f80fd199502e608185b7017a042402b9387010a061c05c81cf22c2067469d40fda982331c0c684c6817b042407e8103017a021404182c506f204e496290db025a050c1c3838d156e319c4978c6a81db066c09c40bd80ae021495c960e80af0b1402b80850106085c05e8bc3178e0afc4a38b0e817b015c1628247057e02140418217058a03b405e8b7716f22bfc290863f1f8d02f61c58fef09d5015e05e8057003d02f60428083058a02f4083833f070e157c57a8af925660afc0e6410781060214162831b18ce31ac55b8209297a0b14635863f043502f604282c5017a0cfc0838c63049602f419f82c5010a041c631876d071a189c33288a9117256bc6294107817a0e34313852104124a1c10740bd810a020c16280bd1566041c31f82bf14d5041e558852103b61aac55540bd871a189c0428083058a1dc47f78af1017a53dc45488b92b5e2b7a05ec0830c7e0afc53a405789ca1b849c38057020e03b4081825f238e009415f82552f5a14343c58ef1017a1ada21dc2791a5510a677b838923450fdeb36866287e3189447a4265a32e31b2125c63f057e2c8a10dc2bf164d083e162802711e63db20e6c083041e15f40e68a78830f0214162824a817304b407e808506f217040a1826480af07fc05c818729be086c1f880571c1d0fc69c3818703fe041c10d83f707e20a6c0818f4e87e302e40c38107043610a41f88ea6885302e42068187043603b42148559233a0fc637183f08853041c0ff80b9270e061c10d83f700ae007c1a1855e87ef471c316421b8172061c0ff9387081a537c10d83f180ae007a10dc085020e0b1407683310ab6040c10d90dd07ee0de41f843f7a1ba18941bc922319f9086e8e690590602428a0e8c37921b9037636880dc830f537c08192cf0b4a02e4206938703fe02140e8952306f2522c0428107058a03b40c341d1a40e004ca6f8103259e02e4206938703fe021408382c501da4cac0e894a906f2061e1259777214502e602a82bf020648641e6930b002215941429316810b041c23f82bf017210ec2148187010a015413893ad2942093c2b183cc830f4e1c21d83f70436040c23f8107030e24b2214c3f70876086c081847f020e10a49c38e9b120e1272214d387010a11fc02a83f70876086c0818479020e519421486071dd250ea214c43b020e021410d847f057e11e4162854b0b7614221fbc43b043602e423f8479020e0fdc3c084df23e210a21fbc4f707ed10ee05c847f08f2020c23084f92f7210eca48801e89f311fc230826307725d4c0ff821b020611e408384f9093a3ba4a5344f988fe11841dc975303fe098c10d80b90206041c27c90151e1e0a6c73f44f988c213de041853888c31e040ff821b0172040c23f8479020e4e1c0128263134612dc88d94548877040c0ff8479270e098c0c944299d364a0488d421b88fe02e410d8c250106209c00f421ba70e086a1fbc0b9003d086e1fb821b017211fc041866d059b3f1436980252829086e10d80b9020611e41668f111dd23b3a166c0b903fe142c2ad421b87ee086c23f80b90106098c7e2866c843703f41fb82cd0a9611fc02a80b90206086c23c80831e22008427b853108525d9a1fbc0b9003e11fc0418dee859b11fc0818055125902e623f8107238e09ac10d847909f217ac2a5973b059a3a6c88d83f709fe02e2166c107238e1ad423c847f057e041c8e3869f09f20b3408185eb2e76152c91f821b06961bc424e80832632182c21d93b511c50b361988083058a0f64639896912d62ca46378c2518f2081c4e585550c7e0364b508813102e31ec1da85830ff621441a5846126522f6c5bf85fd0b624e9c16694988bd7086cb6785ea8c0f3ff4b1444f989f213922f5c6b5238d13e608391c7057e11fc23c82c50f021bc427c87672c46485227cd1c7058a1e0410d96cf0de217ac27c96d9242917ae8e3970d25c516ee85592888a63020c1628531191500863919475087245cc3dc8201003200843084531957a31fc61482071cc6323a289c29b2eae071486e43abad0e0eac14d904e8a1b265429889968a1711fcb9d426581060b141ec8b9502de1eec4098265187e24bc62044fd810217aa21fc023292d0b6e08e8361036e10fc05b82da89db231447640a78cfe029a25ac2c501da25445bb877b096913ae5bb84b50afa2c22265c3b1229112ce49c901c886b0bfc1738f9087b704cc28543718d021e1217bc4b309950a8615b850c84df) (q (ReplayFast.packedGroup 6 0x2c036867b018e25bc3bf867f0cf61bf4b85849d0d9a0f3490c85650022004ca5f964280db196c63e8c2503d20da2034c281081e403cb9d867f23e219ec23b82c10efe1d5c3af86cf0da6431c00585c51c2e006c03680692682534c2a690a928ea016416291330cf641dcbb3925103920f042898ebb090d086e1608b33058a0b044f98b19041624c41c588170f5a2ca40628fef17822cbc23b8b2a83d309141c582c5058207a410d8fef146a3744597421b871631dc30195c483d3091410d82c10efe07a433f8207100a203c3f38817058a25f423b913305222f6c5948c6f06720524a43948d2cf609cc0c78c07040e201440987f707162dfc6a381330d5631cc18686d11bf20b2448896d92e1a508a148c245058a11dc89982c1100a204445c88170f5a0e2c3b886272b5e0dea10dc1e9048a081c40288170f5a0e2c162821b052228dc0628fef1782327423b8c8085230e2c1038805102207a410d8627048a22e4162957f052211dc8994337858a28ca148c21b040e201440b882912ea204445c8627071655fc644421b848a090410388051026231463d8bdb0d8a579463841e9840e091414881e90e22201440787e70716086c31383aa8437086c23b82c118de59ec59441e9848a058c1488241058a0cdc313896912d6301c63d81e9033631cc0af8b7f043611dc10a82c1040244cc35a9617057e0f6a19bc20705220e2c19b83abae22424a1bdcf7b140654645804337848a081c1488805102222e41c5867b066e1c94afb4337ab761cd2148c96f048b0a4400f829106f609145c5833715820cd41668bde86fb00948f84337802e091619b8245158230c419f8b8a848b0dec1228c3086f70dec00b837d066f0cdc64d437d93ae0dec148821100464e3a1bdcca115820dec1a18b8a86f7007c148c29106f252c41bd8781066230c400b8ac11946081c4888c791cf232621bdcca3002e2b04650802717161aa4198897b12fe30c410389410dd25a7436086bf0b06187c9d042918522005c64d8331066f009c618891f18f10a465c5802715820cdc6188ca307b6032c10380270d560e24965829119350cde5608c31004e2e2c099837b1f52032c19b437b8712328a19bc2070d3e0cc41d0881710520a4464d877d202d0a46013938d1932328c28c8290865f015c24741e9840e0cbc1ea4165825a05940f442dd804a09c2169ca9515562f4419a8b7084fb087c16941938f02594a089c023022505f633491952c222e320bbc269000900ae025802a800b001404e8046800b007c14082c50582001429c93cf15e629a4062862b07e90016002841708e60984005896f023619ec0c9412b82960e1c5ee40f9a01a3c1c14d90f280930b14a5990810899011e095827d008e0124021801f000a0a04162807501160984160837d01f22fcc6cf83371f6e1a043d582dd111206cc6b4848281f30b14112867b02ee05f455f8f7706ca03e42b283d107550d6eb1892008257010c1ad40478cfe04ac02382c106f609cc1be801f05020b1403a8bf31b3e0cdc0698fb70f4a1eac3f38889283e0aba1bdc04706f50dfe761829b1fb50df612b8005261e1d44957804905ba0dee33d8043262d0b76108836107b90126130867b21ba010e99d8049218e010c12b867f000a0b14112867b05ba054c1ca930f2e4e185435a85aa85d307941b242dd85020b0400f80bf058a002c5f98d9f066e034c3158eb68093010c1629528800b0b14024800504c219ec16e90dc809309f4162826104ae19fca93867b0cb60dec25882e9003e090453d95030092385c2da9317297e15b4a3b93d9206208cc14d87cf233647242de918280930b14160827d06f6007c53d84b104c2095ca93867b00921b6ca73931685d30b1433d895f04c20dec258801f262e1e6c97f82ff05d225c4805437b84fa0b04130867b06f63d8c9c5816a86f709f403a82810582120c00f82c514d22bcc25293ce84fb19fc095d3e706fa0dec140877f058a09f4a5990090ab61b4c820802321f211bc0d1821121ce0f9409582c505020894296916d23810df61bd800b027d0dee00582610a4e19ec00582c112de5eb43024281a7ce19c400f847d0f060b14112826105820dec1be801712220854a93895f161a52fc140938b033626c41f5437d8cfe0984160837b058a11f423b896f131a005c10a9527268a257cafe884d21b50dee23e82c5075a149a1adc2610a4d0d0604180e085af4bac35a42459936068c604837f194507a605f80ef0396063c0f441d780ae287a070cdef002e3b92041c1d706b6275c29f8def2a6e1b5c1218331255e054c10880e1048a0b5c0668c0b01064bd41be834116c5020e04183d3143d03860c5822f01c24702120c24105820d6e58c8b3106822c02120c37b06b61dd44eb824102a6196c4be833101a60f4c105841900ea022c04891f50f56205454d83790046495c9384419866209048f489d687a71dd4617820d0a9222243d580f700ea062a1bdc2c51d210d6e00b8241858a275c1878331058229b4ab4835b143e2a94102837b08ee0904613437b86b630cc1628a1f2ad20b045368999105d0d6eab482c114da0b142fb835b0eea20bc06283f486b70b142fb820b2ad2275c1608a6d061e0cc423b8abb04831914069867f0cf60b1432d80c526aa1e943f38849118e0abc994823900be16e412082732406) (ReplayFast.packedGroup 6 0x6ec05f923f066203c420e83d7020216ac0f283a506d6049c1e9862b07d229dc2fb82910a223f5cb944127802e11c4a09940b0ed2009c1bc923f06620e3c09383511fbe0d8c06682d711a250b462342d7894a12cc21484b48203071c2188031058e0f4c326862b129e0b5a078c031058e09540e3804f0a2a5db42ef862b0ea6502c1e940ab80620b1c0e380cb247e0cbc12286570c5603a44a797a322fa02ac23291a10ece1e0407840ab80620b1c122862b2f460cbc00b825504d609a412f81c7019648fcb6589a906c214142488e9b23f2504c06d80ab0d3e5ddc2418a7f170a517c5b540ab83ca3f7c5c140318156002c135826904be071c065923f29a6029c01894b31d361194078c6b503ca04041d240ab835e071c0dd94690bb60c743ae87570a2a02ac0e394d32f461a0412a826b04be032c0dd8379066203ac2e6838f09761c7c38c85a501e10c76bd186710d02176c18e8766831b41748e4405780ae063215fc057057d196602b8806844b08948e0402f80ae00ba1d6c05707590b0e02b82c28cab015c77c409f80ae027a2c6c0570b19026611280988ca7015cad345a180ae168229dc0570a75194602b94628b3f015c2cf44b180ae12c2093c057024d193e02b91228c9b015c326419f844a067a324c05716b115a602b85688c2f015c30b42b980ae0ae2320c057213118d61128fa68c67015c7d2463180ae5322315c0571d0905ee112817a8c3f015c875461580ae4332306c05717e1182e02b92368c0f08947ff460580ae4542301c0570eb5060e11281828bef089496445f580ae27fa2f5c0572891177602b92e0876f08941db44af80ae12ba2edc0571b35171611289cc8b7b08944e045bb80ae4f3a2dcc057142916de02b942a8b6b08944d545b1844a269a163c057058d16be02b89e28b3b015c4f5459b80ae281a2bfc057141d15f602b8a008adb015c504455f80ae27522acc0571435153602b8a188a97015c50e454580ae276229ec2250afd14e602b89f88a63015c4fe452f80ae27d228bc05713e1144e02b89fa8a17015c525450980ae292227fc057148d13e602b89e089ef015c51144eb80ae27ba274c05714c1139602b8a3889c7015c4ee44df80ae28d2266c05714a912de02b8a56896b015c52944b380ae2942252c0571449127e02b8a5e891f015c51d448d80ae2902245c0571485122602b8a0a890f015c509447f80ae28da23cc0571499118602b89d2889b015c502444380ae27a221cc05713c910d602b89ec8833015c53343f580ae28421f5c05713b50f9602b8a2687b7015c51543d580ae28b21e9c05709150f4602b8a208783015c53143ab80ae28ba1bec05714890dee02b8a5c86d3015c52c435780ae279a19bc05714b50c9602b8a28844b015c112430d933a513a17bc49f203d0b2e1be84b6858b3e8421a84b28523145c5f593d684b72ad4625838118b9091602b84888483188c10442338c420e92104c039048907a641b8270831744e417a90ca828f3ef41ab908681e3566c17b832481af035c1a582c514c2282451590eb14c656c43138a4081af035c1a582c5066259cc01c80f1145a2804517838d0a8a4ef2078c62b02e5035e1989673058a0d2c4ed8ab507b226641608a6a818f19fc036c67b2f565194863829b2f5235ea021c67b1d4a0a648638e54807b054c002818a8073431c018c2c1007a01b432d8039002e031c01881e9158500c601c847700da00c41bc8017008608243bb80d7268e0da206bc0c700da196c0f440c7846600e2021c03d00da0b1451b8a031462277451c8933066d00e601e806d04820b1401c9673146900e601e82410a7a0b1401e806d048200c41bc830d102e1eb4a8c80c5292900c6b5d8039007a090433f867b0cb6456c0218aa304d2032c12a8e491f52110c01882cb0b12160c8164043858a00f40368241061a20443f1867f22b600e405f827300860a9414f8583018e09cc162803d00da0904186880f0fce205c3d6867f22b602fc32d820b01ae034c07882910555035e05f803d00da090406b820908ee14ba06bc06d007a2cc43bb824100c1010e01c8273058a00f40368241061a203c3f3867f22b602fc32d8043202609c473a8589006608e406b89f316622c043bb80612bd22da447f82c5019a082412d847708de051c22683232911035e15582ad01a6035c2d78dc4861b5a2c1d0820b146d00e633d80391d950a4601982ca807300f4120867b2d763c2c813867f2d76456c1398589052200e414d867f0cf6456c01e865b04d20954745907d0597435c84a816322150a4633f915b0b1201b432d826904aa38b4773803326a217d4aab4233858211dc01e806d04820b1451c8ca518fa08243bb80c500c107261068205046630ba036c2c5143e01b40e482050467005c55241c980da0724616821b8f0624420e4c06d184a0b0458c8477058a287c06282ca818f28c43138a3880db0b0458c82c5143e00f46178c25133230ca01ec2c5043600f40368a1f185e3094614820d09d101b6b5d82c5007a086c03692f5191231dc2918c9e80db57149598a351ba2327a034c0c50bc500f601e8913069e01a201ec67f0cb6002cb5d867b08ee01b43708215018e4e348ad85db08721544a2088a129be5cec1e696b3204e1f5401e900f2356159c962823306963e72063c21508ee1dfc48894130042))))) (q (q (q (ReplayFast.packedGroup 6 0x2de4435833d915a5e2c5be4195890601a45bc857d15fe3a040ca42df96de0cf416f4235846a45ba16cc53d05b2181a19ec483054e2dbc0468a7d067a29ec1ff833100d22de42be954d110e220c44288690fce21041b48b73141a564c24883d71bbe0d7c32b80e913524f6c5b6841f0a0a0314312850f08ad0d7e0348b7906be15f21b4c06916f215f4a818f9504720d7eb7b8afe854f2dbc1538483011a0d7c53e8b772a9a221c462857d040a01a45bc877316e2252c5b982c707ce01a45bc857d13522db420f80c50c4a3b5a1afcb6f08e20a9a16fc47116ed0a9e241806916f215f45b5813f032b023453e413f8bb21dcc09f88b3119a5c04b3c413f8f5e1f0438681e1278501a6046813f00d22dbc239819480d315f45be80d516da04fc5bb857d011a29f41028068832b0ddc5b5413f8afa023453e878308fa2dac23b86710cfe2dbc1c08b73027e37e4368913d0f062444b6c86b8827f15f40468a7d08fa2dac040820508ee2dbc91c87a910c22db45be8b710d6a0efcada8523099e363c8c2408d802e0232019cb6d16f204fc019923f16ea2df428d870f0c421db42be80c506d22bfc32b82df16c204e448e819506be3c9c8b0873311ba236c93182730c56176c0e183bd0f5a1f94456849117924414bb08fa901e60a9c33197572baa514216fc13f16da2dd45bc8b7d06d22bfc2be80c5006648fc28d870f0c42248416f827307d214fc10685470bc64b7c13f92dd01720cbc441888503be034406786390c7600242c283ff10de1f8c42084f309420a8c2ae845887d315f45bb80e714fa11c45b5808101e61e9c42093b116e10b7e16f8d7686d315f406290bd1316039c1028a7c85bf5864324825105be176c765403396ea2df428d86210eda15f41bc93bf24ba237446d86390c7e1eb442287e5115a198c1c780c523e60a9c152835301e6108c01987910df609da09fcb6d0afa2de45ba8b6f0fde21244538e6f16f902b606a8de6811b0da45b5808d027e02b404e8383804603c40c4413f811a143c05f836916d6008c5bb860b247e15f45be9353110a222442087ab280e2dbc23980f316f20c6c03a8b6d08b202e40c483bd0d3e0cc46f59728811b2ddc1b48b6b0c1601ac046850f16fa4d4c44288b9070604fc5b843838a1e0de439a862716d904fe5be802310b256d2046c023027e1e8c046809286d30da4054802300ea06221b4cb7706d2182c2be8b6d0a9222243d580f3018a15f21bbcb7716da15f453e808104fe2df21b4c76f16f90d76128931683030b04197408d830202321a6d23f2eed0cd67c090968653164426042f1868a0e0a148c34b1cf909fe3b785e4845f0a4469d40ad804602b2112c0231d41072610581c88447132424541f5840a0d7204cc0991101066633f853a8303060413f41558eb20fca092c4051cb902ae94b8653268102a61ff862f009305dc0119311002e02ac05481c7265e097c16080b516d254c402440a9869e02ac28780230662005c10881f5033206c4240822303f605540a983fb0ac615bc9638ff5024a02a41789728844707d40cc8017296602ac23693428333008c1088e9327e60664112802324e63a4a0fac0172966192c0118223045e3a4c0fa856528e249ca117d33b0447005ca59864b0cb619fc104822317c249a474d42238cfe008c1088e9327e6066411280ed044504f63408412815704f40118211071e066c05581ca827b008c9bc95c7045e008c939813c863b18947a8426f803e17ec13742e59792194213ad4fb1e2507a663d80c508fd05ae25693d306063d9a081c5f50cb20cfc19a83f4806315b4172844307820e34246862707b600c43b884df10c611e2018c2e50886040c00f803128da13342b683c1071a0f6c6a3847880630f0424686270ada0e3433d84e90d4e45941c7803107b6097c1a8814706c20fa2081c2e5088619ec1948103004a001486382c11546582c0f4945302d64e2a081c2e505820f6c30f85130d6a0f042b6816b069615642438275020505ae3bf82e508860c7437886470652097c33d82c102d50c761728443065215b41e0838d0cf612cc88242e58ada0f041c682e5069a0f6c93b8771074613a440986a706390d361a6856d07820e3427486a70ed60f6c1d1803d102613b4243434da4ee0b96172856d07820e341b484e90efe0d3424383db0ee20e8c40987fb069e3f040028109099a572c032436985ca15b41e0838d0d4e1dac88383db0746204c18ec8c5069223b424342e58cf60da4172802507b6001418e938b218e07a655181e92c150da6294838e865315b4194833f07b50ca61948163078215b41ed93e510261fec35a834b090e0ddc16486932eb24e9c2664329878212cc194849f0c0215b41e0838d0d3e0f6c01293e52562001440788110e121c3c3f388b906d21cd4287950d265a0194822823909be11cc2848db10582144a194c65b0d6a0f0424f86230ada0e3434f83db071e068c221861f06524ac21bbc69f06a21bc437b861f07b615b41c38443067e0e8440888b907820e3c0cd84b3117e1cd4384870f0a1e0ddc1b4843b02fb2da40be44b38c4e12321f4c44309d209542aa8d4509990b5e1ed856d05ae195218ec56d003e0b5e199834d090d049e09c838f1f510406084841c80834794240841c807f162c020803e81e302ac018826b04d2097c0d781c70196) (ReplayFast.packedGroup 6 0x601b853f179a000458d80e703b20194612847108fa30dc6208ccf00d252440a4864507a2310c3628253040a31140698397074a5b8cafc95e503a604c42f388cb118223243d68851060e22b407a936d0aea09f49ff406980022c6c01b8065184a11c461b864508fa310462294130bf2143c04f4065979a00dc0ec814907a2000458d80d3074a07d4099803280032f3401b83d1058231040348781188600046128d4d03b100065e6803700d21e046218c450ed20b040328c410552134c1e883ff08e230dc06a8001187a0e94b718bcd18861b141cb80370a7e0f44073821503b214aca4882052bf2074c90280f502ca232a000c63d0d8a0e5c01b83d10e1e00041cf884f0ff653d4aa48cff03b101a601b82c118820f44034808d08e230dc976863d1092229ca7b8c44811b00dc1608c25017230f4034806518822f341e8821503b231141d282051a9a0204386870f0a32310c91c80cd03be13d43689413186e21cc32b808d0bda3c7205cc911006d01a620f8037058201946208bcd12aa0f440ec8c45074a01a422d8471011a309443988ab1a9a020438680f31886077c06880cf282624442878c3d256e53dcbc580c30c7218ec2eb842a80d30f4401b81d9040a0b046678c45042a14fc0738065188230dc06a863d01ea1c3461289110a9e30f4287870f00d217e404fcdf90d3e076c0194069988a2f341cb8c4329225b8c3628227053a0f22032c7ad11621ea45e6803718820e940ec8c4502920194034841f011a30dc31e94f6811b052441987bb006e0f4423889a9184a0f5c6a6808108124f0c62185cf066247c2034cc450e1e14641e88205199e31043d388b90f4a21bc42487a90f7600dc97684f1186e11c46129739063613143964065806e076462087a510922f341e88c3d0a56242c20f92ed186e11c46128d4d2826310a02ec55300c900de1e880b9006e11cc61b8c3f011a22243d59407017e220c3f3923f05822c6ca43827309f500de1e88c3f18821de40348037186e01749e34037817201a404e809f188600dc2fc8100806f01a405c809f188617c461d8037163630fc1e88c410ef208342a4888710d20f5c99296eb1799027e1d28c3f07a202e46208779041a152444388c500d20274107833106922f34888803280d330fc620877907a208342a48889111e1eac04f80691885027e1ec809f1876052c61f83d1017231043bc820d0a9222243d588831092221c3fd88690f7600dc1ff86e12b2602ec5e68be90ffa4dc41898d3300b613744c4807b0222501c26592ec817700dc58d824306360f4461f80b907b2027c61d8c410ef208342a4888710d2564c01b83ff247e5e1c4c4908a813f00dc05c8c41187e0f4410680bb18860c6cbc38c3707ce134c1ec83ff247e027c08740bb987e0f446208779041a152444487ab111e01a603481df017603da087cbcd233655243fe40bb8dc20c6c62283d107b2310461f820d247e4274bc394bd110e222444787470c761fec3d588ad00d25e2c0ef8d3f0c82030405d833103f2460a05dc1dd07a201ec03b8037163630fc6208779041a25544ab941b021e003411f8831062a375c5e687b12b3230ea02ecc41188a04d4621807507a230fc05c83ff041a255431180bb0422008c61d929b2dce1b0cbc394bd179a221c44486390c76053443488ad09ae1354bc5805d0baa0e9424a8d82826b04d405cc32f01720f44612800b02ee056404083d903460d3c1c7822482b30b0458d8c3f07a231143b7820d286a47d205cc32f02b201241e88c3f184a310c6b488890f56083405c807505822c6c06980f5017e19fc44187e7247e154c0328239055609cc863919081730f4461f8c431ad222243d5820d017203da0acc3d1187e30946218d6911121eac1ec870d0173034c0c08b1a811b0f4461f820d213a3112034c3d3065e0ffc1ec80691876052c37083d1187e08346209591110e21a44aa8957011a0f5c26b87470d8e1b2485f94bd0b061874a4c408d806e2c6c32b80e908b617e44d4808d069609349ed8243251602cc30983b305b2025411a408d87fe01a461d83d1187e08346209591110e21a43ff8037179a4c944c4811b280901a63e083d9006e2c6c61f8c410ef20f4410680690da2078406a8c370cae56645e6832f2e7a0f9c2fc95ed03e607b44d4808d003e4cf40b78075025a107427781cb01e2571a046d73d02b217e41f3833103f233ac20e84d101b901a61e19599179900de62083d112ee30fa019c57d011a29f4102803300d22de431e80d516fa1db405c403396de065401b8471006502e64368b6c8067023453e803707fe1b845be8b6d0afa03140348b790c4a182c5bb8ee304fe148468c8033110a01ec97c83f10c761f8c9b08379027240441514037811a2dac0348b79054e174c01b8b71247e2df45b5806916f208545b680330c420efc291852b033a51a48c4403794fa2df43708b710afa2dac5bb806901022de4bb580d30eda2ee444387fb019e034427e9333006e05cc0b382051242248c28f8131047e1e543f98801068e188c7e3938901721d1c42f8316854f29f42be8b6b01022db40348b7916fa188433188ab1066102c5b8419580d22de42be8483054e0cc416f8b6b0bb206540468a7d14f608140408f9516e6052c1af9403067a1ef4464816d133e13145b8433d80d20cf45bc435f80d2)) (q (ReplayFast.packedGroup 6 0x59ec6d8936f26524db42a683250f1a259c20f871f03c501264a184a4807b00f403c83ab058200f423b8473007219ec86380790092011c06b80c5164e319c069820d124a1eac44485430a1e14dc0be824b0d6e020455b40d780160eac5938c67133231b201ec04900f211cc01c84770582035c0878b4b018a034c07d800b1a0238a408a8af506620cec01e8bf481f7043c105807901ae11dc02480c505822d2c9aa87a90f7623bc60f8473008e00e486386710d0219ec07d8d0103462bd40408137052e1adc8f18bf481f7043c03c80d708ee01241608b4b01a6577407d9346821f035c03c847707810406005841881af035c03c92f5070e15fa07dc379218e0b8206bc77d009201e423980390582431c06293332ce64bd475b837901a60b8403fc33100162d3453c833b007a2c52024c2c108e611dc01c807901f601fc863804901ad03ee00083d919960df422e8b3a80f311cc01c8477058201e4000877101f6187c1ec8805102e20a43d69017091a111459b40fb88e6012403c807f08e600e416090c701af103c087803d039d01fe239804680f311cc863867b020201e4bd18ff7038e06ec0d7946880f3189c33d807908ca3d447fe80fa80f30014239803901ae101431380470582431c33f867b287655b45b480c500f2143c03f410188e600e400280d7080e189c33d918281f7031403f40d78c4e11cc023867b1d4901fe23b80d707b60e2c3138473008e0b0486386710d0219ec07d8ea91d0e071c35b827316d207aca98856b027a01fc0df8559003e420420792f30656195207dc67b0cfe001486384730072011c313905908ee035c1ed838b080e5eac8e2918322ba17b4b9d96b3038e23947e9830b0ad9035e31390c70cf64164ae1888f10320e9c44288b908b6035c37095ab0329035e8638473008e189c7f695c3111e20641d3854d0582145c44187e708ee001433d865b07aa002cab7931704e601fc0d1840f0c3e08e415687430c864c341c681cc80ff11dc2398049066205dc03f90a7006101fe33f84770c3e0cc4239803908b6431c3388681000a19ec1ed83eb0a421dbc25e8fed01ae221c442854d07ea1eec434884102924cf403f8125080e4c9422c845307ca107cbd580bf0af207442ee40ed9cda03c435b40b78cf613ea055c37906a203b409c84b9042a0dcc9e580b6811b332c24684150bc101c61348280808f09a4023405d8a5e521c2474005800a097c055867f0cf6415c6bd829901e2456a002c65b00e20014207805d0cfe02ac82e808d1a0a041a046c08d0cfe14947a7408d8cfe19ec8e48071000a103c33f805d20ba341432d8107011a01c41e6408d80e20014207867f00ba417468284510cb6082405f85650ace023407d84ef238503ee33f867b2e4a26ea046c05d0cfe4174038808d243219fc02e905d00e200142078d050cb6041a046c071000a103c682865b041219fc08383cb181d01c602e867f011a11cc055905d1dd201c2055c67f0cf64722046c05d01d60402038c67f0cf6431c778405d800a0b04863808d07fe01742a9867f0cf601c43c184772e2a39947298d0f05360a64717915b0c0623fc30b831f01f501c604683ff296619fc23b80010582431c04685530cf602ac1ec80711cca0eec729833f05320e72038c3d907fe017433d81cf00e2172c1fd86dd02be04f4091860d000623fc08f8aa302d23962091c2fb2a623bc2055c2c1218e0234055810f8c9619fc2a9867b1cca394c011926f08de0a3c5b48570815702341ff805d039e01c42e582fd07f5023686380ab00ba154c33f867b05821a04338810f0262023476e8f330b8e35f48ad82e705fe3bc41bf953102463c1a098c6710d0219fc33d918d20c6171c6be915b05ce0bfc778837f2a6243cc091c11d027a0c8c188408d80020b04055805d0aa619fc046829b2071023601d867b0cfe385c01c847d0472196c14d83c5103a208414a91ff249a3fec5b4904b0bfa02346dc86290e1e0bec3b89531027a1af4a30852f12e62cda087d01b226a0a6c78b40ab80ba0b040008603007211cc11c800b0d0219c4087801f000211cc2a9867f01560d1401e83d8821f088c65640ab849e52442b183ed0046084405583650d62243a083c41d1d360822080c0050cfe19ec32d8101041206342928e9a820319fc002867b083a14940c640c38716188c1a282072cee205445688111172205c3d6877b07260fdc07a966b28225be42ea85d10186030431c81650d422b6408387c681775c54b0a82bc8173091414094b2813f0c2c7cd408d889254aa03cd193088e467a034d4f31cee5d2c100406586ca275c0328e9b25ee048c9638b9680cb1c9c337807880030f4401b81d9040a01940008c43188a1dac61d83a52bbe00ca032c06900ca309401b847d058d01a60008c3b00ca309401b8291179a1b2c1cb8781058231040348c370c7a3114667831b07921c3c40d406988e200da032c037002e0f4401b83ff000230ec1ec8381186e11dc6208081188a1e0491f86231d4a09b4134928103f2100caaf40018002057c01b80650f0235c4488964f215d01961e880370a7e039c622800118861dac0328c4100d211c49d68c3707ae558446840699882310c1ec800107a230942d0813f06623e52032c037074a310c1e8853f01ce0f64102847d08ee309461b808124721ea43dd81710065) (q (ReplayFast.packedGroup 6 0xc67b407f80062bb203cc003156501c6001824480db000c197405f80062e6a02ec00315f1015e028813b1f91012600183a5004e335c8a08dbf0969011e00183d2808716c4193403d895a1384833403982121ad2018c25b07a9002e15a9512800b4c1c11740038cfe000c002847d00e200e4036800508fa00e403880490062082c01e82c1017e005c00580470f4a1eac3f3881512620e8454d833100861cf49d2840e808f082c07980f52a32020406a8a708017001400b800b017e11f401c803100920b04863867b071601e402b8047169a38a453c40578cf6431c002807108fa00e403c8049071602fc01882c10662103c11c804301a60974a8c404380162d34714807e800b00c4024803d0582015c02180bf001600140bb840f047201741c5805f16962d34359807e80bf54643d287ab0fce22246d8896319bd017697a8b3f2c4e4c72021c043016d015e0218031009200f416090c70cf60cc40029316808705dc02180572f46029a002d673167e001202bc27300060124018820b007a0b04863867f0cf6196c08390dd06f24bd459f805d07420cc420785530472031402b405d967e205c40787ad0fce03d406285e080af09cc10580f526e61e943d587e711120aac5a5877d25a61474383404781a654642f98060808700f4a594005817e002c08a962100c1000e023803d218e19ec0029715081e000c06c8ff68007011c01e80052e2a103c198803900920b04340867f2b42193c021800b11fe534406597a3027a446c2e185652342136c9a190db042a000c3049633279a59cc1c58fb119dd010e01e82c10c9e011c0029715081e00e486386710d0219fc33d804321ba54c4ad188fd027a446c73581ed09b61b440078019050a15942e0938b24224e749e48d3712ba0a6c2ca918280872da424e80431cd60fe434a8563248100160238031009200f416090c7000a19ec1ff847d01d6103401d805716d2193c02e840f018e1c5c04688d7265e017a046c33104e60234a60850f02fa34ba063c047058200f402b805d081e0cc45b48273218e03ac206803b08fa0ffc01880490ce21a04002813d2a6258443cb805f011a34bca60405f8cf6196c062904d28823b241c3948e80bb14d40c3902f0279015e86380eb0a4d011e20880468087003c00c95d8806305dc160804300ae205c40788510fce035c018805d06fa14c49b7936d2cf60dec20f84370a9500c606b81770086015c40787e700be0b042898db10472103c198803080bb035c0bb804300ae205c42880c7101e1f9c024803d0582431c33f867b08fa085401c80e70202017431393592ab64c5c1398b692a62521cb2d853880bb00f4160852f00ba154c994827304aa03ea080ce651a1e189c139805c81cf00f416090c70d0219ecb8a95a3081e0366078931681af05dc021805f009200f4340850b0a12005c24784f90c4e081c9f1891109fd031e021803d218e001433d865b1d0e031c06c93290a16035c24740d980860b0433d85310a5e035e313915c80af00f4024805f01ce0b0406c8177218e19c4340867b01ae043c1e0801709d6081c30d83a10202106402b91e3262d043e0bb805f00921dc440283a30406081c198840f047236c415887eb10a2043c16b84ae821f4ca41eb867f0cf611f400b81d90072108431383571cca14ac0ce946881cf142c2848805002e081c27c40d98a2614c400b8805040e118206bc65b000a431c74380c7009219ec06c932901ae214c13987ed1d9636c411c840f06620e8cb4587710201031e77e90268087017c024803d0582431c002867b07160f04285853108fa036401c807901ae1014021407985260a2c82c405f809200f4160805f1106223c3f38819074e1f5c1988177081e08e42858db10a61017e4b18049807a0124626803d0582012458e84f701a60004062805f189216dc2f1405f807a012423e8c270a7e000431382c1163a13dc06980c501ce2aa42518c46809300041608005018e1e943d388491082012428b80c501aa017c591847d007201e4590842108be100422a8627164d01e6160804900be086c591405f8582012428b80d50002031410685e3164d012606387a510921f9c000803d0c8a0364b3d82af1b624dbc994936d04e608e420f80fb2966017c1ed80490c2a027403c405f807a08e407d94b307fe0004863867f018a017c10685e3016e3014630817704e203c41ba405f80be00142d990c70ce21a0433f867b0cb6300462f866906ea4c9caa981c70252163c6d3889b24620f8c269934081f7431c002867b08fa01c401c840f080a4c5c0788e4881af191407d9328818f035c0638001018a2f0410280f305820014073861f14d62adc23e862700721014994884b10824ec455540c7800219ec1ed847d0072031c1d58627094a4cec72540c788fa00e403882c10a2e036432290c70cf64c5c13982af0fd6214499483d7018d03eeb5482ae81af000401e853f2966225c024861f02ee01e444195c307550126024809d00f2220c25e83aa80f30b0428b80d90c8a19c434087e7109259ec1578db126de4db42a6827304720c9420f93272aa6103c34c81291f5901261f582c10a2e036432290c70cf60124aa688830fce2124b3d82af26de4db42a68273064a107c3348375038e4c5a024c2c10a2e03641ff80050cb6154444d92312406012444187e71092) (ReplayFast.packedGroup 6 0x18644348851260a02940ec944d243a15040fe889080fb035c007807d0159003e01486e1015a035c0068061175238a406f8f4315160b440078bba805302b4006802900c238a400b8a8a8053035c056802900fb17644ac4029801a005c06b877b015a0e2cb618815115a00a44748b00805300a41c58657031a2d8c388800d042a29fc3708def124e24a406b877b015a5b0c4078803247e082c263850f071e030c882825500f900a6006821514fe1b846f789271252035c3bd80ad07165b0c40888b90fc6205c105839306a6024458080e921b606340a18959018238dcb7c84c70baa174431c86a10a1e1f240ed802902ca03ba048c77b2d862054456880f0fce50cc98f829524bd003e1a482192416545c73396af001e0edc048819f24d5035e0068017015a08240738081014e035c19881350242043c43a87ab102a24c206bc20901ce02b404080a70ee2076a056c0ad0afe166c291844c815b03ac006857f0066188c1c584c7040e02b2006c0d7001a00cc0539103004d0036afd92b9001a03645cf400d81ae03642bf8779041a4b444de92dd018a47f44438883110a223c9ba87470e8618f431d863912a6200c43787e31082077c0f080cf01a2002422b84590762101c2c38113021a13cc2178979107e20f407787c7059e0644006868a821b0ec4086842f12f247fc41e881d0f8e126c1e34113843a0884151410d894220741e38499092e49d2006c587080e0ec408687d501de5594151822106aa0034089842f107647fc452881d065243c408b411389e6128445b8328821b20fc45e842f065213ca077c7e10faa09dcab282a281b3035c019838b1fde0e7206bcbc301b20cc40778a850ada00cc10580d70ef625641c58623100a38dc26388110e86143c45c872f0dc6120c93b811281b3007c06b856d04aa0434019812904162454b5088110c7a1f8c5d1961904e60364152838b1785036606c856c821b035c3128b9881df058c0778a97003d03be077801e81ef516416e40ef81ee0434019856d02c62bcc0779101178503be03a81770bf209c409480d70ada48fc06a80ef174658642f5831d173103de01980d70ada08140b18b891c5202042418bc30c460e2c4028129098e204c40b850f0f761eb407b80f303c202fc231816d152e04b436995072a710436019856d021a1eac40a8931178504362b680f301b303145cc40d38b46397a056c20b002e157a025c10d1fd500de06c804b006e0f546368c6505863b8c44488ad1fc22c9444288410a4202b462580d302b2107c8f941598cae03a401b923f02b21272069c0d9009600dc6368c6505863b8c44488ad1fc22c9462b80ad1896195c0748885108214841328371247e02fc9d8845908ae30cc1de841f13520f9c8e281c3037a4a5cbab40ad81b2012c01b8c6d18ca0b0c7718889115a09946a7404b87aa005c55a82050096300c62b8c6d1886148c38880d90eda09941ea80c5070a02b43998c4b077e11c461940b1a8d20efc91f918880970364636876d18860f540258b250c7e034c00b8ab5040a21b2025cc43034e1c7c1ea80d918da099491f80c5002e0854295930702fe2ad405883cf040a1c54025804d015a5d3c0328c4b006603a4162949b06423d320bfc52b1eaa148c62b416ba72e3734b3140a384c2028c82b841704c2028c91f855b003e074c0b58f65007a0774227844b0b32071c0bf41dd84c202f41d241d384c2028c70781ee8147007c91f83ff03a618b420b84ad03ba1b8c8c285ad053635f40f2895d17ae110405191ac83bb12b40ee41d3803e12b491f83ff082e074c0eed7130b5a46020e9d63f095a4d84b378ebd0aae095c3e88f7d051242320d1c1cd1cbe04d20a4cecf05fe0a3209fc1af068a04fa045c4eb0c460492041c24100c3020c64f8061002e2b12007c00f0032022c2de40618106327c0b1806106622e3c9fc8343059a3292030c061041230d43bd9779191e04cc5c7406180c204be154812880c330d45998061194a2e3c104877b025e2f8c0a48ad90266323a097c2092b3232540e98c8e80c313941048c35122a204c3bd8b3300ee01ec1028083193e261c4c28e2b0ba208540608b8f2d7625145f1824303ba01840d181e110622b64097800c83bb13940628c7c834708243bd84e500c25ad40668c8307c2586417884a71929030606080cf00c1020e61a9673010630d4562833f171d020e04181a30a7e2e1ca0e408389ca32946b4888f1032020c3eb8c348107139410489770105076e10383a910261eec744941083b30d140a585552806520c01441d382660cfc1d74065895603c4ba7400380060192013c003004d00be001802e83a3000c1b541a1800606820d2c0030349073e0018468839b000c26141cb8006106a0dfc003097d06be00185968243000c09041958006167a0c6c0030865061e00182468303000c8a0417d8006333a0bbc0030c9105ce00182b882e3000c319416f800618c20b4c0032f41059e001862a82bf000c39341598006181209fc003063504f6001860e8277000c974413780064b9209ac0031be504c600197628253000c163412580061672091c0031541047e0018c20821f000c585410980062e92083c00315ad04060018af681f7000c57840eb80061222073c003150d03660018c6881af000c5df40c780062b9a05bc0031531029e0018bc6811b)))) (q (q (ReplayFast.packedGroup 6 0x34c071405980da0184041923f006609ac039825f04d23aac7308e5b0b1216cc47b889b240604a415491671f7e3b1c11e838d00b23a641878e87002e0e3c1a88781151e10ec076407380e611fc0308083041230cc0e4838b034a23c44088c810fc6059c045c27303d20a92039c075010604a412f82a9001a5aec039838f014a08c4053808b0196024417a809e814f0034118825f05e603c404f40a584be020c91f80331fd6418c03b8581079a385a04fd23f0066027ca4d80f900ee41c2048c269025248fc0198091013e0adc0b091d100ee423a04fd23f00663bc403b850c812348fc8e686b70dee1bc421d408ba47e00cc7228fdb00ee3dfa044d23f010640742f485ef00665aec336902d1cbe04dc1c7949b03f6066416c4087801a48fc0e0949b1d9e0c040a3407faf26062a03dc2ff1f5100f601e901d013e44e203cd61900e101de09482a90b665352039d23f0066456c7438083205a41f447b87d91b5500ce039923f00660d72039c2b3025100ce128803302520acc02fd23f1fed00ce12b825504a204a415981c1247e0624019405d8366003202dc1bb2c5500ce0048f03066a0a3c9c8801e80533d8c006400987b2002402e8009005203ec177807880530024014810100ba189c00781cf00f220141c58811117255fc013402980120174313800f018a04a40e78079100a0e2c9f18813102e204403f87fb0f5a1f8c45c8bc1054a041c139865701d258640b793db04720b2c05b80c7029a1b2c18b82c92aa6048c4c18523004d0026014800f018a189402d877300be00cc0048ab700e62a942ec80772f1501ce0078029018a189402d805f00122adc019877300e653dc03bcaab115222e445888450a461a94b838457155e107c21b4073801e00a4062862500b6017c00480330c7a11c4554400986a604a415487730dc2003c0398815115a199433186390bb20022039c9310af62452004c20b102e20443d687e301e603d400480cf01a2021c3ce81050fbe1f3c13b82a505460e1c3c840338c4a187c5588af5071600ca02fc625247e2a7c014805b00be1b84006838f0d4e1ad48b2405f8c4a003c55b8af504163a741fb8adb0bb211c4030405b8052016c57a805b15f6003c03b83790c4a031455b8ae504161dec9a392ef2d8638dc1fb80cd03c21624409881710221d1c31b88690f5a1f8c07982a5001223ac139816f05960bb45748aef0926136202dc00f00ee0de4039923f001e01dc09482a90c4a031402f82150f0201ec078825f04d209ac12a8edf1c7255bc1c78f590b1e3bb402d88eb033636ac79e87db09021e8404383ff262e2a3c21d407b8eda0de4312800f018a0b2c176807b155e2aac556851b1bc6124c46e92630f5a077c0ea80f480bf00a403b83790c4a017a03ec38d001901de03e807680e72ad4105807280fb189491f800d071a457203dc625001e082c9f184e715b901de0068625001e03140148af5247e2adc105877b070e3c9c74e92ef07ee421456d822d0b9e3eac238973b00c20eb4aea407389ce2b8a02fc61f156200ce29984c68053003c06281290a7e011c312800f041a00cc01483e71352107c10b800f00e6017c9684073910a210402f8456806700cc57482ef155900ce00780290066219449a4033801e0ffc019852100bf147457240338c4a2dec106877925a20fc48fe8953137a22140f080cf01a200243a3863b0c721f8c420811308b2115c2c3810d083e053c26c40298a7e01b2007c00f088600341f583ef09d5003e2d784eb001a0fac1c4805f001e00a4355803306ae14642bb83312d5e040a019c52b09d6504c019405f89d61c442a2800f0b5d00ce21a800f0a8a1c4400683eb024a188c77b4029811610e4007854500520fac092805f09f218f4019931a80bf085409283d90a4643ec46e880d2e9a0d5c295819d08e202c427140338662017c34f8439006600a4092876d19d610e41f5812509c618f447d866480bf10e40198781001e15143888029024a1db439788dd101a5d3448883568067003c2a2871100520fac1c981250eda10d435286c30e5e236446988c5060e267c31e84e308e213e2007c00f0a460f62007c3eb005200cc092862300be003c165833104d62524186400f87d600a4094803300be1e0410a8439001e0d5c29586692d12505c30985c9056e4a5a007c1250c46124c007405f824a188c01483eb086a1a942dd830c80674b2c221402987160faa007c1250eda0c641f5400d8066003c0068471001a005c02f8a8b00522ea202fc073015a082c02f81091722139c5d0405f80e602b402f862311e1017e02f80730ee24d24056407380e60e2c5d44073801a005c1c58a8b00532e7c00680a7015a380c6df848306620ce41668b5e801f00a4006800f09061e0406b877b015a01cc00b8a8b025e0204587821503b64f741988b5f0da605dca7e80712a72397cb0c865702ae18441b683dc80e700a4056800d002e01cc54183a5010224c4062839080e7003400b80ad01ae082c039838b09cd01ce00681870052003c24180ad01ae082c1ec838b1262256471b84631022173c3a18331023622e404480e2805302b406b820b171e2dfc5c196bb09cd003e0068017015a00a403e8b8101aa035c31e89271252003c370877b04160e4c6f78a7f122a246c1da80732d4204544098817101e01ec03b85d50ba2) (q (ReplayFast.packedGroup 6 0x3a6c03981c705d100a600e825f003e007412f826304c2000c01494df293601c2014c01d0032097c1318261001e1b84019800d29be3a6c85c820f15190076001800f0dc2006491f8033003a00a498b8d7b0bb200dc00f949b03464abc0e54037a47e4c5c134949b247e48ac6bd8037080e01fc02686ad2e764562026c02b001a003c370923f00663654a87879b069a0bcc0888fe71db2411c13e81f7200900de006923f1af648ac203807f0d3e5acc862402b809a402a014c01d247e4c5c001800f0dc2057c1dc8067004a09ac137800c803b0074904801d00ba0704001401d800600cc00e80f104e1007600181c70066163425885df0ea64a940b4400380b200740018019005200acb19949d247e018479540358276188c0b5402b8032000c00e9427005301f491f8054803b48fc00e825f21ba007412f82690006006491f802900de02bc7fb4029803a09a40018019247e00a479580332f4601e2014c01d04be09a4001801905324f24bd1805e803b007c0078003227648fc316829d04ea0a6470791dd006a0032001d23f04c64374007801904d6098c136805f056a009401486e1005600dc0e18fcd036a06a40ae801d2412000a02ec025001e1b841dc815f04da098c135800d003248fc02e80292aaa019c5e494b3042a3ac40cb82f71f360c2c80a4067856e00cc0334077a47e3e447b0829b1d6901c600f8019247e554438980332c32003c37094b32a2e1e4a030c29927910066b5d80610552003c3708019010601c446488db001e48fc019801f21162534135826904be47246ad8ea480e3003c041807100ee08243b980330fca22b49ff8c272c3209cc2428c2480e301840418209001e1b8400c807080ef020c00786e1003208240eb806100e310a4006401985520d02007c12900ee01b4040800f0f0204a400c82b5056e502c488932f00e212a4840902902c21bf2040c00f00da1e0409480190bde021c040838e810f0b940384081887609ec2e2407fa47e460c7979034809b48fc876829b1e0900f618192928033006412f804d0032098c130803d29be01f691f939d2c660a74795404d8032098c094800f006601347c985df079d018e0d5800c803348fc86e8019001e09b4019812904d2414c7c98063057a4a5407f4019a47e437403f807d001e00cc23d808105ba0064a6c8028810300f491f826b01964f240068299060a3ee203fd33b05c101f691f807d00be5e8c86e407d801e00f401996331bea009413585bf2b0600a409482e1006e586405d4037856a00da033c36101420a1a018c03301ed00668ed800c8007000c0f8400f801e00f4054800f0062083a007c03d0032003c033808107aa0e2c20c4067956a0e2c57d400fa47e003c01e8019032a019c8ae405580aa4372037d23f2c66145486e40198062003c7438019003e01f457d956b18d900de0da8fcd00de1ed200cc00f006201c401e826b1d0e48fc12f8297019604a40199619035e5e8c72d8fb9060a0032007c071003204a401996192d960d840078d4501b60322007c1290032003c0448037010e002403f84b6811300ccb0c96cb04f6195c074846f016610f2043c00f010e002403f808c810f082c007837925f6205c3d680f3018a002465f807f82560032007c03d012e00f41bc8019032a00c491f83d5001e081c0338db507ed006600c807f0116021c044819504e60cc41bc803d0122025e040800881230f5400782070742205c40888290fc6258c274806708320a9405f848b1cf212ac19b408b807a0de41eb8019066202240ca8067001202041ea84b7040e0e840a58813263621a45e240898032097c018923f245603c400c408782520b6c06d407f825201de019807880cf188c0d080810831006600f812900660064a818713293642e200cc019045a0f5c1bc803d0b72019c062949080cf16e409d81290066019c0798081156a1dec10596c115362a4c40896190fc62d5a039c04d2a061c4c057835b0085019e2dc813b025200cc3d287a710921f8ca7a829f012e2a4a00cc129006200cc13883b9019200cca818713127e00647118248806300c4031c01700d900c602c826904c204a40198031008a0e3c038961906c21ad402e40319a1609a4019803100860322018d43900b212c41348261247e018c018836114f63b3a018c06700b237241bc8269007a00cc171817128ce1a5c9668031003e04ec2dc96c11525018e164943900c601640948dc901ca4cbc033837904d200f40199503065a1af43ab875f057a09cc1b08e2502e24c1c0188393037e52cc10a90b3031e002410381a5101e200c0398359184501ce4018c1d060e56cc08f863d182d016602c8073002e05a2039c0590c0603fa02cc26105c100f602c806d007a01cc03b8129006658641368261247e0eb4b058017271a37bc25482cb135251dcb86819280ef00f402c80b880e701c4036837900e600f4136812900b200cc32b80e92c3240a4820846f05da12a2039c12901060824019847f186607240d288f1102232043f1808b2c3100f602c8061041201cc2e78077007a11fc4ac8c32807b00941318083247e003493b803d0112021c03f407780e600941318059010648fcb5d902d220a4594180800c80e75aec019805904e2020c91f80731d0e456c83e80770b0e01548a2407380da016429f801f01c2007c01992770cda) (ReplayFast.packedGroup 6 0x6eb8680cb042a11c4a098065036200a400d86932c9e472a00dc0f104be438200ac00701e2032c12f800d017a008c00d4011800e00fc70b83ff06620d441878015008e416472a903500220094446402781e2097c006946f1e8d008600280cb04be0034108838308f6006c01086b5000e02f4011c1d1009500860c2815328de486c3e2842c802f001c0104011800e415c72a82671fcd0016003800507fe095400b86e10022011c53b825f00764134010d0571fce141c81a4011800e005c12a8011000a10741ff8331042a1e04238941312220084011812d1a624d2cb8c970d286e47946b880570286413400083d902fa2b62011c00d04be001c198904d009a009c09983d8802f0954008800504be0d44003830f20ae416472a8fe7073240d200ac00708e21ad405e804900890046002800d0046005c1088185262201ac023815304be29dc23d817b0d6a15cc8624005881a00ac12a825f002a00c4023845b005a00140298561259e3f6496a81412e1615940858119002206e40348d8c8023001ca86822f087a395c7f4905f1db641247cc821f0f1d0016018802b04aa005412f800d005e00146f080470a5a0044b86932d07be169423381828023001c07e975a800b097c0178037240e5c342d286f70de2004401e815b0132001201bc0071c0900be1988007005e4164b3981808063001c0158255002a097ca0984710a5600dc0188053292e4b3c0e281ad2e16409c1b98138806f03746fc40318662003412f82150f02009c01885ff07be1a3c09e82b705760d2c38280090266049a00ac00704be0ffc1a8830f002a011c22d804e802b001c1a8917504be0cc410a84710d6a009c0188053292e005415f92d522ee1d5c2b282b50156544c8134031800e12ac0a8975a804f001c01383a5006e4162015c25f001a008c035809323aa0de401c8031081a001c2878023002e058c02c975b0736401c015817480b3005c1d280c50ad1013e7f38ddf207d01360038e1723aa38ec7ae8f751ee63abc7b38267084d012e003830920cd0116003804b1cb500f600390548063001c76c402b87fe10340238f8b08b61eca012c00714ee553a00dd027000f003401580450036001c018803c8037006c11681b3004a0172022c22d0056001c2e7803280874a04a89403d803617ea015c02b007a032c026403d81e200ae022802b000e48fc116922a805709ac12a803d008600ac0e2804f247e08b470b892d1af6001c6b0923f045a01fca63826721160a6c775404f87fe10c40364043807a010c967804c808703c40214045a47e0112026c00d003608b48704043807a4b3c015d23f001a006c116879b05e600aa01ec043001a48fc135803d04aa04a4154801b000e08b4738807f26ce35ec0158f1f2ddd010e07880cb009900f6006801b045a1d8412a803d0ac2014c00d8129004607140db838f009e504c2a7804306a1013e094806d008e10340b385051351010e3a8875321ee18d201ec00d003608b4862401b8036016c02c801b0086013c006805f087e00f202fc0f10087010c34985ff0035016e2d2948a8087010c02cc01b04520136006822d1e8d010e021801b03fe0954094804d00a6047416d80e5247a43d41c78023036e0d8c1a8404da47e08b46ca923f001a08b4185879a8093009c11980488087003400d82290079006e021801b004a08b4135804c808704a400d822d008648fc02c805b0d26549402f83510dee1bc41508ff680bf001c1b3405b801a48fc116804501963d1a02cc01b00860954187834b0d6a003491f80590196011202cc007045a256c0308e871f52456c7d58399061641fa021c1290036001c11682710486003402190792559011611690dc8087017c006401b803610fc008804306c253fc14340438036070411680b4806700cc138401b80861ad4022804304d61a4c003834b2c6e4c4cbac801b25d64a0c001404580860094022822d0086530c006949b02910116116800705ba05cc0bb805a8087010c0788062808708b491f949b262d001e134800d0006007c02182f927ce0c0491f822d04ae09b470b915b02520aa400386b5008a04a413682571f260162003d23f07fe33ac89d91cd20fe451c0988006808b007c006804305f248fc11682d48087000c04e8071008a019c00f8257001a2a3421f8fd9008501c600f800d095a1ad4033c0030bf2019c7c9815504ae002e047804502520e3c87b96ff0456002c87140678006027400185f91f26003403a801f06020be412b809500ce01be05f800d0252071c2ef94130766187c081813501e61e9c3d587ad1172205445892fb2f0a1402033c00d003e0bfc173923f045a0524a4d807680c700f4006405f80be3e6c18290fe80c308b423a405f85f201ea02ec22d24fe3e7a02cc5df24d101560c48f2d00110136956800c809740ec02590628007000c094403d895a051201bc621009100d609f8008803348fc8ad8e8700323c9a014c48107f900760068331006606cc01e826329be3f541758f8f1ef23e242128e3c803348fc0198212801f097c00f94df293a0984131825f23ba062491f855b001e002401a9390801f003c12f91dd00c6098c2ad8261031200cca818502801f097c13091dd0312098ca4e855b242e071c0f286fe8007007401485a9003a097c0078019000609841318029293a477400f86e10066))) (q (ReplayFast.packedGroup 4 0x1c00ac57b2241002e006923f0ab63e4c00180010016007c09a8015000f188c1c68006801705dc72f839505ba1a4c00580950b61002600d80092f360a0a00dc01927222a7a00ac015067e4d3a00acab706662a72008d23f000b09ac002400b814204a2003c007205900060028379002201d4130801f0252027412b80950036156c0aa8f93071e1a7c005806f21ee0ecc00a800d00120004169401b8022025412b809d000a007c53d801b03ce050200dc011000a1ad40514017800e416200ac41700230044128812929be0014107841d002a156c11b949d0026005ca4d8e5f003e51ec24e811a802f3e4c2ad80430eaa58da00ac00d0022537c20e8005041e04a400a8371002e526c15b82b50f6e006c02882588037007c2dd801d018a003c02a4017871e066c12881292c32005c9b181b70ac600a4a818084802f5864a6f801f14f63e54bd3961b0a05005600894df083a0014107838f0336094409482150902005c0289363002a158c15a82790b6a010200bc009003e00d49c8401580a24d8c0e2856728161d3c3a9809b2a25004600280328003001c099833f00023dd4757844f1ecd001600182690042095400280cb04be0ffc00680f1004e107401f80110dc2005411d86f70de2227400d804706de11ac1a590e12aba32bc9a18179002d) (q (ReplayFast.packedGroup 2 0x14000859300050006008800d0002098c00185f9003e48fc0e680170c460052000c12f001a48fc003826129be00240018001001e007c0e680150c460e3400c4009800e094491f812f0ab605540018001003e169c900801328b25274a6f826121620e5400496372a5d001e006923f0016000c000801f039a) (ReplayFast.packedGroup 0 0x247e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35391 : (runProg 6 (evenMask 217) (s35391,get4 s35391 0) p35391).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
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
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h78 h84 h86 h88 h90 h96 h102 h104 h106 h108 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35391 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3586,Z7215,(R u1 Z3 1)⟩,⟨(R u79 Z757 79),(R (R Z4815 u90 90) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1821,(R Z5659 u96 96),Z1821,Z1821⟩,⟨(R u49 Z2719 49),Z6667,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z159,Z3756,(R (R Z7357 u44 44) u108 108),Z159⟩,⟨(R Z1070 u86 86),(R (R Z4970 u90 90) u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2075 104),Z5766,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6828,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4086 u102 102),Z7639,(R u104 Z392 104)⟩,⟨Z1303,(R Z5421 u90 90),Z1303,Z1303⟩,⟨Z2338,(R Z5871 u126 126),Z2338,Z2338⟩,⟨(R Z3120 u108 108),Z6960,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z605,Z4580,(R (R Z7760 u44 44) u108 108),Z605⟩,⟨(R u22 Z1505 22),(R Z5543 u90 90),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2541,Z6298,Z2541,Z2541⟩,⟨(R u127 Z3296 127),(R (R Z7077 u44 44) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3635,Z7238,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4850 u96 96) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1873,Z5705,Z1873,Z1873⟩,⟨Z2767,Z6706,Z2767,Z2767⟩⟩,⟨⟨Z194,Z3800,Z7440,Z194⟩,⟨(R (R u22 Z1098 22) u24 24),Z4999,(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨Z2102,Z5786,Z2102,Z2102⟩,⟨Z2966,(R (R Z6874 u44 44) u108 108),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4377 u90 90) u96 96),Z7663,(R u65 Z446 65)⟩,⟨Z1381,(R Z5459 u96 96),Z1381,Z1381⟩,⟨Z2362,Z6019,Z2362,Z2362⟩,⟨(R Z3175 u126 126),Z6986,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u79 Z657 79),Z4636,Z7794,(R u79 Z657 79)⟩,⟨(R Z1627 u24 24),(R (R Z5559 u90 90) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2573 113),(R (R Z6430 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3357,Z7116,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,Z7262,(R u1 Z45 1)⟩,⟨(R Z941 u20 20),(R Z4872 u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1930,(R (R Z5722 u96 96) u102 102),Z1930,Z1930⟩,⟨(R u63 Z2820 63),Z6738,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u22 Z250 22),Z3858,Z7488,(R u22 Z250 22)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5018,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2144,(R Z5807 u102 102),Z2144,Z2144⟩,⟨(R u63 Z3023 63),Z6897,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4466 u126 126),Z7693,(R (R Z509 u90 90) u106 106)⟩,⟨Z1407,(R Z5489 u106 106),Z1407,Z1407⟩,⟨(R (R Z2475 u40 40) u44 44),Z6095,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3237 63),Z7012,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u78 Z714 78),(R Z4692 u126 126),Z7841,(R u78 Z714 78)⟩,⟨Z1733,(R Z5582 u90 90),Z1733,Z1733⟩,⟨(R u113 Z2624 113),(R (R Z6515 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3439,(R (R Z7147 u44 44) u108 108),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3710,Z7289,(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z4899,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R Z2001 u40 40),(R (R Z5746 u96 96) u126 126),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2881 u24 24),Z6777,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z340 79),Z3880,Z7604,(R u79 Z340 79)⟩,⟨(R Z1286 u90 90),(R Z5039 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2236 u108 108),(R Z5838 u106 106),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3071,Z6916,Z3071,Z3071⟩⟩,⟨⟨Z562,(R Z4540 u96 96),Z7728,Z562⟩,⟨Z1478,(R (R Z5521 u90 90) u96 96),Z1478,Z1478⟩,⟨(R u49 Z2524 49),Z6162,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3259 127),Z7040,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4743,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1788,Z5615,Z1788,Z1788⟩,⟨(R Z2671 u20 20),Z6566,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3525,Z7173,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3594,Z7219,(R u1 Z7 1)⟩,⟨(R u15 Z765 15),(R Z4822 u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5669,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2733 113),(R (R Z6676 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z172,Z3761,(R (R Z7389 u44 44) u108 108),Z172⟩,⟨Z1075,(R Z4977 u90 90),Z1075,Z1075⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5770 u106 106),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u49 Z2932 49),Z6836,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4314 u90 90),Z7643,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1307,(R Z5427 u90 90),Z1307,Z1307⟩,⟨Z2344,Z5959,Z2344,Z2344⟩,⟨Z3124,Z6970,Z3124,Z3124⟩⟩,⟨⟨(R Z615 u108 108),(R Z4588 u126 126),Z7764,(R Z615 u108 108)⟩,⟨Z1513,(R Z5547 u90 90),Z1513,Z1513⟩,⟨(R u49 Z2545 49),Z6318,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3318,Z7097,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,Z7244,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4854 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1893,(R (R Z5710 u96 96) u106 106),Z1893,Z1893⟩,⟨Z2774,Z6716,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z213 1),Z3827,Z7444,(R u1 Z213 1)⟩,⟨Z1129,(R Z5004 u96 96),Z1129,Z1129⟩,⟨Z2108,(R Z5791 u102 102),Z2108,Z2108⟩,⟨Z2981,Z6879,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z452 65),(R Z4383 u90 90),(R (R Z7678 u44 44) u108 108),(R u65 Z452 65)⟩,⟨Z1389,(R Z5464 u102 102),Z1389,Z1389⟩,⟨(R Z2371 u14 14),Z6042,(R Z2371 u14 14),(R Z2371 u14 14)⟩,⟨Z3194,Z6991,Z3194,Z3194⟩⟩,⟨⟨(R u78 Z702 78),(R Z4652 u106 106),(R (R Z7809 u44 44) u108 108),(R u78 Z702 78)⟩,⟨(R Z1631 u24 24),(R (R Z5565 u90 90) u126 126),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2577 113),Z6455,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3394,(R (R Z7123 u44 44) u108 108),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,Z7268,(R u65 Z65 65)⟩,⟨(R u84 Z951 84),Z4879,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1934,(R Z5728 u96 96),Z1934,Z1934⟩,⟨(R u127 Z2837 127),Z6749,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u78 Z284 78),Z3862,Z7575,(R u78 Z284 78)⟩,⟨Z1235,(R (R Z5022 u102 102) u106 106),Z1235,Z1235⟩,⟨Z2154,(R Z5812 u102 102),Z2154,Z2154⟩,⟨(R u63 Z3035 63),Z6901,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4476,(R (R Z7700 u44 44) u108 108),(R u15 Z518 15)⟩,⟨(R u84 Z1428 84),(R (R Z5493 u106 106) u126 126),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6110,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3242 63),Z7023,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u78 Z718 78),(R Z4708 u126 126),(R (R Z7846 u44 44) u108 108),(R u78 Z718 78)⟩,⟨Z1737,(R (R Z5586 u90 90) u126 126),Z1737,Z1737⟩,⟨(R u113 Z2635 113),Z6538,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3465,Z7159,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,Z7296,(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4952 u90 90),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u104 Z2007 104),(R Z5750 u96 96),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6788 u44 44) u108 108),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z346 79),Z3884,(R (R Z7623 u44 44) u108 108),(R u79 Z346 79)⟩,⟨Z1291,(R Z5046 u126 126),Z1291,Z1291⟩,⟨Z2241,(R Z5844 u106 106),Z2241,Z2241⟩,⟨(R Z3095 u44 44),Z6922,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z579,(R Z4553 u102 102),Z7737,Z579⟩,⟨Z1482,(R (R Z5531 u90 90) u126 126),Z1482,Z1482⟩,⟨(R u113 Z2528 113),Z6190,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3264,Z7044,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z741 15),Z4747,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1797,(R Z5623 u102 102),Z1797,Z1797⟩,⟨(R u84 Z2682 84),Z6595,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3539,Z7184,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,Z7226,(R u65 Z20 65)⟩,⟨(R u79 (R u78 Z785 78) 79),(R Z4827 u96 96),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u104 Z1851 104),(R Z5676 u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2744 113),(R (R Z6683 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3765,Z7412,(R u84 Z181 84)⟩,⟨(R u22 Z1084 22),(R Z4982 u102 102),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2083,Z5774,Z2083,Z2083⟩,⟨(R u113 Z2946 113),Z6844,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4332,Z7648,(R u1 Z414 1)⟩,⟨Z1343,(R Z5432 u96 96),Z1343,Z1343⟩,⟨Z2349,Z5990,Z2349,Z2349⟩,⟨(R u63 Z3128 63),Z6974,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4604 u102 102),Z7768,(R u15 Z630 15)⟩,⟨Z1553,(R (R Z5551 u90 90) u102 102),Z1553,Z1553⟩,⟨(R u49 Z2549 49),(R (R Z6331 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3322,Z7105,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,Z7248,(R u1 Z37 1)⟩,⟨(R u22 Z882 22),(R Z4859 u102 102),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1911,(R Z5714 u96 96),Z1911,Z1911⟩,⟨(R (R (R Z2803 u86 86) u102 102) u126 126),Z6722,(R (R (R Z2803 u86 86) u102 102) u126 126),(R (R (R Z2803 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z227 65),Z3831,Z7452,(R u65 Z227 65)⟩,⟨(R Z1154 u24 24),(R Z5008 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2130 u106 106),(R (R Z5797 u102 102) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z3012 u106 106) u126 126),Z6885,(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨Z463,(R Z4404 u90 90),Z7683,Z463⟩,⟨Z1394,Z5471,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6070,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3200,Z6997,Z3200,Z3200⟩⟩,⟨⟨(R u78 Z706 78),(R Z4660 u106 106),Z7814,(R u78 Z706 78)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5570 u90 90) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2597 49),(R (R Z6476 u44 44) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3410,Z7131,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3686,Z7279,(R u65 Z69 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z4887 u106 106),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1944,(R (R Z5733 u96 96) u106 106),Z1944,Z1944⟩,⟨(R u127 Z2847 127),Z6754,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3868,Z7580,(R u15 Z305 15)⟩,⟨Z1259,(R Z5026 u102 102),Z1259,Z1259⟩,⟨(R Z2162 u44 44),(R (R Z5816 u102 102) u126 126),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3050 127),Z6906,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4512 u126 126),Z7708,(R u79 Z543 79)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z5510 u90 90) u96 96),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u49 Z2509 49),Z6130,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3249 127),(R (R Z7029 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u78 Z722 78),(R Z4732 u126 126),Z7852,(R u78 Z722 78)⟩,⟨(R Z1761 u102 102),(R (R Z5601 u96 96) u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2652,(R (R Z6550 u44 44) u108 108),Z2652,Z2652⟩,⟨Z3493,(R (R Z7164 u44 44) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,Z7330,(R u65 Z130 65)⟩,⟨(R u84 Z1020 84),Z4958,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u104 Z2061 104),(R (R Z5754 u102 102) u106 106),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z6813 u44 44) u108 108),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R Z374 u24 24),Z3990,Z7628,(R Z374 u24 24)⟩,⟨Z1295,Z5051,Z1295,Z1295⟩,⟨Z2316,(R Z5850 u106 106),Z2316,Z2316⟩,⟨Z3101,Z6935,Z3101,Z3101⟩⟩,⟨⟨(R Z589 u44 44),(R Z4561 u106 106),Z7744,(R Z589 u44 44)⟩,⟨Z1494,(R (R (R Z5535 u90 90) u96 96) u106 106),Z1494,Z1494⟩,⟨(R u113 Z2532 113),(R (R Z6214 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3268 63),Z7049,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4802 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1808,(R Z5636 u106 106),Z1808,Z1808⟩,⟨(R u84 Z2689 84),Z6615,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3555,Z7192,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R (R Z7233 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u79 Z791 79),(R Z4838 u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1860,(R Z5689 u106 106),Z1860,Z1860⟩,⟨Z2755,(R (R Z6687 u44 44) u108 108),Z2755,Z2755⟩⟩,⟨⟨Z185,Z3774,Z7432,Z185⟩,⟨(R u22 Z1094 22),Z4988,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2090,Z5780,Z2090,Z2090⟩,⟨(R u113 Z2955 113),Z6854,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4354,(R (R Z7655 u44 44) u108 108),(R u65 Z434 65)⟩,⟨Z1369,(R Z5454 u96 96),Z1369,Z1369⟩,⟨Z2354,(R (R Z6010 u44 44) u108 108),Z2354,Z2354⟩,⟨(R u127 Z3163 127),Z6980,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R Z4616 u102 102),(R (R Z7788 u44 44) u108 108),(R u79 (R u78 Z646 78) 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5555 u90 90) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2569 113),Z6406,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3327,Z7112,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,Z7254,(R u1 Z41 1)⟩,⟨Z917,(R Z4867 u126 126),Z917,Z917⟩,⟨(R Z1919 u102 102),(R (R (R Z5718 u96 96) u102 102) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2808 63),Z6729,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3847,(R (R Z7481 u44 44) u108 108),(R u65 Z238 65)⟩,⟨(R u88 Z1161 88),(R Z5012 u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2135,(R (R (R Z5801 u102 102) u106 106) u126 126),Z2135,Z2135⟩,⟨(R (R (R Z3016 u90 90) u106 106) u126 126),Z6891,(R (R (R Z3016 u90 90) u106 106) u126 126),(R (R (R Z3016 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4436 u102 102),Z7687,(R Z484 u14 14)⟩,⟨Z1400,(R Z5479 u102 102),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6083 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3232 63),(R (R Z7004 u44 44) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u78 Z710 78),(R (R Z4672 u106 106) u126 126),(R (R Z7835 u44 44) u108 108),(R u78 Z710 78)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5575 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),Z6498,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3420,Z7135,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3701,(R (R Z7285 u44 44) u108 108),Z88⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4894,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z1950 u40 40),(R (R (R Z5737 u96 96) u106 106) u126 126),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2855,Z6761,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z320 15),Z3876,(R (R Z7592 u44 44) u108 108),(R u15 Z320 15)⟩,⟨Z1274,Z5034,Z1274,Z1274⟩,⟨Z2215,Z5823,Z2215,Z2215⟩,⟨(R u127 Z3061 127),(R (R Z6912 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4520 u96 96) u102 102),(R (R Z7723 u44 44) u108 108),(R u79 Z551 79)⟩,⟨Z1468,(R Z5517 u90 90),Z1468,Z1468⟩,⟨(R u49 Z2518 49),(R (R Z6151 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3254 127),Z7034,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4739,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1770,(R (R Z5607 u96 96) u126 126),Z1770,Z1770⟩,⟨Z2664,Z6559,Z2664,Z2664⟩,⟨Z3500,Z7169,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z148,Z3742,Z7343,Z148⟩,⟨Z1063,(R Z4965 u126 126),Z1063,Z1063⟩,⟨(R u104 Z2065 104),(R Z5758 u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u88 Z2900 88),Z6820,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4040,Z7633,(R (R Z379 u24 24) u40 40)⟩,⟨Z1299,(R Z5055 u126 126),Z1299,Z1299⟩,⟨Z2327,Z5864,Z2327,Z2327⟩,⟨Z3112,(R (R Z6941 u44 44) u108 108),Z3112,Z3112⟩⟩,⟨⟨Z594,Z4576,Z7756,Z594⟩,⟨Z1500,(R (R Z5539 u90 90) u96 96),Z1500,Z1500⟩,⟨(R u113 Z2536 113),Z6226,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3272 63),Z7055,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4808,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1814,(R Z5652 u126 126),Z1814,Z1814⟩,⟨(R u84 Z2693 84),Z6624,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3572,Z7198,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,Z7216,(R u1 Z4 1)⟩,⟨Z758,(R Z4816 u90 90),Z758,Z758⟩,⟨Z1822,(R Z5661 u96 96),Z1822,Z1822⟩,⟨(R u113 Z2727 113),Z6670,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z163,Z3758,Z7360,Z163⟩,⟨(R Z1071 u86 86),(R (R Z4972 u90 90) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2076 104),(R Z5767 u126 126),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2912,Z6829,Z2912,Z2912⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4088 u102 102),Z7640,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1304,(R (R Z5422 u90 90) u102 102),Z1304,Z1304⟩,⟨Z2339,(R Z5872 u126 126),Z2339,Z2339⟩,⟨(R Z3121 u108 108),Z6961,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z612,Z4584,(R (R Z7761 u44 44) u108 108),Z612⟩,⟨Z1507,(R (R Z5544 u90 90) u106 106),Z1507,Z1507⟩,⟨(R u49 Z2542 49),Z6306,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3298 127),Z7080,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3637,Z7239,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4851 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1880,(R Z5707 u126 126),Z1880,Z1880⟩,⟨(R u22 Z2768 22),Z6710,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u1 Z200 1),Z3813,Z7441,(R u1 Z200 1)⟩,⟨(R (R u22 Z1099 22) u24 24),(R Z5001 u126 126),(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨Z2104,(R Z5787 u126 126),Z2104,Z2104⟩,⟨Z2972,(R (R Z6875 u44 44) u108 108),Z2972,Z2972⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4379 u90 90) u96 96),Z7665,(R u65 Z447 65)⟩,⟨Z1382,(R Z5460 u96 96),Z1382,Z1382⟩,⟨Z2365,Z6022,Z2365,Z2365⟩,⟨Z3182,(R (R Z6987 u44 44) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z658 79),Z4640,Z7795,(R u79 Z658 79)⟩,⟨(R Z1628 u24 24),(R Z5562 u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2574 113),(R (R Z6431 u44 44) u108 108),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3359,Z7117,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,Z7263,(R u65 Z62 65)⟩,⟨(R u84 Z948 84),(R Z4874 u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1931,(R (R Z5723 u96 96) u102 102),Z1931,Z1931⟩,⟨(R u63 Z2824 63),(R (R Z6743 u44 44) u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u22 Z259 22),Z3859,Z7567,(R u22 Z259 22)⟩,⟨(R u88 Z1218 88),Z5019,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2145,(R Z5808 u102 102),Z2145,Z2145⟩,⟨(R u63 Z3024 63),Z6898,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z512,(R Z4468 u126 126),Z7694,Z512⟩,⟨Z1410,(R Z5490 u106 106),Z1410,Z1410⟩,⟨(R (R Z2476 u40 40) u44 44),Z6096,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3238 63),Z7014,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u78 Z715 78),Z4696,(R (R Z7843 u44 44) u108 108),(R u78 Z715 78)⟩,⟨Z1734,(R (R Z5583 u90 90) u126 126),Z1734,Z1734⟩,⟨(R u113 Z2632 113),Z6519,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,Z7148,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3713,Z7290,(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R Z4900 u126 126),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R Z2002 u40 40),(R Z5747 u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6782,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z341 79),Z3881,(R (R Z7607 u44 44) u108 108),(R u79 Z341 79)⟩,⟨Z1287,(R Z5040 u106 106),Z1287,Z1287⟩,⟨(R Z2237 u108 108),(R Z5839 u106 106),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3086,Z6917,Z3086,Z3086⟩⟩,⟨⟨Z565,(R Z4544 u96 96),Z7730,Z565⟩,⟨Z1479,(R Z5522 u90 90),Z1479,Z1479⟩,⟨(R u113 Z2525 113),Z6163,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3260 127),Z7041,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4744 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1789,(R Z5616 u126 126),Z1789,Z1789⟩,⟨(R Z2672 u20 20),(R (R Z6582 u44 44) u108 108),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3528,Z7177,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3596,(R (R Z7222 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u15 Z766 15),(R Z4823 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5670,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2738 113),(R (R Z6678 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3762,(R (R Z7390 u44 44) u108 108),(R u84 Z175 84)⟩,⟨(R u22 Z1081 22),(R (R Z4978 u90 90) u126 126),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5771 u106 106),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2935,Z6837,Z2935,Z2935⟩⟩,⟨⟨Z406,(R Z4326 u96 96),Z7644,Z406⟩,⟨Z1308,(R Z5428 u90 90),Z1308,Z1308⟩,⟨Z2345,Z5962,Z2345,Z2345⟩,⟨(R u63 Z3125 63),Z6971,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4592 u102 102),Z7765,(R Z616 u108 108)⟩,⟨(R u22 Z1515 22),(R Z5548 u90 90),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2546 49),Z6319,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3319,Z7098,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,Z7245,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4855 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1894,(R Z5711 u96 96),Z1894,Z1894⟩,⟨(R (R Z2800 u102 102) u126 126),Z6719,(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z221 65),Z3828,Z7445,(R u65 Z221 65)⟩,⟨(R Z1150 u24 24),(R (R Z5005 u96 96) u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2109,(R Z5792 u102 102),Z2109,Z2109⟩,⟨Z2984,Z6881,Z2984,Z2984⟩⟩,⟨⟨Z455,(R Z4384 u90 90),(R (R Z7679 u44 44) u108 108),Z455⟩,⟨Z1390,Z5465,Z1390,Z1390⟩,⟨(R u78 Z2378 78),Z6062,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3195,Z6992,Z3195,Z3195⟩⟩,⟨⟨(R u78 Z703 78),(R Z4656 u106 106),(R (R Z7810 u44 44) u108 108),(R u78 Z703 78)⟩,⟨Z1659,(R (R Z5567 u90 90) u106 106),Z1659,Z1659⟩,⟨Z2593,Z6470,Z2593,Z2593⟩,⟨Z3395,Z7126,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3682,Z7269,(R u65 Z66 65)⟩,⟨(R u84 Z952 84),(R Z4882 u126 126),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1941,(R Z5730 u96 96),Z1941,Z1941⟩,⟨(R u127 Z2840 127),Z6751,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3863,Z7576,(R (R Z296 u86 86) u102 102)⟩,⟨Z1236,(R Z5023 u102 102),Z1236,Z1236⟩,⟨Z2155,(R (R Z5813 u102 102) u126 126),Z2155,Z2155⟩,⟨(R u63 Z3037 63),Z6902,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4480 u102 102),Z7702,(R u15 Z519 15)⟩,⟨(R u84 Z1429 84),(R Z5505 u126 126),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u104 Z2494 104),Z6118,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3244 63),Z7026,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u78 Z719 78),Z4716,(R (R Z7847 u44 44) u108 108),(R u78 Z719 78)⟩,⟨Z1754,(R Z5598 u96 96),Z1754,Z1754⟩,⟨(R u113 Z2636 113),Z6539,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3467,Z7160,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3721,Z7297,(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4955 u96 96),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u104 Z2009 104),(R (R Z5751 u96 96) u126 126),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 Z2888 104),Z6790,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z349,Z3885,(R (R Z7624 u44 44) u108 108),Z349⟩,⟨Z1292,Z5047,Z1292,Z1292⟩,⟨Z2295,(R (R Z5846 u106 106) u126 126),Z2295,Z2295⟩,⟨(R Z3096 u44 44),(R (R Z6927 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z586,(R Z4555 u102 102),Z7739,Z586⟩,⟨Z1490,(R (R Z5532 u90 90) u96 96),Z1490,Z1490⟩,⟨(R u113 Z2529 113),Z6194,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3265 63),Z7045,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4748,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1798,Z5630,Z1798,Z1798⟩,⟨(R u84 Z2683 84),(R (R Z6610 u44 44) u108 108),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3542,Z7186,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,Z7227,(R u65 Z21 65)⟩,⟨(R u79 (R u78 Z786 78) 79),Z4834,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1854,(R (R Z5679 u102 102) u126 126),Z1854,Z1854⟩,⟨(R u113 Z2745 113),(R (R Z6684 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z182,Z3767,Z7423,Z182⟩,⟨(R u22 Z1085 22),Z4983,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2084,Z5775,Z2084,Z2084⟩,⟨(R u113 Z2947 113),Z6846,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4334 u102 102),Z7649,(R u1 Z415 1)⟩,⟨Z1364,Z5441,Z1364,Z1364⟩,⟨Z2350,Z5994,Z2350,Z2350⟩,⟨(R u63 Z3137 63),(R (R Z6977 u44 44) u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4606 u102 102),Z7774,(R u15 Z631 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5552 u90 90) u102 102) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2550 49),Z6338,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3324,Z7106,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3654,Z7249,(R u1 Z38 1)⟩,⟨(R Z888 u20 20),(R Z4861 u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1912,(R Z5715 u96 96),Z1912,Z1912⟩,⟨(R (R (R Z2804 u86 86) u102 102) u126 126),Z6723,(R (R (R Z2804 u86 86) u102 102) u126 126),(R (R (R Z2804 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z232 65),Z3832,Z7458,(R u65 Z232 65)⟩,⟨(R u88 Z1156 88),(R Z5009 u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2131 u106 106),(R (R Z5798 u102 102) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3013 u90 90) u126 126),Z6886,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨Z475,(R (R Z4418 u90 90) u126 126),Z7684,Z475⟩,⟨Z1395,(R Z5472 u126 126),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6072,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3201,Z6998,Z3201,Z3201⟩⟩,⟨⟨(R u78 Z707 78),(R Z4662 u106 106),Z7817,(R u78 Z707 78)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5571 u90 90) u106 106) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2598 49),Z6482,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3412,(R (R Z7132 u44 44) u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3688,Z7282,(R u65 Z70 65)⟩,⟨(R u84 Z999 84),(R (R Z4888 u106 106) u126 126),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1945 u40 40),(R (R Z5734 u96 96) u106 106),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u127 Z2849 127),Z6755,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3873,(R (R Z7583 u44 44) u108 108),(R u15 Z308 15)⟩,⟨Z1260,(R Z5027 u102 102),Z1260,Z1260⟩,⟨Z2189,(R Z5819 u106 106),Z2189,Z2189⟩,⟨(R u127 Z3051 127),Z6907,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4516 u96 96),Z7710,(R u79 Z544 79)⟩,⟨Z1447,(R Z5511 u90 90),Z1447,Z1447⟩,⟨(R u49 Z2511 49),Z6131,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3250 127),(R (R Z7030 u44 44) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u78 Z723 78),Z4736,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R Z1762 u106 106),(R Z5604 u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2653,(R (R Z6551 u44 44) u108 108),Z2653,Z2653⟩,⟨Z3495,(R (R Z7165 u44 44) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z139,Z3737,Z7332,Z139⟩,⟨Z1023,(R Z4959 u106 106),Z1023,Z1023⟩,⟨(R u104 Z2062 104),(R Z5755 u102 102),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u104 Z2897 104),Z6817,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4008 u96 96),Z7630,(R (R Z376 u24 24) u40 40)⟩,⟨Z1296,Z5052,Z1296,Z1296⟩,⟨Z2318,(R (R Z5851 u106 106) u126 126),Z2318,Z2318⟩,⟨Z3106,Z6936,Z3106,Z3106⟩⟩,⟨⟨(R Z590 u44 44),(R Z4564 u106 106),Z7746,(R Z590 u44 44)⟩,⟨Z1496,(R (R Z5536 u90 90) u96 96),Z1496,Z1496⟩,⟨(R u113 Z2533 113),(R (R Z6215 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3269 63),Z7050,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4803,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1809,Z5648,Z1809,Z1809⟩,⟨Z2690,Z6618,Z2690,Z2690⟩,⟨Z3560,Z7193,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,Z7235,(R u65 Z25 65)⟩,⟨(R u79 Z793 79),Z4845,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z1863 104),(R Z5690 u106 106),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2756,Z6695,Z2756,Z2756⟩⟩,⟨⟨(R u84 Z186 84),Z3793,Z7433,(R u84 Z186 84)⟩,⟨(R u22 Z1095 22),Z4989,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2093,Z5783,Z2093,Z2093⟩,⟨(R u113 Z2956 113),Z6855,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4358,Z7657,(R u65 Z437 65)⟩,⟨Z1370,(R (R Z5455 u96 96) u102 102),Z1370,Z1370⟩,⟨Z2356,(R (R Z6011 u44 44) u108 108),Z2356,Z2356⟩,⟨(R u127 Z3164 127),Z6981,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R (R Z4620 u102 102) u126 126),(R (R Z7789 u44 44) u108 108),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5556 u90 90) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2570 113),Z6410,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3328,(R (R Z7113 u44 44) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3666,Z7255,(R u1 Z42 1)⟩,⟨Z937,(R Z4868 u102 102),Z937,Z937⟩,⟨(R Z1920 u102 102),(R (R Z5719 u96 96) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2811 63),Z6731,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3848,Z7484,(R u65 Z239 65)⟩,⟨(R u88 Z1165 88),Z5013,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2141,(R Z5802 u102 102),Z2141,Z2141⟩,⟨(R (R (R Z3017 u90 90) u106 106) u126 126),Z6893,(R (R (R Z3017 u90 90) u106 106) u126 126),(R (R (R Z3017 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R Z485 u14 14),(R Z4444 u106 106),Z7688,(R Z485 u14 14)⟩,⟨Z1401,(R (R Z5480 u102 102) u126 126),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6084 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3233 63),Z7006,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u78 Z711 78),Z4676,(R (R Z7836 u44 44) u108 108),(R u78 Z711 78)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5576 u90 90) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2621 113),Z6503,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3434,Z7136,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3703,(R (R Z7286 u44 44) u108 108),(R u1 Z91 1)⟩,⟨(R u84 Z1004 84),Z4896,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1977,(R Z5739 u96 96),Z1977,Z1977⟩,⟨Z2859,Z6762,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z328 79),Z3877,Z7595,(R u79 Z328 79)⟩,⟨(R Z1282 u90 90),(R Z5035 u126 126),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2229,Z5824,Z2229,Z2229⟩,⟨(R u127 Z3062 127),Z6913,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4524 u96 96),(R (R Z7724 u44 44) u108 108),(R u79 Z555 79)⟩,⟨Z1469,(R Z5518 u90 90),Z1469,Z1469⟩,⟨(R u49 Z2520 49),Z6154,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3255 127),Z7036,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4740 u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1783,(R Z5608 u102 102),Z1783,Z1783⟩,⟨Z2668,Z6562,Z2668,Z2668⟩,⟨Z3505,Z7170,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z152,Z3745,(R (R Z7348 u44 44) u108 108),Z152⟩,⟨Z1064,(R Z4966 u90 90),Z1064,Z1064⟩,⟨(R u104 Z2066 104),(R Z5759 u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z6824 u44 44) u108 108),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u88 Z382 88),Z4044,Z7635,(R u88 Z382 88)⟩,⟨Z1300,(R Z5056 u126 126),Z1300,Z1300⟩,⟨Z2329,(R Z5865 u126 126),Z2329,Z2329⟩,⟨Z3115,Z6943,Z3115,Z3115⟩⟩,⟨⟨Z599,Z4577,Z7757,Z599⟩,⟨Z1501,(R (R Z5540 u90 90) u96 96),Z1501,Z1501⟩,⟨(R u113 Z2537 113),Z6230,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3273 63),Z7058,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4809,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1815,(R Z5653 u96 96),Z1815,Z1815⟩,⟨Z2694,(R (R Z6654 u44 44) u108 108),Z2694,Z2694⟩,⟨Z3575,Z7199,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,Z7217,(R u1 Z5 1)⟩,⟨(R u15 Z763 15),(R (R Z4817 u90 90) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1828,(R (R Z5662 u96 96) u126 126),Z1828,Z1828⟩,⟨(R u113 Z2731 113),(R (R Z6674 u44 44) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3759,(R (R Z7365 u44 44) u108 108),(R Z164 u20 20)⟩,⟨(R Z1072 u86 86),(R Z4975 u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z5768 u106 106),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u49 Z2920 49),Z6830,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u104 Z397 104),Z4108,Z7641,(R u104 Z397 104)⟩,⟨Z1305,(R Z5423 u90 90),Z1305,Z1305⟩,⟨Z2342,(R (R Z5935 u44 44) u108 108),Z2342,Z2342⟩,⟨(R Z3122 u108 108),(R (R Z6966 u44 44) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4585 u126 126),(R (R Z7762 u44 44) u108 108),(R Z613 u108 108)⟩,⟨(R u22 Z1509 22),(R Z5545 u90 90),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2543 49),Z6310,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R (R Z3316 u96 96) u126 126),Z7095,(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,Z7240,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4852 u96 96) u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1886,(R (R Z5708 u96 96) u102 102),Z1886,Z1886⟩,⟨(R u22 Z2769 22),Z6713,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u1 Z201 1),Z3823,Z7442,(R u1 Z201 1)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z5002 u96 96),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2105,(R Z5788 u126 126),Z2105,Z2105⟩,⟨Z2977,(R (R Z6876 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4380 u90 90) u96 96),(R (R Z7673 u44 44) u108 108),(R u65 Z449 65)⟩,⟨Z1387,(R Z5462 u96 96),Z1387,Z1387⟩,⟨Z2369,Z6023,Z2369,Z2369⟩,⟨Z3183,Z6989,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z659 79),Z4644,(R (R Z7803 u44 44) u108 108),(R u79 Z659 79)⟩,⟨Z1629,(R Z5563 u90 90),Z1629,Z1629⟩,⟨(R u113 Z2575 113),Z6442,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3392,Z7118,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3677,Z7264,(R u65 Z63 65)⟩,⟨(R u84 Z949 84),(R (R Z4875 u102 102) u126 126),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1932,(R (R (R Z5724 u96 96) u102 102) u126 126),Z1932,Z1932⟩,⟨(R u63 Z2826 63),Z6746,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u22 Z263 22),Z3860,(R (R Z7573 u44 44) u108 108),(R u22 Z263 22)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5020 u126 126),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2146,(R (R Z5810 u102 102) u126 126),Z2146,Z2146⟩,⟨(R u63 Z3025 63),Z6899,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4470 u96 96),Z7695,(R u15 Z513 15)⟩,⟨Z1413,(R Z5491 u106 106),Z1413,Z1413⟩,⟨(R Z2477 u44 44),Z6098,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3239 63),Z7015,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u78 Z716 78),Z4700,(R (R Z7844 u44 44) u108 108),(R u78 Z716 78)⟩,⟨Z1735,(R Z5584 u90 90),Z1735,Z1735⟩,⟨(R u113 Z2633 113),Z6534,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3463,Z7150,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,Z7291,(R u65 Z117 65)⟩,⟨(R u84 Z1010 84),Z4901,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z2004 104),(R Z5748 u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6783,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z343 79),Z3882,Z7611,(R u79 Z343 79)⟩,⟨Z1289,(R (R Z5041 u106 106) u126 126),Z1289,Z1289⟩,⟨(R Z2238 u108 108),(R Z5840 u106 106),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3092 u44 44),Z6920,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z567,(R (R Z4550 u96 96) u126 126),Z7732,Z567⟩,⟨Z1480,(R (R Z5525 u90 90) u106 106),Z1480,Z1480⟩,⟨(R u113 Z2526 113),Z6166,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3261 127),Z7042,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4745,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1791,(R (R Z5618 u102 102) u106 106),Z1791,Z1791⟩,⟨(R Z2673 u20 20),(R (R Z6583 u44 44) u108 108),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3531,Z7179,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,Z7224,(R u1 Z18 1)⟩,⟨(R u15 Z767 15),(R Z4824 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z1845 104),(R Z5671 u126 126),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2739 113),(R (R Z6679 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z176,Z3763,(R (R Z7391 u44 44) u108 108),Z176⟩,⟨(R u22 Z1082 22),(R Z4980 u96 96),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u104 Z2081 104),(R Z5772 u106 106),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u113 Z2940 113),Z6838,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4328 u96 96),Z7646,(R u1 Z408 1)⟩,⟨Z1311,(R Z5429 u90 90),Z1311,Z1311⟩,⟨Z2347,Z5970,Z2347,Z2347⟩,⟨(R u63 Z3126 63),Z6972,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4596 u102 102) u106 106),Z7766,(R Z617 u108 108)⟩,⟨(R u22 Z1518 22),(R Z5549 u90 90),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2547 49),Z6326,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3320,(R (R Z7102 u44 44) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z35,Z3645,Z7246,Z35⟩,⟨Z864,(R Z4857 u96 96),Z864,Z864⟩,⟨Z1896,(R Z5712 u96 96),Z1896,Z1896⟩,⟨(R (R Z2801 u86 86) u126 126),Z6720,(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩⟩,⟨⟨(R u65 Z225 65),Z3829,Z7450,(R u65 Z225 65)⟩,⟨(R Z1151 u24 24),(R Z5006 u96 96),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2122,(R Z5794 u102 102),Z2122,Z2122⟩,⟨Z2989,Z6882,Z2989,Z2989⟩⟩,⟨⟨Z459,(R (R Z4388 u90 90) u102 102),(R (R Z7680 u44 44) u108 108),Z459⟩,⟨Z1392,(R Z5466 u106 106),Z1392,Z1392⟩,⟨(R (R (R Z2395 u102 102) u106 106) u126 126),Z6063,(R (R (R Z2395 u102 102) u106 106) u126 126),(R (R (R Z2395 u102 102) u106 106) u126 126)⟩,⟨Z3198,Z6993,Z3198,Z3198⟩⟩,⟨⟨(R u78 Z704 78),(R Z4657 u106 106),(R (R Z7811 u44 44) u108 108),(R u78 Z704 78)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5568 u90 90) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2594,(R (R Z6474 u44 44) u108 108),Z2594,Z2594⟩,⟨Z3397,Z7127,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3683,Z7270,(R u65 Z67 65)⟩,⟨Z961,(R Z4885 u106 106),Z961,Z961⟩,⟨Z1942,(R (R Z5731 u96 96) u126 126),Z1942,Z1942⟩,⟨(R u127 Z2841 127),Z6752,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z300,Z3864,Z7577,Z300⟩,⟨Z1239,(R Z5024 u102 102),Z1239,Z1239⟩,⟨Z2156,(R Z5814 u102 102),Z2156,Z2156⟩,⟨(R u127 Z3045 127),Z6904,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4488 u106 106),Z7706,(R u15 Z531 15)⟩,⟨Z1430,(R Z5508 u126 126),Z1430,Z1430⟩,⟨(R u104 Z2495 104),Z6122,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3247 63),(R (R Z7027 u44 44) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u78 Z720 78),(R Z4720 u126 126),(R (R Z7848 u44 44) u108 108),(R u78 Z720 78)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5599 u96 96) u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2645,Z6540,Z2645,Z2645⟩,⟨Z3488,Z7162,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,(R (R Z7302 u44 44) u108 108),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4956,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 Z2010 104),(R (R Z5752 u96 96) u126 126),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u88 Z2889 88),Z6791,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z353,Z3886,(R (R Z7625 u44 44) u108 108),Z353⟩,⟨Z1293,Z5048,Z1293,Z1293⟩,⟨Z2300,(R Z5847 u106 106),Z2300,Z2300⟩,⟨(R Z3097 u44 44),Z6930,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4556 u102 102),Z7740,(R Z587 u44 44)⟩,⟨Z1491,(R (R (R Z5533 u90 90) u96 96) u102 102),Z1491,Z1491⟩,⟨(R u113 Z2530 113),Z6195,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3266 63),Z7047,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4749,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1799,(R Z5634 u106 106),Z1799,Z1799⟩,⟨Z2684,(R (R Z6611 u44 44) u108 108),Z2684,Z2684⟩,⟨Z3543,Z7190,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,Z7228,(R u65 Z22 65)⟩,⟨(R u79 (R u78 Z788 78) 79),Z4836,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u104 Z1856 104),Z5683,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2750,(R (R Z6685 u44 44) u108 108),Z2750,Z2750⟩⟩,⟨⟨(R u84 Z183 84),Z3771,Z7424,(R u84 Z183 84)⟩,⟨(R u22 Z1086 22),(R Z4984 u106 106),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2086,(R Z5778 u126 126),Z2086,Z2086⟩,⟨(R u113 Z2952 113),Z6847,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4342 u106 106),Z7650,(R u1 Z426 1)⟩,⟨Z1366,(R Z5442 u126 126),Z1366,Z1366⟩,⟨Z2351,Z5998,Z2351,Z2351⟩,⟨(R u63 Z3140 63),Z6978,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4608 u102 102),(R (R Z7782 u44 44) u108 108),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5553 u90 90) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2551 49),Z6342,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3325,Z7107,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,(R (R Z7252 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u84 Z906 84),Z4864,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1913,(R (R Z5716 u96 96) u126 126),Z1913,Z1913⟩,⟨(R (R (R Z2805 u86 86) u102 102) u126 126),(R (R Z6726 u44 44) u108 108),(R (R (R Z2805 u86 86) u102 102) u126 126),(R (R (R Z2805 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z233 65),Z3837,Z7459,(R u65 Z233 65)⟩,⟨(R u88 Z1158 88),(R Z5010 u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2133 u106 106),(R (R Z5799 u102 102) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R (R Z3014 u90 90) u106 106) u126 126),Z6888,(R (R (R Z3014 u90 90) u106 106) u126 126),(R (R (R Z3014 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R Z480 u14 14),(R (R Z4420 u90 90) u126 126),Z7685,(R Z480 u14 14)⟩,⟨Z1397,(R (R Z5474 u102 102) u106 106),Z1397,Z1397⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6078,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3202,Z6999,Z3202,Z3202⟩⟩,⟨⟨(R u78 Z708 78),(R Z4664 u106 106),(R (R Z7833 u44 44) u108 108),(R u78 Z708 78)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5573 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2607 49),Z6490,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3417,Z7133,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3697,(R (R Z7283 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4890,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z1947 u40 40),(R (R Z5735 u96 96) u106 106),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u127 Z2850 127),(R (R Z6759 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3874,Z7584,(R u15 Z309 15)⟩,⟨Z1261,(R (R Z5028 u102 102) u126 126),Z1261,Z1261⟩,⟨(R Z2212 u44 44),(R Z5820 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3056 127),Z6908,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4517 u96 96) u102 102),Z7711,(R u79 Z545 79)⟩,⟨Z1452,(R (R Z5512 u90 90) u102 102),Z1452,Z1452⟩,⟨(R u49 Z2514 49),Z6146,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3252 127),Z7032,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4737 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5605 u96 96),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2658,Z6555,Z2658,Z2658⟩,⟨Z3496,(R (R Z7166 u44 44) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,Z3739,(R (R Z7338 u44 44) u108 108),Z141⟩,⟨(R u22 Z1025 22),Z4962,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u104 Z2063 104),(R Z5756 u102 102),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u88 Z2898 88),Z6818,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4012,Z7631,(R (R Z377 u24 24) u40 40)⟩,⟨Z1297,(R Z5053 u126 126),Z1297,Z1297⟩,⟨Z2319,Z5853,Z2319,Z2319⟩,⟨Z3108,Z6937,Z3108,Z3108⟩⟩,⟨⟨(R Z591 u44 44),Z4568,(R (R Z7754 u44 44) u108 108),(R Z591 u44 44)⟩,⟨Z1497,(R (R Z5537 u90 90) u96 96),Z1497,Z1497⟩,⟨(R u113 Z2534 113),Z6219,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3270 63),Z7051,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4804 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1812,(R Z5649 u126 126),Z1812,Z1812⟩,⟨(R u84 Z2691 84),Z6622,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3561,Z7194,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,Z7236,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4848 u126 126),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1868 u108 108),Z5700,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u22 Z2757 22),Z6702,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u84 Z187 84),Z3794,Z7434,(R u84 Z187 84)⟩,⟨(R u22 Z1096 22),(R Z4990 u126 126),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2096,Z5784,Z2096,Z2096⟩,⟨(R u113 Z2958 113),(R (R Z6858 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4364,Z7658,(R u65 Z440 65)⟩,⟨Z1371,(R Z5456 u96 96),Z1371,Z1371⟩,⟨Z2359,Z6015,Z2359,Z2359⟩,⟨(R u127 Z3165 127),Z6982,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z4624 u106 106),(R (R Z7790 u44 44) u108 108),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5557 u90 90) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2571 113),Z6419,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3351,Z7114,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3668,Z7256,(R u1 Z43 1)⟩,⟨(R Z939 u20 20),(R (R Z4869 u102 102) u106 106),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z1922 u102 102),(R (R Z5720 u96 96) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2814 63),Z6735,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z244,Z3849,Z7485,Z244⟩,⟨Z1181,(R Z5014 u106 106),Z1181,Z1181⟩,⟨Z2142,(R Z5803 u102 102),Z2142,Z2142⟩,⟨Z3018,Z6895,Z3018,Z3018⟩⟩,⟨⟨(R u78 Z486 78),Z4452,Z7689,(R u78 Z486 78)⟩,⟨Z1404,(R Z5481 u106 106),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6087,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3234 63),Z7007,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u78 Z712 78),Z4680,Z7839,(R u78 Z712 78)⟩,⟨Z1712,(R Z5577 u90 90),Z1712,Z1712⟩,⟨(R u113 Z2622 113),Z6511,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3436,(R (R Z7140 u44 44) u108 108),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3706,Z7287,(R u1 Z92 1)⟩,⟨(R u84 Z1006 84),(R Z4897 u126 126),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1989,(R Z5741 u96 96),Z1989,Z1989⟩,⟨Z2860,Z6763,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z331 79),Z3878,Z7596,(R u79 Z331 79)⟩,⟨(R Z1283 u90 90),(R Z5037 u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2230,Z5828,Z2230,Z2230⟩,⟨(R u127 Z3063 127),Z6914,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4528 u96 96) u106 106),(R (R Z7725 u44 44) u108 108),(R u79 Z556 79)⟩,⟨Z1470,(R Z5519 u90 90),Z1470,Z1470⟩,⟨(R u49 Z2521 49),Z6155,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3256 127),Z7037,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4741,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1786,Z5613,Z1786,Z1786⟩,⟨(R Z2669 u20 20),Z6563,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3506,Z7171,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z154,Z3746,Z7351,Z154⟩,⟨Z1065,(R (R Z4968 u90 90) u96 96),Z1065,Z1065⟩,⟨(R u104 Z2073 104),(R (R Z5760 u102 102) u126 126),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u88 Z2903 88),Z6826,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4048 u126 126),Z7637,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1301,(R Z5418 u90 90),Z1301,Z1301⟩,⟨Z2330,Z5869,Z2330,Z2330⟩,⟨(R Z3118 u108 108),Z6944,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z602,Z4578,Z7758,Z602⟩,⟨(R u22 Z1502 22),(R (R (R Z5541 u90 90) u96 96) u126 126),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2538 113),(R (R Z6274 u44 44) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3274 63),(R (R Z7063 u44 44) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4812 u126 126),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1817,(R (R Z5654 u96 96) u102 102),Z1817,Z1817⟩,⟨(R u49 Z2706 49),(R (R Z6655 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3578,Z7200,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3593,Z7218,(R u1 Z6 1)⟩,⟨(R u15 Z764 15),(R (R Z4819 u90 90) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1834,(R Z5663 u102 102),Z1834,Z1834⟩,⟨(R u113 Z2732 113),(R (R Z6675 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3760,(R (R Z7383 u44 44) u108 108),(R Z165 u20 20)⟩,⟨(R Z1074 u86 86),(R Z4976 u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5769 u106 106),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u49 Z2921 49),(R (R Z6834 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4120 u126 126),Z7642,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1306,(R (R Z5424 u90 90) u106 106),Z1306,Z1306⟩,⟨Z2343,Z5955,Z2343,Z2343⟩,⟨(R Z3123 u108 108),Z6968,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4587 u126 126),Z7763,(R Z614 u108 108)⟩,⟨(R u22 Z1511 22),(R Z5546 u90 90),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2544 49),Z6314,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3317,Z7096,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R (R Z7243 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4853 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1892,(R Z5709 u96 96),Z1892,Z1892⟩,⟨(R u22 Z2773 22),Z6714,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u1 Z212 1),Z3826,Z7443,(R u1 Z212 1)⟩,⟨(R (R u22 Z1102 22) u24 24),(R (R Z5003 u96 96) u102 102),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨Z2107,(R (R Z5789 u102 102) u106 106),Z2107,Z2107⟩,⟨Z2978,(R (R Z6877 u44 44) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z450 65),(R Z4381 u90 90),Z7677,(R u65 Z450 65)⟩,⟨Z1388,(R (R Z5463 u96 96) u126 126),Z1388,Z1388⟩,⟨(R Z2370 u14 14),Z6030,(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3188,Z6990,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z660 79),(R Z4648 u126 126),(R (R Z7808 u44 44) u108 108),(R u79 Z660 79)⟩,⟨(R Z1630 u24 24),(R Z5564 u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2576 113),Z6454,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3393,Z7120,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3679,(R (R Z7267 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R u84 Z950 84),Z4878,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1933,(R (R Z5725 u96 96) u106 106),Z1933,Z1933⟩,⟨(R u127 Z2834 127),Z6747,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u78 Z275 78),Z3861,Z7574,(R u78 Z275 78)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5021 u102 102),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2153,(R Z5811 u102 102),Z2153,Z2153⟩,⟨(R u63 Z3030 63),Z6900,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4472 u96 96),Z7696,(R u15 Z517 15)⟩,⟨(R Z1416 u20 20),(R Z5492 u106 106),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R Z2478 u40 40),Z6102,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3241 63),(R (R Z7022 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u78 Z717 78),Z4704,(R (R Z7845 u44 44) u108 108),(R u78 Z717 78)⟩,⟨Z1736,(R (R Z5585 u90 90) u126 126),Z1736,Z1736⟩,⟨(R u113 Z2634 113),Z6535,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3464,(R (R Z7158 u44 44) u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3718,Z7292,(R u65 Z118 65)⟩,⟨(R u84 Z1011 84),(R Z4903 u126 126),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u104 Z2006 104),(R (R Z5749 u96 96) u126 126),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6784,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z344 79),Z3883,(R (R Z7618 u44 44) u108 108),(R u79 Z344 79)⟩,⟨Z1290,Z5044,Z1290,Z1290⟩,⟨(R Z2240 u108 108),(R Z5843 u106 106),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3094 u44 44),Z6921,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z568,(R (R Z4552 u96 96) u126 126),(R (R Z7736 u44 44) u108 108),Z568⟩,⟨Z1481,(R Z5528 u90 90),Z1481,Z1481⟩,⟨(R u113 Z2527 113),Z6182,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3263 127),Z7043,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4746,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1796,(R Z5621 u102 102),Z1796,Z1796⟩,⟨Z2678,Z6590,Z2678,Z2678⟩,⟨Z3536,(R (R Z7183 u44 44) u108 108),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,Z7225,(R u65 Z19 65)⟩,⟨(R u15 Z768 15),(R (R Z4825 u90 90) u126 126),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z1850 104),(R (R Z5673 u102 102) u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2743 113),(R (R Z6682 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3764,Z7397,(R u84 Z177 84)⟩,⟨(R u22 Z1083 22),Z4981,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R (R Z5773 u106 106) u126 126),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u113 Z2943 113),(R (R Z6843 u44 44) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z411 1),Z4330,(R (R Z7647 u44 44) u108 108),(R u1 Z411 1)⟩,⟨Z1341,(R (R Z5430 u90 90) u126 126),Z1341,Z1341⟩,⟨Z2348,Z5982,Z2348,Z2348⟩,⟨(R u63 Z3127 63),Z6973,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z618,(R Z4600 u102 102),Z7767,Z618⟩,⟨(R (R (R (R Z1548 u86 86) u90 90) u96 96) u126 126),(R (R Z5550 u90 90) u126 126),(R (R (R (R Z1548 u86 86) u90 90) u96 96) u126 126),(R (R (R (R Z1548 u86 86) u90 90) u96 96) u126 126)⟩,⟨(R u49 Z2548 49),(R (R Z6330 u44 44) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3321,Z7104,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,Z7247,(R u1 Z36 1)⟩,⟨(R u22 Z881 22),(R (R Z4858 u96 96) u126 126),(R u22 Z881 22),(R u22 Z881 22)⟩,⟨Z1897,(R Z5713 u96 96),Z1897,Z1897⟩,⟨(R (R Z2802 u86 86) u102 102),Z6721,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,Z7451,(R u65 Z226 65)⟩,⟨(R Z1153 u24 24),(R Z5007 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2128,(R (R Z5796 u102 102) u106 106),Z2128,Z2128⟩,⟨Z2990,Z6884,Z2990,Z2990⟩⟩,⟨⟨Z462,(R (R Z4396 u90 90) u106 106),(R (R Z7681 u44 44) u108 108),Z462⟩,⟨Z1393,Z5469,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6064,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3199,(R (R Z6996 u44 44) u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u78 Z705 78),(R Z4659 u106 106),Z7813,(R u78 Z705 78)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5569 u90 90) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2595 49),(R (R Z6475 u44 44) u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3399,Z7129,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3684,(R (R Z7278 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z969,(R Z4886 u106 106),Z969,Z969⟩,⟨Z1943,(R (R Z5732 u96 96) u106 106),Z1943,Z1943⟩,⟨(R u127 Z2846 127),Z6753,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3866,Z7578,(R u15 Z302 15)⟩,⟨Z1254,(R Z5025 u102 102),Z1254,Z1254⟩,⟨(R Z2157 u44 44),(R (R Z5815 u102 102) u126 126),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3049 127),Z6905,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4510 u126 126),(R (R Z7707 u44 44) u108 108),(R u79 Z539 79)⟩,⟨(R u84 Z1440 84),(R Z5509 u90 90),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2503 u108 108),Z6126,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3248 127),(R (R Z7028 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u78 Z721 78),(R Z4728 u126 126),Z7851,(R u78 Z721 78)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5600 u96 96),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2647,Z6546,Z2647,Z2647⟩,⟨Z3489,(R (R Z7163 u44 44) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,Z7305,(R u65 Z129 65)⟩,⟨(R u84 Z1016 84),(R Z4957 u102 102),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2029,(R Z5753 u102 102),Z2029,Z2029⟩,⟨(R u88 Z2892 88),Z6807,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z354,Z3934,(R (R Z7626 u44 44) u108 108),Z354⟩,⟨Z1294,(R Z5050 u126 126),Z1294,Z1294⟩,⟨Z2312,(R (R Z5849 u106 106) u126 126),Z2312,Z2312⟩,⟨Z3099,Z6934,Z3099,Z3099⟩⟩,⟨⟨(R Z588 u44 44),Z4560,(R (R Z7743 u44 44) u108 108),(R Z588 u44 44)⟩,⟨Z1492,(R (R Z5534 u90 90) u96 96),Z1492,Z1492⟩,⟨(R u113 Z2531 113),Z6210,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3267 63),(R (R Z7048 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4750 u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1800,(R Z5635 u106 106),Z1800,Z1800⟩,⟨(R u84 Z2688 84),(R (R Z6612 u44 44) u108 108),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3553,Z7191,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,Z7229,(R u65 Z23 65)⟩,⟨(R u79 Z789 79),(R Z4837 u126 126),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 Z1857 104),Z5685,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2753,(R (R Z6686 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u84 Z184 84),Z3773,(R (R Z7429 u44 44) u108 108),(R u84 Z184 84)⟩,⟨(R u22 Z1093 22),Z4987,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2089,Z5779,Z2089,Z2089⟩,⟨(R u113 Z2953 113),(R (R Z6851 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z429,(R Z4344 u106 106),Z7651,Z429⟩,⟨Z1367,(R Z5447 u106 106),Z1367,Z1367⟩,⟨Z2353,Z6006,Z2353,Z2353⟩,⟨(R u127 Z3162 127),Z6979,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R Z4612 u102 102),(R (R Z7787 u44 44) u108 108),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5554 u90 90) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2568 113),Z6346,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3326,Z7108,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,Z7253,(R u1 Z40 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z4866,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z1918 u102 102),(R (R Z5717 u96 96) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2806,Z6728,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z237 65),Z3842,Z7477,(R u65 Z237 65)⟩,⟨(R u88 Z1159 88),(R (R Z5011 u96 96) u126 126),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2134 u106 106),(R (R Z5800 u102 102) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6890,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z483,Z4432,Z7686,Z483⟩,⟨Z1398,(R Z5477 u102 102),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6082 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3203,Z7000,Z3203,Z3203⟩⟩,⟨⟨(R u78 Z709 78),(R Z4668 u106 106),(R (R Z7834 u44 44) u108 108),(R u78 Z709 78)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5574 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2609 49),Z6495,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3418,Z7134,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z87,Z3699,(R (R Z7284 u44 44) u108 108),Z87⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4892,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z1948 u40 40),(R (R Z5736 u96 96) u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2852 127),Z6760,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3875,Z7587,(R u15 Z317 15)⟩,⟨Z1273,Z5033,Z1273,Z1273⟩,⟨(R Z2214 u44 44),(R (R Z5822 u106 106) u126 126),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3057 127),Z6909,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4519 u96 96) u102 102),(R (R Z7718 u44 44) u108 108),(R u79 Z550 79)⟩,⟨Z1465,(R (R Z5514 u90 90) u106 106),Z1465,Z1465⟩,⟨(R u49 Z2515 49),(R (R Z6150 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3253 127),Z7033,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4738,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1765,(R Z5606 u96 96),Z1765,Z1765⟩,⟨Z2659,Z6558,Z2659,Z2659⟩,⟨Z3498,Z7168,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z146,Z3741,Z7342,Z146⟩,⟨Z1049,Z4964,Z1049,Z1049⟩,⟨(R u104 Z2064 104),(R Z5757 u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 Z2899 104),Z6819,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4016 u102 102),Z7632,(R (R Z378 u24 24) u40 40)⟩,⟨Z1298,Z5054,Z1298,Z1298⟩,⟨Z2326,Z5860,Z2326,Z2326⟩,⟨Z3110,Z6938,Z3110,Z3110⟩⟩,⟨⟨Z593,Z4572,Z7755,Z593⟩,⟨Z1499,(R (R Z5538 u90 90) u96 96),Z1499,Z1499⟩,⟨(R u113 Z2535 113),Z6222,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3271 63),Z7052,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4806 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1813,Z5650,Z1813,Z1813⟩,⟨(R u84 Z2692 84),Z6623,(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3566,(R (R Z7197 u44 44) u108 108),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,Z7237,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4849 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1871,(R Z5704 u126 126),Z1871,Z1871⟩,⟨(R u22 Z2762 22),Z6703,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨Z189,Z3799,(R (R Z7439 u44 44) u108 108),Z189⟩,⟨(R (R u22 Z1097 22) u24 24),(R Z4991 u96 96),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨Z2099,(R Z5785 u126 126),Z2099,Z2099⟩,⟨Z2965,(R (R Z6869 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z441 65),(R Z4368 u126 126),(R (R Z7662 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1377,(R (R Z5457 u96 96) u106 106),Z1377,Z1377⟩,⟨Z2360,Z6018,Z2360,Z2360⟩,⟨(R u127 Z3166 127),Z6984,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4632,Z7792,(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5558 u90 90) u102 102) u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2572 113),Z6426,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3352,Z7115,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3670,(R (R Z7260 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R Z940 u20 20),(R Z4871 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1929,(R (R Z5721 u96 96) u102 102),Z1929,Z1929⟩,⟨(R u63 Z2815 63),Z6736,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z247,Z3854,Z7486,Z247⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5017,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2143,(R Z5805 u102 102),Z2143,Z2143⟩,⟨(R u63 Z3019 63),(R (R Z6896 u44 44) u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u78 Z496 78),Z4456,(R (R Z7692 u44 44) u108 108),(R u78 Z496 78)⟩,⟨Z1406,Z5484,Z1406,Z1406⟩,⟨Z2454,Z6094,Z2454,Z2454⟩,⟨(R u63 Z3235 63),(R (R Z7011 u44 44) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u78 Z713 78),Z4684,Z7840,(R u78 Z713 78)⟩,⟨Z1723,(R Z5581 u90 90),Z1723,Z1723⟩,⟨(R u113 Z2623 113),(R (R Z6514 u44 44) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3437,Z7144,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3708,Z7288,(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z4898,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R Z1999 u40 40),(R Z5743 u96 96),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2870,(R (R Z6774 u44 44) u108 108),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z335 79),Z3879,(R (R Z7600 u44 44) u108 108),(R u79 Z335 79)⟩,⟨(R Z1285 u90 90),(R Z5038 u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2235,(R Z5834 u126 126),Z2235,Z2235⟩,⟨Z3068,Z6915,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z557 79),(R Z4536 u96 96),(R (R Z7726 u44 44) u108 108),(R u79 Z557 79)⟩,⟨Z1471,(R (R Z5520 u90 90) u126 126),Z1471,Z1471⟩,⟨(R u49 Z2522 49),Z6158,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3257 127),Z7038,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4742 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1787,Z5614,Z1787,Z1787⟩,⟨(R Z2670 u20 20),Z6564,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3517,Z7172,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z156,Z3747,Z7352,Z156⟩,⟨Z1069,(R Z4969 u90 90),Z1069,Z1069⟩,⟨(R u104 Z2074 104),(R Z5761 u106 106),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6827,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u88 Z391 88),Z4084,(R (R Z7638 u44 44) u108 108),(R u88 Z391 88)⟩,⟨Z1302,(R (R Z5420 u90 90) u96 96),Z1302,Z1302⟩,⟨Z2331,(R Z5870 u126 126),Z2331,Z2331⟩,⟨Z3119,Z6945,Z3119,Z3119⟩⟩,⟨⟨Z603,Z4579,(R (R Z7759 u44 44) u108 108),Z603⟩,⟨Z1504,(R (R Z5542 u90 90) u102 102),Z1504,Z1504⟩,⟨(R u113 Z2540 113),(R (R Z6275 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3295 127),Z7066,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4813 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1818,(R (R Z5656 u96 96) u106 106),Z1818,Z1818⟩,⟨(R u49 Z2707 49),Z6662,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3579,Z7201,Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35391 ok35391)
