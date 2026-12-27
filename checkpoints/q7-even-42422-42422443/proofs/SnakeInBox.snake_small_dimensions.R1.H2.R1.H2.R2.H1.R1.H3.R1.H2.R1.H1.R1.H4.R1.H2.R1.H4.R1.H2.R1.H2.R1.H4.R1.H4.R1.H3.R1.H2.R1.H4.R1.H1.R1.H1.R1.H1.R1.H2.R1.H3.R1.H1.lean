import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s32446 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1134996726496591896) (lf 57349) (lf 57349)) (node (lf 1400995) (lf 810731500105793560) (lf 1400995) (lf 1400995)) (node (lf 6241738765) (lf 1008905280631341108) (lf 6241738765) (lf 6241738765)) (node (lf 8121147479) (lf 134151559610406) (lf 8121147479) (lf 8121147479))) (node (node (lf 900803497552822404) (lf 1135002774548742190) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 102816619602099) (lf 1008892084880769052) (lf 102816619602099) (lf 102816619602099)) (node (lf 1108007568553951382) (lf 1080987069293920352) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105591) (lf 14093582418) (lf 2105591) (lf 2105591))) (node (node (lf 14161207443) (lf 981897979403911246) (lf 14161207443) (lf 14161207443)) (node (lf 66524279119897) (lf 98960341893160) (lf 66524279119897) (lf 66524279119897)) (node (lf 1153045214564941984) (lf 1004410480989077554) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3391797) (lf 990895278289190972) (lf 3391797) (lf 3391797))) (node (node (lf 1286173) (lf 819734305072136208) (lf 1286173) (lf 1286173)) (node (lf 1564859) (lf 1080963973643681836) (lf 1564859) (lf 1564859)) (node (lf 16846250155) (lf 97865930522636) (lf 16846250155) (lf 16846250155)) (lf 3375473))) (node (node (node (lf 1597575) (lf 1135014318951071772) (lf 1597575) (lf 1597575)) (node (lf 57728185999399) (lf 963853888912883736) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929432590) (lf 1008908577555349562) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 113643491687329514818043960) (lf 11946033202) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 24740957921293) (lf 109963377926198) (lf 24740957921293) (lf 24740957921293)) (node (lf 11363716799950966136882) (lf 8855274910680699322396) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 121510733373595) (lf 9298167939321234718810) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067569) (lf 846767996659007526) (lf 8658067569) (lf 8658067569))) (node (node (lf 12147990661) (lf 1135026965952036954) (lf 12147990661) (lf 12147990661)) (node (lf 94905178124558541550600218) (lf 13422297128) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990819) (lf 1004423676739420234) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 909834884116725828) (lf 3547567) (lf 3547567))) (node (node (lf 12684861581) (lf 8855364976076177129488) (lf 12684861581) (lf 12684861581)) (node (lf 1459221259480481796) (lf 138546787123244) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194343) (lf 7231952416195958210572) (lf 16175194343) (lf 16175194343)) (lf 3219847))) (node (node (node (lf 2617319431) (lf 138549404860456) (lf 2617319431) (lf 2617319431)) (node (lf 1053944578863022218) (lf 8043744270026546003992) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7583965201) (lf 13422755904) (lf 7583965201) (lf 7583965201)) (node (lf 16846250171) (lf 107764756545596) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731956875) (lf 1080966176089964602) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407757334) (lf 8265069172313467502620) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057693) (lf 1044957718492545036) (lf 68725987057693) (lf 68725987057693)) (node (lf 3285391) (lf 846777892263657528) (lf 3285391) (lf 3285391))) (node (node (lf 14429642887) (lf 7895891089861657165840) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026797) (lf 1080977167783411752) (lf 35738222026797) (lf 35738222026797)) (node (lf 7047274567) (lf 630578719991365640) (lf 7047274567) (lf 7047274567)) (node (lf 3539279) (lf 111057922883658) (lf 3539279) (lf 3539279))) (node (node (lf 1826977) (lf 8264843990133075312664) (lf 1826977) (lf 1826977)) (node (lf 8486430125394151096454) (lf 1008926169741606956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17248952553) (lf 882782500026875916) (lf 17248952553) (lf 17248952553)) (lf 107212047908880))) (node (node (node (lf 22541666230281) (lf 123158389325868) (lf 22541666230281) (lf 22541666230281)) (node (lf 11745452175) (lf 109961632088092) (lf 11745452175) (lf 11745452175)) (node (lf 1728709) (lf 138546787582016) (lf 1728709) (lf 1728709)) (node (lf 141304224522429) (lf 13288210502) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10035389081661512712200) (lf 13087211584) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1515577) (lf 95660598984744) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 14966997074) (lf 778327) (lf 778327)) (node (lf 3359007) (lf 1098979471933440056) (lf 3359007) (lf 3359007))) (node (node (lf 101715631349897) (lf 79172890591248) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723570810925) (lf 109962840096812) (lf 68723570810925) (lf 68723570810925)) (node (lf 66528037642281) (lf 7231925392399170682888) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440993) (lf 1044956067077619804) (lf 3440993) (lf 3440993))) (node (node (lf 4362346521) (lf 783709901133545496) (lf 4362346521) (lf 4362346521)) (node (lf 120410416439435) (lf 1008905279020466228) (lf 120410416439435) (lf 120410416439435)) (node (lf 2007157) (lf 8560280119092047478796) (lf 2007157) (lf 2007157)) (lf 878301993096364056)))) (node (node (node (node (lf 155655) (lf 837759151358033948) (lf 155655) (lf 155655)) (node (lf 88859811084653856798556166) (lf 8855247886883911794712) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436383245) (lf 109963377115190) (lf 5436383245) (lf 5436383245)) (node (lf 16577880247) (lf 107763548586026) (lf 16577880247) (lf 16577880247))) (node (node (lf 2885787659) (lf 109964250480692) (lf 2885787659) (lf 2885787659)) (node (lf 102816619585683) (lf 6862999529118679597084) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332287348761) (lf 1135039060915486832) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056439) (lf 15570108504) (lf 2056439) (lf 2056439))) (node (node (lf 10537345171) (lf 113260637388878) (lf 10537345171) (lf 10537345171)) (node (lf 66524279021593) (lf 98964099989544) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925349) (lf 1004411581708681284) (lf 1925349) (lf 1925349)) (node (lf 3424567) (lf 990895278289256508) (lf 3424567) (lf 3424567))) (node (node (lf 10478164998020038606860) (lf 927820693310537744) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11806492703664705601592) (lf 927843783054671916) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8389533805) (lf 108861046964236) (lf 8389533805) (lf 8389533805)) (lf 3482023))) (node (node (node (lf 1597587) (lf 10939269160) (lf 1597587) (lf 1597587)) (node (lf 1333122667058085896) (lf 83570937298968) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 999912930287337614) (lf 1008916280176803898) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8389615731) (lf 134152364916786) (lf 8389615731) (lf 8389615731))) (node (node (lf 86321394720907) (lf 1008906383028650038) (lf 86321394720907) (lf 86321394720907)) (node (lf 134702591025331) (lf 927827290380304412) (lf 134702591025331) (lf 134702591025331)) (node (lf 9224371956933029675162) (lf 9298240000213807661152) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034785) (lf 846770195682263082) (lf 8658034785) (lf 8658034785))) (node (node (lf 810733705035399300) (lf 1135030262339436640) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 103916399583387) (lf 123151745286184) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315726437) (lf 127550328922192) (lf 7315726437) (lf 7315726437)) (node (lf 3293509) (lf 107759387934788) (lf 3293509) (lf 3293509))) (node (node (lf 8117414157133615939724) (lf 963849493148254224) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 123158724870188) (lf 1630279) (lf 1630279)) (node (lf 16040943791) (lf 8117396131735627300876) (lf 16040943791) (lf 16040943791)) (lf 3506557))) (node (node (node (lf 10134560903) (lf 102265520603180) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964941) (lf 981868289704280088) (lf 59926403964941) (lf 59926403964941)) (node (lf 12470512451469747699730) (lf 1080977167783411776) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727329366109) (lf 12617187388) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11745222795) (lf 13423370304) (lf 11745222795) (lf 11745222795)) (node (lf 101717107859607) (lf 8265105201110486532124) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709890977949) (lf 14966734898) (lf 123709890977949) (lf 123709890977949)) (node (lf 3293449) (lf 8117450199120411656248) (lf 3293449) (lf 3293449))) (node (node (lf 48930482233353) (lf 702640709391581200) (lf 48930482233353) (lf 48930482233353)) (node (lf 33539064504349) (lf 1135024762163740712) (lf 33539064504349) (lf 33539064504349)) (node (lf 16577798375) (lf 101164197019656) (lf 16577798375) (lf 16577798375)) (node (lf 3293523) (lf 120952453791824) (lf 3293523) (lf 3293523))) (node (node (lf 1826971) (lf 810731499300388888) (lf 1826971) (lf 1826971)) (node (lf 110514274869385) (lf 1135030259721961516) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852679251) (lf 8117477196528920117260) (lf 7852679251) (lf 7852679251)) (lf 1008895936393117712))) (node (node (node (lf 9740061028098951421958) (lf 138549404860460) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 8781505959233624260750) (lf 1080949679992406044) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2007261) (lf 1080977173689270350) (lf 2007261) (lf 2007261)) (node (lf 9445872513900345000124) (lf 13288439878) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 9731940489) (lf 113263121031246) (lf 9731940489) (lf 9731940489)) (node (lf 66524279136309) (lf 4295327784) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827031) (lf 14967079004) (lf 1827031) (lf 1827031)) (node (lf 3326247) (lf 1098979471933669432) (lf 3326247) (lf 3326247))) (node (node (lf 6107144219) (lf 109960826814480) (lf 6107144219) (lf 6107144219)) (node (lf 139100906021045) (lf 837768490630152236) (lf 139100906021045) (lf 139100906021045)) (node (lf 132506789404873) (lf 828737105475076104) (lf 132506789404873) (lf 132506789404873)) (lf 3539297)) (node (node (lf 6510092321) (lf 83567179038744) (lf 6510092321) (lf 6510092321)) (node (lf 981897982089117834) (lf 1008916279774150708) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13724936103172250681444) (lf 93469628776486) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 107212584779800)))) (node (node (node (node (lf 1106053) (lf 927831143905607708) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 900819991233216536) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315628101) (lf 1008916279908368438) (lf 7315628101) (lf 7315628101)) (node (lf 1112522164304265398) (lf 11409227818) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 13624254603) (lf 1008913530995081268) (lf 13624254603) (lf 13624254603)) (node (lf 8929061900174174208146) (lf 8264952078723155656732) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1549304248486510616) (lf 963883578008715342) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2023663) (lf 14764834908) (lf 2023663) (lf 2023663))) (node (node (lf 1286291) (lf 1008923975214694486) (lf 1286291) (lf 1286291)) (node (lf 101717040857240) (lf 1080963973643681832) (lf 101717040857240) (lf 101717040857240)) (node (lf 1925351) (lf 1004418178778546244) (lf 1925351) (lf 1925351)) (node (lf 3391803) (lf 8560280145480326545468) (lf 3391803) (lf 3391803))) (node (node (lf 14832345243) (lf 927851484065415184) (lf 14832345243) (lf 14832345243)) (node (lf 565315) (lf 1135009369000722476) (lf 565315) (lf 565315)) (node (lf 110016824881924623630630956) (lf 120955675049996) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3195253))) (node (node (node (lf 4630585349) (lf 113260637044776) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532266470469812234) (lf 1008916277895102488) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6510223439) (lf 981886981401952314) (lf 6510223439) (lf 6510223439)) (node (lf 8255135803) (lf 111063023042616) (lf 8255135803) (lf 8255135803))) (node (node (lf 79174300680324) (lf 102265520652346) (lf 79174300680324) (lf 79174300680324)) (node (lf 12685090997) (lf 1134992876326354972) (lf 12685090997) (lf 12685090997)) (node (lf 6510321755) (lf 12818907144) (lf 6510321755) (lf 6510321755)) (node (lf 8657838145) (lf 6936804531906789441586) (lf 8657838145) (lf 8657838145))) (node (node (lf 5838921751) (lf 138551552344184) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109979) (lf 113263120072744) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315693637) (lf 127558314950744) (lf 7315693637) (lf 7315693637)) (node (lf 3260743) (lf 990899677409542212) (lf 3260743) (lf 3260743))) (node (node (lf 221207) (lf 702645107438092312) (lf 221207) (lf 221207)) (node (lf 118211393167559) (lf 1008919572671741996) (lf 118211393167559) (lf 118211393167559)) (node (lf 1974385) (lf 846753701665669132) (lf 1974385) (lf 1974385)) (lf 3408255))) (node (node (node (lf 13355835527) (lf 13086752812) (lf 13355835527) (lf 13355835527)) (node (lf 11068532865973856059404) (lf 9298167903037351002136) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14430134419) (lf 117655797940288) (lf 14430134419) (lf 14430134419)) (node (lf 114852675792889672658419772) (lf 134153036005436) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 13892968591) (lf 117660831105088) (lf 13892968591) (lf 13892968591)) (node (lf 135801968418983) (lf 981870488727535644) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980386013) (lf 14966816828) (lf 16980386013) (lf 16980386013)) (node (lf 3490065) (lf 909828285167910968) (lf 3490065) (lf 3490065))) (node (node (lf 84628054252200188107210760) (lf 702640711002193936) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 68723570860061) (lf 1135026961187029032) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911015) (lf 111059801817096) (lf 16040911015) (lf 16040911015)) (node (lf 3211609) (lf 1044956066809086032) (lf 3211609) (lf 3211609))) (node (node (lf 1564815) (lf 109961363652632) (lf 1564815) (lf 1564815)) (node (lf 110514207752328) (lf 810743598491795502) (lf 110514207752328) (lf 110514207752328)) (node (lf 16846332147) (lf 76971720179724) (lf 16846332147) (lf 16846332147)) (lf 107212584583192))) (node (node (node (lf 110511187370119) (lf 107214061174830) (lf 110511187370119) (lf 110511187370119)) (node (lf 16107552912) (lf 810733698323677212) (lf 16107552912) (lf 16107552912)) (node (lf 48934106587207) (lf 1008923977697722454) (lf 48934106587207) (lf 48934106587207)) (node (lf 1056891) (lf 127556905664586) (lf 1056891) (lf 1056891))) (node (node (lf 5570224147) (lf 123158725681248) (lf 5570224147) (lf 5570224147)) (node (lf 31339772715033) (lf 119852807585832) (lf 31339772715033) (lf 31339772715033)) (node (lf 70925010280529) (lf 1826924) (lf 70925010280529) (lf 70925010280529)) (node (lf 3391789) (lf 8560172059089269456956) (lf 3391789) (lf 3391789))) (node (node (lf 12550643867) (lf 79172890624016) (lf 12550643867) (lf 12550643867)) (node (lf 138551150198964) (lf 963869282075574316) (lf 138551150198964) (lf 138551150198964)) (node (lf 128108541542600) (lf 846751503984590856) (lf 128108541542600) (lf 128108541542600)) (lf 3309923)) (node (node (lf 10805780625) (lf 981868287690637336) (lf 10805780625) (lf 10805780625)) (node (lf 5436432453) (lf 7896134304032744914996) (lf 5436432453) (lf 5436432453)) (node (lf 16980549875) (lf 107763280150566) (lf 16980549875) (lf 16980549875)) (lf 927848735823216664)))) (node (node (node (node (lf 1597573) (lf 1008895937198424092) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 837753101628162072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124504285802479628) (lf 8855446061760190873654) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 66528305946681) (lf 134151828045866) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 13624369291) (lf 107214464286772) (lf 13624369291) (lf 13624369291)) (node (lf 64325255864371) (lf 837755296893321244) (lf 64325255864371) (lf 64325255864371)) (node (lf 67626072694811) (lf 981902374564741206) (lf 67626072694811) (lf 67626072694811)) (node (lf 1958079) (lf 16375513196) (lf 1958079) (lf 1958079))) (node (node (lf 1286297) (lf 1135024766928781398) (lf 1286297) (lf 1286297)) (node (lf 33539064487979) (lf 1008908577555300392) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990891) (lf 107759388057668) (lf 1990891) (lf 1990891)) (node (lf 3440961) (lf 909834882237677636) (lf 3440961) (lf 3440961))) (node (node (lf 12684894365) (lf 109960827437072) (lf 12684894365) (lf 12684894365)) (node (lf 1630403) (lf 119852807749676) (lf 1630403) (lf 1630403)) (node (lf 7584210991) (lf 6789167508031340363788) (lf 7584210991) (lf 7584210991)) (lf 3449251))) (node (node (node (lf 13221568645) (lf 123158389325864) (lf 13221568645) (lf 13221568645)) (node (lf 129205167022219) (lf 7896134288639582126104) (lf 129205167022219) (lf 129205167022219)) (node (lf 53331750412305) (lf 113263120072768) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980598971) (lf 120958627840056) (lf 16980598971) (lf 16980598971))) (node (node (lf 1171471) (lf 963872585778118714) (lf 1171471) (lf 1171471)) (node (lf 1098981675520925874) (lf 1080973872201596956) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6241869853) (lf 882782499154460684) (lf 6241869853) (lf 6241869853)) (node (lf 141304157569248) (lf 846777890384609336) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 14429659287) (lf 6715299469142098378768) (lf 14429659287) (lf 14429659287)) (node (lf 9224227824150619963546) (lf 131954818023464) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443547845) (lf 1099005867393450088) (lf 16443547845) (lf 16443547845)) (node (lf 3359055) (lf 111056580640842) (lf 3359055) (lf 3359055))) (node (node (lf 1319067) (lf 900805697581842456) (lf 1319067) (lf 1319067)) (node (lf 118210990497927) (lf 1008923970718318636) (lf 118210990497927) (lf 118210990497927)) (node (lf 13577380161132323242064) (lf 882782498147827724) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 89619861667856))) (node (node (node (lf 7305658333200028598407) (lf 117658683621420) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049810471) (lf 85764860084252) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832787653) (lf 123153356161088) (lf 14832787653) (lf 14832787653)) (node (lf 139105067245789) (lf 13154058308) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 82209907356971112272592904) (lf 123158389325888) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 9076653869361651925158) (lf 9298167905236374257692) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135030266232520860) (lf 14966931530) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3490073) (lf 101160975990840) (lf 3490073) (lf 3490073))) (node (node (lf 101715094462601) (lf 79169132494864) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738221912093) (lf 131949449314344) (lf 35738221912093) (lf 35738221912093)) (node (lf 9076870068535266164902) (lf 127552476479496) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490139) (lf 1099005860212703312) (lf 3490139) (lf 3490139))) (node (node (lf 2214830097) (lf 1008889885857480728) (lf 2214830097) (lf 2214830097)) (node (lf 127556839309448) (lf 837768491032854580) (lf 127556839309448) (lf 127556839309448)) (node (lf 16846315731) (lf 1098955282677628940) (lf 16846315731) (lf 16846315731)) (lf 878297595049787416))) (node (node (node (lf 110511187435657) (lf 981880387217866798) (lf 110511187435657) (lf 110511187435657)) (node (lf 1466419) (lf 109961632120860) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 1008926176720978010) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007727) (lf 14764703824) (lf 1007727) (lf 1007727))) (node (node (lf 1269907) (lf 13423370360) (lf 1269907) (lf 1269907)) (node (lf 35737953542169) (lf 138546786959400) (lf 35737953542169) (lf 35737953542169)) (node (lf 106390194929471083827036192) (lf 105014501179430) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3457327) (lf 909830484728037436) (lf 3457327) (lf 3457327))) (node (node (lf 12550627467) (lf 810727105817378832) (lf 12550627467) (lf 12550627467)) (node (lf 532543) (lf 1135006070465789996) (lf 532543) (lf 532543)) (node (lf 7315742763) (lf 74774039101448) (lf 7315742763) (lf 7315742763)) (lf 3309929)) (node (node (lf 319523) (lf 1134990677302935576) (lf 319523) (lf 319523)) (node (lf 6241738821) (lf 9298122882434240004148) (lf 6241738821) (lf 6241738821)) (node (lf 16980549813) (lf 11140792358) (lf 16980549813) (lf 16980549813)) (lf 1008895936929988632))))) (node (node (node (node (node (lf 155653) (lf 89620666974236) (lf 155653) (lf 155653)) (node (lf 1466531) (lf 900818891721572376) (lf 1466531) (lf 1466531)) (node (lf 7315480589) (lf 9298167918430513791028) (lf 7315480589) (lf 7315480589)) (node (lf 8121147447) (lf 97867943788586) (lf 8121147447) (lf 8121147447))) (node (node (lf 900803498022609030) (lf 819754099167117364) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 100617462112403) (lf 1080949679992438812) (lf 100617462112403) (lf 100617462112403)) (node (lf 1108007568553853078) (lf 123158725066848) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105583) (lf 127557442535506) (lf 2105583) (lf 2105583))) (node (node (lf 12013756563) (lf 1008919577168183374) (lf 12013756563) (lf 12013756563)) (node (lf 35737953443865) (lf 109963242799144) (lf 35737953443865) (lf 35737953443865)) (node (lf 140752589668512) (lf 1004410481391730744) (lf 140752589668512) (lf 140752589668512)) (node (lf 3424565) (lf 1044938474622943292) (lf 3424565) (lf 3424565))) (node (node (lf 10478020867438799962124) (lf 837748699823554576) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1564855) (lf 100063611633708) (lf 1564855) (lf 1564855)) (node (lf 15772246187) (lf 101164465455116) (lf 15772246187) (lf 15772246187)) (lf 3408241))) (node (node (node (lf 1204363) (lf 10939105320) (lf 1204363) (lf 1204363)) (node (lf 57727112241161) (lf 981868287690801176) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532717255) (lf 1080966172667019322) (lf 131405532717255) (lf 131405532717255)) (node (lf 113643749955258445145505848) (lf 11946098738) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1946296333) (lf 109964250497078) (lf 1946296333) (lf 1946296333)) (node (lf 1387172460931514421) (lf 837755300651417628) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 120410684874907) (lf 1080983765390327898) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658067553) (lf 6936804527508742930474) (lf 8658067553) (lf 8658067553))) (node (node (lf 1286277) (lf 1080987066810892384) (lf 1286277) (lf 1286277)) (node (lf 103916399648939) (lf 113254932676648) (lf 103916399648939) (lf 103916399648939)) (node (lf 1597603) (lf 1044957722653294666) (lf 1597603) (lf 1597603)) (node (lf 3178821) (lf 107758045757508) (lf 3178821) (lf 3178821))) (node (node (lf 14832345229) (lf 927820696129224720) (lf 14832345229) (lf 14832345229)) (node (lf 15369576645) (lf 113263120072748) (lf 15369576645) (lf 15369576645)) (node (lf 16175194319) (lf 7453313345080875483148) (lf 16175194319) (lf 16175194319)) (lf 3375485))) (node (node (node (lf 4764803079) (lf 95668450738220) (lf 4764803079) (lf 4764803079)) (node (lf 8633913991695749628042) (lf 8855401009271242670104) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192721) (lf 138551887888448) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846119099) (lf 108864268189756) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731956871) (lf 102265521111098) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957927) (lf 8855364982673246896156) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369885) (lf 122604942622732) (lf 8389369885) (lf 8389369885)) (node (lf 3350935) (lf 9002857885863061717048) (lf 3350935) (lf 3350935))) (node (node (lf 14429905047) (lf 8264825971336519286800) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026781) (lf 113257751363624) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274535) (lf 630578721870413832) (lf 7047274535) (lf 7047274535)) (node (lf 3162451) (lf 8560280153176907939914) (lf 3162451) (lf 3162451))) (node (node (lf 1269911) (lf 702645112806801432) (lf 1269911) (lf 1269911)) (node (lf 8486466154191170060422) (lf 1080983764853276716) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140753663541480) (lf 9002893890470824935436) (lf 140753663541480) (lf 140753663541480)) (lf 109964250185744))) (node (node (node (lf 9739988966106397196292) (lf 131952334995500) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16040452267) (lf 963856087935942684) (lf 16040452267) (lf 16040452267)) (node (lf 2007251) (lf 963883583377424462) (lf 2007251) (lf 2007251)) (node (lf 139104664395965) (lf 13288276038) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 9731956877) (lf 138549404860480) (lf 9731956877) (lf 9731956877)) (node (lf 35737953558581) (lf 98959536521256) (lf 35737953558581) (lf 35737953558581)) (node (lf 778319) (lf 1564760) (lf 778319) (lf 778319)) (node (lf 3490079) (lf 101162318233656) (lf 3490079) (lf 3490079))) (node (node (lf 828750302635278472) (lf 1134986279256391696) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723570810909) (lf 1008901980485435436) (lf 68723570810909) (lf 68723570810909)) (node (lf 13282196226605860044900) (lf 7231952413996934955016) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3473761) (lf 1099005860212736104) (lf 3473761) (lf 3473761))) (node (node (lf 6509830169) (lf 810731499300421656) (lf 6509830169) (lf 6509830169)) (node (lf 129206509461643) (lf 98964100087860) (lf 129206509461643) (lf 129206509461643)) (node (lf 68727597867123) (lf 990868891083964428) (lf 68727597867123) (lf 68727597867123)) (lf 837759151089598488)))) (node (node (node (node (lf 155659) (lf 89620667170844) (lf 155659) (lf 155659)) (node (lf 88859811120682653817520134) (lf 810731503863889944) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7315628113) (lf 927841584031465526) (lf 7315628113) (lf 7315628113)) (node (lf 16577781975) (lf 108863060230186) (lf 16577781975) (lf 16577781975))) (node (node (lf 9597722763) (lf 927840490224205876) (lf 9597722763) (lf 9597722763)) (node (lf 133603213631667) (lf 810733699129049116) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526426882073) (lf 138551887888504) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056431) (lf 884824) (lf 2056431) (lf 2056431))) (node (node (lf 12147957907) (lf 113262784872526) (lf 12147957907) (lf 12147957907)) (node (lf 101717107974297) (lf 1135006070465789992) (lf 101717107974297) (lf 101717107974297)) (node (lf 1990885) (lf 909834883244310596) (lf 1990885) (lf 1990885)) (node (lf 3473719) (lf 1044938474623008828) (lf 3473719) (lf 3473719))) (node (node (lf 10478164998020239958028) (lf 1008885487811166224) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 96718788228421268288241696) (lf 1008908577555300396) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68727060930605) (lf 111060070252556) (lf 68727060930605) (lf 68727060930605)) (lf 3506545))) (node (node (node (lf 7158066364012550996100) (lf 13086752808) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333122668064743432) (lf 1134990677303099416) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 1071978770998050958) (lf 1080973874214862906) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8389615723) (lf 103366441533496) (lf 8389615723) (lf 8389615723))) (node (node (lf 86321394720901) (lf 1008913531129298998) (lf 86321394720901) (lf 86321394720901)) (node (lf 12685058227) (lf 1008892084880932892) (lf 12685058227) (lf 12685058227)) (node (lf 9224371956933029609626) (lf 1135030259722158176) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658034753) (lf 1044928579018293290) (lf 8658034753) (lf 8658034753))) (node (node (lf 1237015) (lf 1135030264486920288) (lf 1237015) (lf 1237015)) (node (lf 138001394393259) (lf 131948912050216) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852597349) (lf 127558314950736) (lf 7852597349) (lf 7852597349)) (node (lf 3342661) (lf 1098986069003206724) (lf 3342661) (lf 3342661))) (node (node (lf 270363) (lf 8855446040869469945872) (lf 270363) (lf 270363)) (node (lf 12027664488512300269574) (lf 131954818023468) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911055) (lf 828739304498331660) (lf 16040911055) (lf 16040911055)) (lf 3539325))) (node (node (node (lf 11208302727) (lf 4295327779) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723149) (lf 9298140881439586730008) (lf 59927477723149) (lf 59927477723149)) (node (lf 12470512453668770955282) (lf 113257751363648) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727329366077) (lf 120958896275516) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 13892706443) (lf 113260637044800) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669479) (lf 963856090218020892) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353243) (lf 12819300408) (lf 16980353243) (lf 16980353243)) (node (lf 3326217) (lf 882806689282687032) (lf 3326217) (lf 3326217))) (node (node (lf 48932092846089) (lf 702640709660016656) (lf 48932092846089) (lf 48932092846089)) (node (lf 68723570860085) (lf 1008926169741606952) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638257863) (lf 103363220307976) (lf 15638257863) (lf 15638257863)) (node (lf 3359063) (lf 127550328864848) (lf 3359063) (lf 3359063))) (node (node (lf 1237135) (lf 819738698689347608) (lf 1237135) (lf 1237135)) (node (lf 128106595147913) (lf 131949449314348) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852679219) (lf 8560199054298754662412) (lf 7852679219) (lf 7852679219)) (lf 1008913528579162128))) (node (node (node (lf 9740061028098951421956) (lf 810743601377476654) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 16174669969) (lf 85769960357916) (lf 16174669969) (lf 16174669969)) (node (lf 2007237) (lf 113263120416846) (lf 2007237) (lf 2007237)) (node (lf 1153060609606779068) (lf 13556645962) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10805715085) (lf 117661167542358) (lf 10805715085) (lf 10805715085)) (node (lf 35737953558569) (lf 13422133288) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827023) (lf 15570821224) (lf 1827023) (lf 1827023)) (node (lf 3424553) (lf 7453367414664683094076) (lf 3424553) (lf 3424553))) (node (node (lf 6107389979) (lf 927820693310373904) (lf 6107389979) (lf 6107389979)) (node (lf 139100906021021) (lf 98960341893164) (lf 139100906021021) (lf 139100906021021)) (node (lf 132506789388489) (lf 7231970428395444469768) (lf 132506789388489) (lf 132506789388489)) (lf 3162467)) (node (node (lf 10805813401) (lf 109961363685400) (lf 10805813401) (lf 10805813401)) (node (lf 1053955576127045770) (lf 1080973873812209716) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 112434676557187077582389300) (lf 97867675353126) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 109962102767640)))) (node (node (node (node (lf 1138821) (lf 963877533110681628) (lf 1138821) (lf 1138821)) (node (lf 127005875298439) (lf 7600878297068635340824) (lf 127005875298439) (lf 127005875298439)) (node (lf 6241689613) (lf 109963377573942) (lf 6241689613) (lf 6241689613)) (node (lf 70926621122649) (lf 120957688315946) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 11476787339) (lf 98964099989539) (lf 11476787339) (lf 11476787339)) (node (lf 8929061901273685835922) (lf 810733702887145500) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1549304248956297240) (lf 8855446074954330406990) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 2023647) (lf 134155183489116) (lf 2023647) (lf 2023647))) (node (node (lf 1482899) (lf 1008923977362178134) (lf 1482899) (lf 1482899)) (node (lf 12416630936) (lf 100063611633704) (lf 12416630936) (lf 12416630936)) (node (lf 1990887) (lf 122608700555332) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 990895279363031100) (lf 3350935) (lf 3350935))) (node (node (lf 103914386186381) (lf 981894679593959440) (lf 103914386186381) (lf 103914386186381)) (node (lf 581699) (lf 13422297132) (lf 581699) (lf 581699)) (node (lf 1957999) (lf 127552744914956) (lf 1957999) (lf 1957999)) (lf 3277173))) (node (node (node (lf 4630618117) (lf 117658683621416) (lf 4630618117) (lf 4630618117)) (node (lf 102816082649227) (lf 1080973871933161496) (lf 102816082649227) (lf 102816082649227)) (node (lf 7583965263) (lf 8855446063959214129210) (lf 7583965263) (lf 7583965263)) (node (lf 16980599027) (lf 12348686392) (lf 16980599027) (lf 16980599027))) (node (node (lf 85771571798154) (lf 107214866481210) (lf 85771571798154) (lf 85771571798154)) (node (lf 134702859493557) (lf 963880281889751068) (lf 134702859493557) (lf 134702859493557)) (node (lf 68725987057755) (lf 14966390792) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050865) (lf 1044932977064804402) (lf 17249050865) (lf 17249050865))) (node (node (lf 10268893331) (lf 684626310882066448) (lf 10268893331) (lf 10268893331)) (node (lf 7010609527555859234970) (lf 117661166649384) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852564549) (lf 1044957723861254236) (lf 7852564549) (lf 7852564549)) (node (lf 3293511) (lf 1044942872938086468) (lf 3293511) (lf 3293511))) (node (node (lf 221199) (lf 702645107706527768) (lf 221199) (lf 221199)) (node (lf 127007486189767) (lf 1080977167783411756) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129722695761) (lf 8117414146134136815628) (lf 62129722695761) (lf 62129722695761)) (lf 3441023))) (node (node (node (lf 11208417415) (lf 13423108140) (lf 11208417415) (lf 11208417415)) (node (lf 1351139265865949196) (lf 1080947481506611224) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 16309248211) (lf 1135024762163740736) (lf 16309248211) (lf 16309248211)) (node (lf 114852675792889672658288700) (lf 108864805060676) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1187857) (lf 119857706909760) (lf 1187857) (lf 1187857)) (node (lf 135801968418967) (lf 9298140883638609985564) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101304989) (lf 13154902084) (lf 15101304989) (lf 15101304989)) (node (lf 3522833) (lf 909828285704781880) (lf 3522833) (lf 3522833))) (node (node (lf 10330573028833030774792) (lf 900805697044971536) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 35738221977645) (lf 1080987063388209192) (lf 35738221977645) (lf 35738221977645)) (node (lf 16577781959) (lf 9127460872) (lf 16577781959) (lf 16577781959)) (node (lf 3277145) (lf 120953527566416) (lf 3277145) (lf 3277145))) (node (node (lf 1826959) (lf 927825091356852248) (lf 1826959) (lf 1826959)) (node (lf 1044945627757707400) (lf 1008916279371497518) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443662515) (lf 990868890010124300) (lf 16443662515) (lf 16443662515)) (lf 89620398571544))) (node (node (node (lf 84122371432581) (lf 109962841055278) (lf 84122371432581) (lf 84122371432581)) (node (lf 16107552912) (lf 819740897712635932) (lf 16107552912) (lf 16107552912)) (node (lf 103367511432038939215151126) (lf 1080981571735781462) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1056887) (lf 13556875338) (lf 1056887) (lf 1056887))) (node (node (lf 5570256915) (lf 131954818441328) (lf 5570256915) (lf 5570256915)) (node (lf 66524279136297) (lf 123151745122344) (lf 66524279136297) (lf 66524279136297)) (node (lf 106390194929471084095537232) (lf 16376389748) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3457325) (lf 882808888305942588) (lf 3457325) (lf 3457325))) (node (node (lf 14698127515) (lf 1134986279256424464) (lf 14698127515) (lf 14698127515)) (node (lf 1135011022429913244) (lf 1008905279020367916) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 131957033582792) (lf 882780299124572168) (lf 131957033582792) (lf 131957033582792)) (lf 3178857)) (node (node (lf 15100813465) (lf 1008889885857513496) (lf 15100813465) (lf 15100813465)) (node (lf 6241787979) (lf 927840487338524724) (lf 6241787979) (lf 6241787979)) (node (lf 139104664576181) (lf 108862791794726) (lf 139104664576181) (lf 139104664576181)) (lf 963859940656201752)))) (node (node (node (node (lf 1138823) (lf 1008913529384468508) (lf 1138823) (lf 1138823)) (node (lf 1035927981061849222) (lf 9297996766251510611992) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 1008906380142968886) (lf 1695823) (lf 1695823)) (node (lf 66527500640313) (lf 101167015591986) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 13624500363) (lf 837769597188259894) (lf 13624500363) (lf 13624500363)) (node (lf 64325524299827) (lf 900822190524940316) (lf 64325524299827) (lf 64325524299827)) (node (lf 104576584825608357357961242) (lf 8855446079352376918102) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445859000902036996286) (lf 828753596807315494) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12147957893) (lf 1008926174237950042) (lf 12147957893) (lf 12147957893)) (node (lf 33539064422427) (lf 1080966172666970152) (lf 33539064422427) (lf 33539064422427)) (node (lf 1925315) (lf 122608700719172) (lf 1925315) (lf 1925315)) (node (lf 3473729) (lf 909834882774548548) (lf 3473729) (lf 3473729))) (node (node (lf 14832378013) (lf 1135017066924834832) (lf 14832378013) (lf 14832378013)) (node (lf 1663171) (lf 123151745286188) (lf 1663171) (lf 1663171)) (node (lf 7449960495) (lf 6936741460621285212172) (lf 7449960495) (lf 7449960495)) (lf 3506553))) (node (node (node (lf 1155205) (lf 131952334995496) (lf 1155205) (lf 1155205)) (node (lf 837765199679471754) (lf 8265069170114444247064) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62127843434513) (lf 119860189937728) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315739) (lf 127555697705016) (lf 16846315739) (lf 16846315739))) (node (node (lf 3154255887) (lf 981886984287633466) (lf 3154255887) (lf 3154255887)) (node (lf 1499191) (lf 109961632743452) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 1004410478438940684) (lf 68725718605853) (lf 68725718605853)) (node (lf 3162371) (lf 846777890921480248) (lf 3162371) (lf 3162371))) (node (node (lf 12282159251) (lf 684626312492679184) (lf 12282159251) (lf 12282159251)) (node (lf 9224227823600260169882) (lf 13422755880) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 134155989721284) (lf 76974940848136) (lf 134155989721284) (lf 134155989721284)) (node (lf 3408207) (lf 990902974870585418) (lf 3408207) (lf 3408207))) (node (node (lf 1319063) (lf 7600761203478323494936) (lf 1319063) (lf 1319063)) (node (lf 118211393151111) (lf 1080981565829988396) (lf 118211393151111) (lf 118211393151111)) (node (lf 13577380161132323209296) (lf 882782498684698636) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 89619861700624))) (node (node (node (lf 1122313) (lf 117660831105068) (lf 1122313) (lf 1122313)) (node (lf 11142328850567594852366) (lf 810733698323644444) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16443482323) (lf 1135030259721961536) (lf 16443482323) (lf 16443482323)) (node (lf 139105067245757) (lf 120959433146436) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10035389073414974177288) (lf 131952334995520) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653869361651925142) (lf 1080949680529866780) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 1564752) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 990893079265935416) (lf 3391773) (lf 3391773))) (node (node (lf 10805780617) (lf 109960826781712) (lf 10805780617) (lf 10805780617)) (node (lf 68723839311917) (lf 1135039055815114792) (lf 68723839311917) (lf 68723839311917)) (node (lf 1908841) (lf 9127690248) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 134148204101712) (lf 3318163) (lf 3318163))) (node (node (lf 4362346525) (lf 1080947480969150488) (lf 4362346525) (lf 4362346525)) (node (lf 1663051) (lf 837768494790950964) (lf 1663051) (lf 1663051)) (node (lf 16846315699) (lf 990868890010189836) (lf 16846315699) (lf 16846315699)) (lf 810737553325326360))) (node (node (node (lf 684626317392527492) (lf 1008901984982138926) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 32439284441139) (lf 927827290380140572) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804116066455) (lf 1080983770759037018) (lf 135804116066455) (lf 135804116066455)) (node (lf 974959) (lf 15570108496) (lf 974959) (lf 974959))) (node (node (lf 1466515) (lf 138551888207996) (lf 1466515) (lf 1466515)) (node (lf 66524816023605) (lf 109962840096808) (lf 66524816023605) (lf 66524816023605)) (node (lf 140752589668572) (lf 990896932522786854) (lf 140752589668572) (lf 140752589668572)) (node (lf 3506479) (lf 909830486070214716) (lf 3506479) (lf 3506479))) (node (node (lf 14698111115) (lf 9297969740255699828752) (lf 14698111115) (lf 14698111115)) (node (lf 516155) (lf 100059853537324) (lf 516155) (lf 516155)) (node (lf 16040943819) (lf 1098953083654373384) (lf 16040943819) (lf 16040943819)) (lf 3342697)) (node (node (lf 352291) (lf 783709902341521432) (lf 352291) (lf 352291)) (node (lf 7315480645) (lf 8265123228703135580212) (lf 7315480645) (lf 7315480645)) (node (lf 16443547829) (lf 120957419880486) (lf 16443547829) (lf 16443547829)) (lf 1008913529116033048))))) (node (node (node (node (node (lf 286725) (lf 89620667007004) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 7896017195049270280216) (lf 1368103) (lf 1368103)) (node (lf 6241787973) (lf 1080962874669400116) (lf 6241787973) (lf 6241787973)) (node (lf 7986667575) (lf 101166478721066) (lf 7986667575) (lf 7986667575))) (node (node (lf 900803498022609028) (lf 837768497676632116) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 133602945179827) (lf 85769960390684) (lf 133602945179827) (lf 133602945179827)) (node (lf 9076798001593970114710) (lf 1135030264822464608) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105567) (lf 14093746258) (lf 2105567) (lf 2105567))) (node (node (lf 14161240211) (lf 1008919579315667022) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023593) (lf 1008905279020367912) (lf 66524816023593) (lf 66524816023593)) (node (lf 106994141370981130044981282) (lf 101161445752888) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359031) (lf 103361341423676) (lf 3359031) (lf 3359031))) (node (node (lf 10478164998020239958042) (lf 9297996761853464100880) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1564847) (lf 102258876825644) (lf 1564847) (lf 1564847)) (node (lf 1126030764498567338) (lf 103363488743436) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3441009))) (node (node (node (lf 1335435) (lf 100066497314856) (lf 1335435) (lf 1335435)) (node (lf 57728185999369) (lf 1008889885857677336) (lf 57728185999369) (lf 57728185999369)) (node (lf 113813078204559) (lf 102262634971194) (lf 113813078204559) (lf 113813078204559)) (node (lf 113643749955257345633878072) (lf 120958225186866) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3020038157) (lf 963870386754863158) (lf 3020038157) (lf 3020038157)) (node (lf 103916265447603) (lf 9297996768450533867548) (lf 103916265447603) (lf 103916265447603)) (node (lf 9224371956933029675210) (lf 1135026961187274842) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658067521) (lf 828755797172748330) (lf 8658067521) (lf 8658067521))) (node (node (lf 1482909) (lf 123156242038880) (lf 1482909) (lf 1482909)) (node (lf 103916399648923) (lf 117653516058664) (lf 103916399648923) (lf 103916399648923)) (node (lf 8929278100447367282850) (lf 122609103372362) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195205) (lf 990899676335702084) (lf 3195205) (lf 3195205))) (node (node (lf 14832607389) (lf 8265105194513416765456) (lf 14832607389) (lf 14832607389)) (node (lf 13490495621) (lf 117661166649388) (lf 13490495621) (lf 13490495621)) (node (lf 16175194287) (lf 828739302619283468) (lf 16175194287) (lf 16175194287)) (lf 3391869))) (node (node (node (lf 4765048839) (lf 98966985670700) (lf 4765048839) (lf 4765048839)) (node (lf 33538124898317) (lf 963853891194765336) (lf 33538124898317) (lf 33538124898317)) (node (lf 1728595) (lf 981897974504865856) (lf 1728595) (lf 1728595)) (node (lf 2072701) (lf 111063291478076) (lf 2072701) (lf 2072701))) (node (node (lf 11745239183) (lf 107214866939962) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957911) (lf 927827293198991388) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305051) (lf 14966636582) (lf 15101305051) (lf 15101305051)) (node (lf 3178761) (lf 882806687403638840) (lf 3178761) (lf 3178761))) (node (node (lf 7896026202252887867526) (lf 8855121781696298680336) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 68723839311931) (lf 1008923970718318632) (lf 68723839311931) (lf 68723839311931)) (node (lf 6912794663) (lf 91268592222216) (lf 6912794663) (lf 6912794663)) (node (lf 3195219) (lf 990902975944425546) (lf 3195219) (lf 3195219))) (node (node (lf 1269903) (lf 9297861658262689251352) (lf 1269903) (lf 1269903)) (node (lf 8486466157489704943750) (lf 1080987063388209196) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990771) (lf 909804095912099852) (lf 1990771) (lf 1990771)) (lf 927831143100301328))) (node (node (node (lf 9740061023700435124228) (lf 10939727916) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11745419407) (lf 981870486713860124) (lf 11745419407) (lf 11745419407)) (node (lf 16443482309) (lf 981897981886939214) (lf 16443482309) (lf 16443482309)) (node (lf 1153060609606975708) (lf 120959567364166) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 9731956873) (lf 138551552344128) (lf 9731956873) (lf 9731956873)) (node (lf 31339772813353) (lf 100059182366760) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843423) (lf 1826904) (lf 1843423) (lf 1843423)) (node (lf 3162407) (lf 990893080339775544) (lf 3162407) (lf 3162407))) (node (node (lf 1269787) (lf 810727101253910544) (lf 1269787) (lf 1269787)) (node (lf 68723570745373) (lf 95665565057068) (lf 68723570745373) (lf 68723570745373)) (node (lf 13282160193960349040680) (lf 7453313342881852227592) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3490145)) (node (node (lf 4362346513) (lf 819738698689380376) (lf 4362346513) (lf 4362346513)) (node (lf 129207314768011) (lf 1135006070465888308) (lf 129207314768011) (lf 129207314768011)) (node (lf 68727597867109) (lf 1044912086612508684) (lf 68727597867109) (lf 68727597867109)) (lf 878304192119652376)))) (node (node (node (node (lf 286739) (lf 107212853215260) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 9297969744653746339864) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6241787917) (lf 100063611715638) (lf 6241787917) (lf 6241787917)) (node (lf 16577781943) (lf 111062083518506) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403029131) (lf 963877534721294388) (lf 10403029131) (lf 10403029131)) (node (lf 6863008549520194945170) (lf 7896017197248293535772) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526963769369) (lf 8265105228598277226574) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056415) (lf 16375513176) (lf 2056415) (lf 2056415))) (node (node (lf 1253523) (lf 1135020366734786638) (lf 1253523) (lf 1253523)) (node (lf 101717040857240) (lf 100059853537320) (lf 101717040857240) (lf 101717040857240)) (node (lf 1876163) (lf 1004413780731969604) (lf 1876163) (lf 1876163)) (node (lf 3506487) (lf 103361341489212) (lf 3506487) (lf 3506487))) (node (node (lf 10537361549) (lf 79172890787856) (lf 10537361549) (lf 10537361549)) (node (lf 11806492703664705601568) (lf 1080966172666970156) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584194605) (lf 9395896332) (lf 7584194605) (lf 7584194605)) (lf 3539313))) (node (node (node (lf 1089541) (lf 13423108136) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 927851484602286104) (lf 1400875) (lf 1400875)) (node (lf 1071978770998018190) (lf 109963646009402) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8389615707) (lf 107764488110136) (lf 8389615707) (lf 8389615707))) (node (node (lf 702640716170477700) (lf 107214598504502) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134702859460787) (lf 1080949679992602652) (lf 134702859460787) (lf 134702859460787)) (node (lf 9224371956382669815962) (lf 1135039055815180400) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657969249) (lf 93465736773674) (lf 8657969249) (lf 8657969249))) (node (node (lf 3691192343) (lf 1135039058432458864) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393243) (lf 8053588008) (lf 138001394393243) (lf 138001394393243)) (node (lf 7047258181) (lf 14966161488) (lf 7047258181) (lf 7047258181)) (node (lf 3162439) (lf 990899676335767620) (lf 3162439) (lf 3162439))) (node (node (lf 270359) (lf 1008885489422041104) (lf 270359) (lf 270359)) (node (lf 12027736546106338197510) (lf 13422755884) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911023) (lf 7231970430594467725324) (lf 16040911023) (lf 16040911023)) (lf 3359103))) (node (node (node (lf 13355786375) (lf 10939269164) (lf 13355786375) (lf 13355786375)) (node (lf 1351112876580225036) (lf 8855446045267516456984) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 14698602707) (lf 1135020364117164096) (lf 14698602707) (lf 14698602707)) (node (lf 68727329235005) (lf 127555966140476) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 11745222791) (lf 113262784528448) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669463) (lf 9298122869240100470812) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832853149) (lf 14966784056) (lf 14832853149) (lf 14832853149)) (node (lf 3375377) (lf 891813886658396216) (lf 3375377) (lf 3375377))) (node (node (lf 10330573028833030774806) (lf 6641530507245635469328) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 33539064438813) (lf 1080983764853276712) (lf 33539064438813) (lf 33539064438813)) (node (lf 15638257831) (lf 107761266884616) (lf 15638257831) (lf 15638257831)) (node (lf 3424599) (lf 7248478288) (lf 3424599) (lf 3424599))) (node (node (lf 1564823) (lf 837753097467265048) (lf 1564823) (lf 1564823)) (node (lf 128106595131529) (lf 1135039055815114796) (lf 128106595131529) (lf 128106595131529)) (node (lf 7718199347) (lf 909804097791148044) (lf 7718199347) (lf 7718199347)) (lf 1080953530431176720))) (node (node (node (lf 84122371432583) (lf 837765199141748782) (lf 84122371432583) (lf 84122371432583)) (node (lf 1425552) (lf 1134992876326158364) (lf 1425552) (lf 1425552)) (node (lf 134155184259268) (lf 1135020369217814606) (lf 134155184259268) (lf 134155184259268)) (node (lf 1139548161054572732) (lf 13556711498) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10805715081) (lf 119860190797914) (lf 10805715081) (lf 10805715081)) (node (lf 35737953558553) (lf 113254932512808) (lf 35737953558553) (lf 35737953558553)) (node (lf 1843297) (lf 1564780) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 882808886426894396) (lf 3162411) (lf 3162411))) (node (node (lf 10537361555) (lf 1008885487811002384) (lf 10537361555) (lf 10537361555)) (node (lf 139100905971869) (lf 109963242799148) (lf 139100905971869) (lf 139100905971869)) (node (lf 131957033582820) (lf 846751502105542664) (lf 131957033582820) (lf 131957033582820)) (lf 3195235)) (node (node (lf 10805813393) (lf 927825091356885016) (lf 10805813393) (lf 10805813393)) (node (lf 1053962173196812426) (lf 109963243356212) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13724918087124272316468) (lf 101166210285606) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 109964250251288)))) (node (node (node (node (lf 1204357) (lf 981874339434151964) (lf 1204357) (lf 1204357)) (node (lf 819750800901554310) (lf 819738703118647320) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7315431437) (lf 927841586850152502) (lf 7315431437) (lf 7315431437)) (node (lf 66528306077785) (lf 127554758180906) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13624270987) (lf 98966986227764) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 9297969746852769595420) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 1008919574282502222) (lf 1794139) (lf 1794139)) (node (lf 2023615) (lf 15570141288) (lf 2023615) (lf 2023615))) (node (node (lf 10537345157) (lf 117658683899990) (lf 10537345157) (lf 10537345157)) (node (lf 12416614552) (lf 102258876825640) (lf 12416614552) (lf 12416614552)) (node (lf 1892547) (lf 990899676537126980) (lf 1892547) (lf 1892547)) (node (lf 3375425) (lf 1044938474891575356) (lf 3375425) (lf 3375425))) (node (node (lf 121506572230797) (lf 1008916277358231568) (lf 121506572230797) (lf 121506572230797)) (node (lf 680003) (lf 113254932676652) (lf 680003) (lf 680003)) (node (lf 7584211047) (lf 9396125708) (lf 7584211047) (lf 7584211047)) (lf 3309941))) (node (node (node (lf 9463472261) (lf 119857706909736) (lf 9463472261) (lf 9463472261)) (node (lf 129205167055019) (lf 109961364307992) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436465169) (lf 9298167921729048674362) (lf 5436465169) (lf 5436465169)) (node (lf 16980599019) (lf 115461069619256) (lf 16980599019) (lf 16980599019))) (node (node (lf 85771370446980) (lf 109964250529850) (lf 85771370446980) (lf 85771370446980)) (node (lf 16443187381) (lf 981894680399265820) (lf 16443187381) (lf 16443187381)) (node (lf 53332555816989) (lf 14966423564) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050849) (lf 7231970454783723536440) (lf 17249050849) (lf 17249050849))) (node (node (lf 10268893319) (lf 684626311150501904) (lf 10268893319) (lf 10268893319)) (node (lf 9224227824150620029098) (lf 119860189937704) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443580645) (lf 122610311331932) (lf 16443580645) (lf 16443580645)) (node (lf 3391821) (lf 1098986069003436100) (lf 3391821) (lf 3391821))) (node (node (lf 188431) (lf 6862891440528599253016) (lf 188431) (lf 188431)) (node (lf 113812943986823) (lf 113257751363628) (lf 113812943986823) (lf 113812943986823)) (node (lf 13577380161132323242088) (lf 846753703007846412) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3506559))) (node (node (node (lf 13355901063) (lf 13423370284) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 9298239960631389061144) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 119854821228608) (lf 14698569875) (lf 14698569875)) (node (lf 114852675792889672121417788) (lf 111063828348996) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 44531361882121) (lf 119859854393408) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968320663) (lf 8855446047466539712540) (lf 135801968320663) (lf 135801968320663)) (node (lf 139103322218653) (lf 14966882372) (lf 139103322218653) (lf 139103322218653)) (node (lf 3375385) (lf 909828287046959160) (lf 3375385) (lf 3375385))) (node (node (lf 10268893321) (lf 9297861653864642740240) (lf 10268893321) (lf 10268893321)) (node (lf 35738221977629) (lf 123153356161064) (lf 35738221977629) (lf 35738221977629)) (node (lf 16577781927) (lf 9127526408) (lf 16577781927) (lf 16577781927)) (node (lf 3391835) (lf 1098999263142838352) (lf 3391835) (lf 3391835))) (node (node (lf 8191210140627507527822) (lf 963853888912687128) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1044945627757707400) (lf 819754092523339828) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577880275) (lf 1044912086343876620) (lf 16577880275) (lf 16577880275)) (lf 107212584615960))) (node (node (node (lf 110510650499205) (lf 927837191689322542) (lf 110510650499205) (lf 110510650499205)) (node (lf 16107552912) (lf 837755296490553372) (lf 16107552912) (lf 16107552912)) (node (lf 103367511432038939215052822) (lf 117661166927958) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1056879) (lf 134153975529546) (lf 1056879) (lf 1056879))) (node (node (lf 5570453523) (lf 131954818703472) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136281) (lf 131948911886376) (lf 66524279136281) (lf 66524279136281)) (node (lf 106390194929471084095537184) (lf 882810541465698342) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3359023) (lf 891816085681651772) (lf 3359023) (lf 3359023))) (node (node (lf 12550627475) (lf 810727102059282448) (lf 12550627475) (lf 12550627475)) (node (lf 138551150198940) (lf 1080962874132037676) (lf 138551150198940) (lf 138551150198940)) (node (lf 131957033566408) (lf 882780301003620360) (lf 131957033566408) (lf 131957033566408)) (lf 3211625)) (node (node (lf 15100813457) (lf 1080947480969183256) (lf 15100813457) (lf 15100813457)) (node (lf 7315529803) (lf 8265105214304626065460) (lf 7315529803) (lf 7315529803)) (node (lf 16980549861) (lf 111061815083046) (lf 16980549861) (lf 16980549861)) (lf 963877532842246168)))) (node (node (node (node (lf 1204359) (lf 107212853674012) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 109961363849240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535523139655) (lf 109963645550650) (lf 44535523139655) (lf 44535523139655)) (node (lf 113643749955258445950943288) (lf 103366038880306) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7453250302387237781643) (lf 100066497396790) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325524332597) (lf 7600896313666168111132) (lf 64325524332597) (lf 64325524332597)) (node (lf 104576584825608357357895706) (lf 1080981566367072342) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105473) (lf 7231970444888118886438) (lf 2105473) (lf 2105473))) (node (node (lf 1253509) (lf 1008926176385433690) (lf 1253509) (lf 1253509)) (node (lf 67623924949035) (lf 102262634922024) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925283) (lf 1099000917779185732) (lf 1925283) (lf 1925283)) (node (lf 3506497) (lf 8117477227315245695044) (lf 3506497) (lf 3506497))) (node (node (lf 103914654638221) (lf 7896134284241535614992) (lf 103914654638221) (lf 103914654638221)) (node (lf 1728707) (lf 131948912050220) (lf 1728707) (lf 1728707)) (node (lf 7449731119) (lf 765688907835981836) (lf 7449731119) (lf 7449731119)) (lf 3539321))) (node (node (node (lf 13221601413) (lf 10939727912) (lf 13221601413) (lf 13221601413)) (node (lf 1053944579064422562) (lf 8855364980474223640600) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7584096337) (lf 123158724870208) (lf 7584096337) (lf 7584096337)) (node (lf 16846315707) (lf 12348915768) (lf 16846315707) (lf 16846315707))) (node (node (lf 5301739535) (lf 1008908582051905594) (lf 5301739535) (lf 5301739535)) (node (lf 31339772796967) (lf 1135017067730141212) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389402717) (lf 122604942393356) (lf 8389402717) (lf 8389402717)) (node (lf 3187075) (lf 8117414170323392626744) (lf 3187075) (lf 3187075))) (node (node (lf 14429642899) (lf 900803498021683216) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 138551887888424) (lf 1548349) (lf 1548349)) (node (lf 1892455) (lf 6789032397843495747592) (lf 1892455) (lf 1892455)) (node (lf 3457359) (lf 1044946171204337738) (lf 3457359) (lf 3457359))) (node (node (lf 1319055) (lf 7895909108658213191704) (lf 1319055) (lf 1319055)) (node (lf 8486466157489772093634) (lf 117655797940268) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13577380161132188991568) (lf 8117450174931155845132) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 783715955024183312))) (node (node (node (lf 22541666164743) (lf 119857706909740) (lf 22541666164743) (lf 22541666164743)) (node (lf 11142328850567594819598) (lf 837755296490520604) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1810643) (lf 131949449314368) (lf 1810643) (lf 1810643)) (node (lf 139105067049149) (lf 127556503011396) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10035389081661512728588) (lf 131954482479168) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 9076653869361651826838) (lf 9298239962830412316700) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 778320) (lf 794719) (lf 794719)) (node (lf 3490077) (lf 1044936275599687736) (lf 3490077) (lf 3490077))) (node (node (lf 12416458905) (lf 927820693310341136) (lf 12416458905) (lf 12416458905)) (node (lf 68723839311901) (lf 138546787581992) (lf 68723839311901) (lf 68723839311901)) (node (lf 62129454243881) (lf 6789149491433807593480) (lf 62129454243881) (lf 62129454243881)) (node (lf 3375457) (lf 120953527566424) (lf 3375457) (lf 3375457))) (node (node (lf 6509830173) (lf 83570937102360) (lf 6509830173) (lf 6509830173)) (node (lf 6107553867) (lf 109963242897460) (lf 6107553867) (lf 6107553867)) (node (lf 16309182643) (lf 1044912086343942156) (lf 16309182643) (lf 16309182643)) (lf 878300893584719896))) (node (node (node (lf 7379382255801213173892) (lf 1080959579020197934) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 92487031301390908245950482) (lf 963856087935975452) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108007568553951430) (lf 119860190183514) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 115457138689183988937637950) (lf 884816) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1728659) (lf 138551888470140) (lf 1728659) (lf 1728659)) (node (lf 31339638497305) (lf 95665565057064) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709958095008) (lf 105014501408806) (lf 123709958095008) (lf 123709958095008)) (node (lf 3162419) (lf 945859281344397372) (lf 3162419) (lf 3162419))) (node (node (lf 14698373275) (lf 819734301314039824) (lf 14698373275) (lf 14698373275)) (node (lf 516151) (lf 109963377033260) (lf 516151) (lf 516151)) (node (lf 16040943787) (lf 91268860657676) (lf 16040943787) (lf 16040943787)) (lf 3178861)) (node (node (lf 417827) (lf 783709906099617816) (lf 417827) (lf 417827)) (node (lf 5033730061) (lf 981883682867068980) (lf 5033730061) (lf 5033730061)) (node (lf 1135041812513980596) (lf 127554489745446) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 89620399194136))))) (node (node (node (node (node (lf 548869) (lf 819744752848519196) (lf 548869) (lf 548869)) (node (lf 30239724216359) (lf 8264952076524132401176) (lf 30239724216359) (lf 30239724216359)) (node (lf 7315529797) (lf 1135006070466347060) (lf 7315529797) (lf 7315529797)) (node (lf 16577880279) (lf 103365502009386) (lf 16577880279) (lf 16577880279))) (node (node (lf 1138699) (lf 98966985769012) (lf 1138699) (lf 1138699)) (node (lf 133603213615283) (lf 1134992876326191132) (lf 133603213615283) (lf 133603213615283)) (node (lf 66526963769431) (lf 131954818089072) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105535) (lf 14764703832) (lf 2105535) (lf 2105535))) (node (node (lf 14161436819) (lf 1080977171206242382) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023577) (lf 1080962874132037672) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892581) (lf 122608163618876) (lf 1892581) (lf 1892581)) (node (lf 3408183) (lf 1098981670956695612) (lf 3408183) (lf 3408183))) (node (node (lf 85837127663781805736280076) (lf 109960826978320) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806208975238779568160) (lf 109963645501484) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 68727060930667) (lf 107761535320076) (lf 68727060930667) (lf 68727060930667)) (lf 3457393))) (node (node (node (lf 1597579) (lf 102265520603176) (lf 1597579) (lf 1597579)) (node (lf 1333122668064743462) (lf 1080947480969347096) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1071978770998051014) (lf 1135009369000771642) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056315) (lf 11946262578) (lf 2056315) (lf 2056315))) (node (node (lf 3020136461) (lf 981884785264377910) (lf 3020136461) (lf 3020136461)) (node (lf 12416622771) (lf 109961632284700) (lf 12416622771) (lf 12416622771)) (node (lf 8191345281055680184474) (lf 1080987063925211232) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034801) (lf 846770193803214890) (lf 8658034801) (lf 8658034801))) (node (node (lf 1482885) (lf 123158389522528) (lf 1482885) (lf 1482885)) (node (lf 138001394393267) (lf 119852807749672) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876069) (lf 122610311200848) (lf 1876069) (lf 1876069)) (node (lf 3260741) (lf 1044942872669454404) (lf 3260741) (lf 3260741))) (node (node (lf 121508719730829) (lf 8855401004873196158992) (lf 121508719730829) (lf 121508719730829)) (node (lf 1026930679425286276) (lf 119860189937708) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943823) (lf 828739303156154380) (lf 16040943823) (lf 16040943823)) (lf 3416479))) (node (node (node (lf 9597689991) (lf 100066497314860) (lf 9597689991) (lf 9597689991)) (node (lf 59927477723179) (lf 8265123213309972791320) (lf 59927477723179) (lf 59927477723179)) (node (lf 12470512453668972421186) (lf 1008919572671742016) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 68727732084797) (lf 12617121852) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 13892722831) (lf 1135009371618508858) (lf 13892722831) (lf 13892722831)) (node (lf 135802102669491) (lf 9298086840443081441308) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103322218715) (lf 14966669354) (lf 139103322218715) (lf 139103322218715)) (node (lf 3211529) (lf 882806687940509752) (lf 3211529) (lf 3211529))) (node (node (lf 1253401) (lf 684626316250775568) (lf 1253401) (lf 1253401)) (node (lf 33539064504365) (lf 117655797940264) (lf 33539064504365) (lf 33539064504365)) (node (lf 16040927463) (lf 93467615510536) (lf 16040927463) (lf 16040927463)) (node (lf 3277139) (lf 1044946171472969802) (lf 3277139) (lf 3277139))) (node (node (lf 1564827) (lf 83565836828696) (lf 1564827) (lf 1564827)) (node (lf 128106595147973) (lf 123153356161068) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986913395) (lf 909804096448970764) (lf 7986913395) (lf 7986913395)) (lf 963877532305375248))) (node (node (node (lf 9740061028098481635332) (lf 13087211564) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16040452263) (lf 1008892084880736284) (lf 16040452263) (lf 16040452263)) (node (lf 1810629) (lf 1008919579651211342) (lf 1810629) (lf 1810629)) (node (lf 1153060609606975676) (lf 127556637229126) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 88520417976457) (lf 113263120769102) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339772813337) (lf 102258474057768) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827035) (lf 14764728412) (lf 1827035) (lf 1827035)) (node (lf 3309863) (lf 1044936275868319800) (lf 3309863) (lf 3309863))) (node (node (lf 3959660571) (lf 79169132527632) (lf 3959660571) (lf 3959660571)) (node (lf 103916399665309) (lf 819754091852234796) (lf 103916399665309) (lf 103916399665309)) (node (lf 13282196222757368004648) (lf 828737103596027912) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3514795)) (node (node (lf 6509830161) (lf 837753097467297816) (lf 6509830161) (lf 6509830161)) (node (lf 1053962173398212802) (lf 963880283500363828) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727597867061) (lf 1098955282677858316) (lf 68727597867061) (lf 68727597867061)) (lf 89620398735384)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109964250284060) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 819738699360550936) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315529741) (lf 927851486615552054) (lf 7315529741) (lf 7315529741)) (node (lf 16577650871) (lf 11409162282) (lf 16577650871) (lf 16577650871))) (node (node (lf 11476770955) (lf 1008905283517022260) (lf 11476770955) (lf 11476770955)) (node (lf 8929043885775664726162) (lf 8043591149838238384156) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1549291054346977304) (lf 8855401038958056620110) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 2056383) (lf 127558113624156) (lf 2056383) (lf 2056383))) (node (node (lf 12147990675) (lf 981902379597906006) (lf 12147990675) (lf 12147990675)) (node (lf 12416630964) (lf 109963377033256) (lf 12416630964) (lf 12416630964)) (node (lf 1876131) (lf 122608700489796) (lf 1876131) (lf 1876131)) (node (lf 3359035) (lf 1098981670956761148) (lf 3359035) (lf 3359035))) (node (node (lf 12684861595) (lf 1134986279256588304) (lf 12684861595) (lf 12684861595)) (node (lf 11806492703664705568800) (lf 102262634922028) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8389500973) (lf 9395961868) (lf 8389500973) (lf 8389500973)) (lf 3178869))) (node (node (node (lf 872488965) (lf 13423370280) (lf 872488965) (lf 872488965)) (node (lf 32438747504683) (lf 963880281621315608) (lf 32438747504683) (lf 32438747504683)) (node (lf 8781650092016033906830) (lf 1135017069743407162) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389615675) (lf 108863999754296) (lf 8389615675) (lf 8389615675))) (node (node (lf 702640716170477700) (lf 1135007172595253302) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16443154611) (lf 85769960554524) (lf 16443154611) (lf 16443154611)) (node (lf 1810525) (lf 1826879) (lf 1810525) (lf 1810525)) (node (lf 8657969217) (lf 1044928579018358826) (lf 8657969217) (lf 8657969217))) (node (node (lf 5838675991) (lf 138549404860536) (lf 5838675991) (lf 5838675991)) (node (lf 102816351084699) (lf 138546787123240) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852630117) (lf 1044957723190165586) (lf 7852630117) (lf 7852630117)) (node (lf 3211591) (lf 107759388000324) (lf 3211591) (lf 3211591))) (node (node (lf 270351) (lf 1080943083460100112) (lf 270351) (lf 270351)) (node (lf 12027736550504384708614) (lf 138551887888428) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040714415) (lf 846753701128798220) (lf 16040714415) (lf 16040714415)) (lf 3383707))) (node (node (node (lf 11208351879) (lf 4496818220) (lf 11208351879) (lf 11208351879)) (node (lf 1351139265865949226) (lf 1008889887468552216) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 16309215443) (lf 1008923970718318656) (lf 16309215443) (lf 16309215443)) (node (lf 68726792364093) (lf 12617351228) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 13892706439) (lf 117658683621440) (lf 13892706439) (lf 13892706439)) (node (lf 100617327796375) (lf 8265123215508996046876) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766813) (lf 12819333180) (lf 139103053766813) (lf 139103053766813)) (node (lf 3457297) (lf 891813887195267128) (lf 3457297) (lf 3457297))) (node (node (lf 10330573028832560988168) (lf 6862891436130552741904) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 68723570860077) (lf 119854821228584) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040911047) (lf 108860778528776) (lf 16040911047) (lf 16040911047)) (node (lf 3490135) (lf 134148203937872) (lf 3490135) (lf 3490135))) (node (node (lf 1826967) (lf 83567179005976) (lf 1826967) (lf 1826967)) (node (lf 127556839325892) (lf 138546787581996) (lf 127556839325892) (lf 127556839325892)) (node (lf 16577896691) (lf 9002920912068589207564) (lf 16577896691) (lf 16577896691)) (lf 89620398538776))) (node (node (node (lf 110510650499207) (lf 95668450885678) (lf 110510650499207) (lf 110510650499207)) (node (lf 1966254) (lf 783712100156801052) (lf 1966254) (lf 1966254)) (node (lf 1761367) (lf 981902379933450326) (lf 1761367) (lf 1761367)) (node (lf 1153060609204125884) (lf 120959835799626) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 720655664502898824) (lf 123158725419104) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524816023607) (lf 117653515894824) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555800657) (lf 884831) (lf 53332555800657) (lf 53332555800657)) (node (lf 3375405) (lf 882808886963765308) (lf 3375405) (lf 3375405))) (node (node (lf 10537361547) (lf 1080943082922672144) (lf 10537361547) (lf 10537361547)) (node (lf 103916332548252) (lf 927840484519739436) (lf 103916332548252) (lf 103916332548252)) (node (lf 1080992019110461640) (lf 8117414143935113560072) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3260771)) (node (node (lf 15100813469) (lf 963853888912719896) (lf 15100813469) (lf 15100813469)) (node (lf 8634058124478159274122) (lf 1135017069340753972) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13724936101522781798452) (lf 103365233573926) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 927831143637172248)))) (node (node (node (node (lf 1335429) (lf 981891931620196380) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652258) (lf 837753097870065688) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7315628045) (lf 8855401025763917086774) (lf 7315628045) (lf 7315628045)) (node (lf 66528306077753) (lf 11409391658) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11476885643) (lf 98964100112436) (lf 11476885643) (lf 11476885643)) (node (lf 33538930286643) (lf 819740902141902876) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398278219) (lf 1080977168320561230) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958111) (lf 134155988795496) (lf 1958111) (lf 1958111))) (node (node (lf 12147990681) (lf 117660831383638) (lf 12147990681) (lf 12147990681)) (node (lf 1531963) (lf 109963645501480) (lf 1531963) (lf 1531963)) (node (lf 1892515) (lf 1044957722250641476) (lf 1892515) (lf 1892515)) (node (lf 3408193) (lf 9003056046445689634876) (lf 3408193) (lf 3408193))) (node (node (lf 10805813389) (lf 1080973871396290576) (lf 10805813389) (lf 10805813389)) (node (lf 1614019) (lf 117653516058668) (lf 1614019) (lf 1614019)) (node (lf 7584211023) (lf 134149814779916) (lf 7584211023) (lf 7584211023)) (lf 3424633))) (node (node (node (lf 1122437) (lf 123156241842216) (lf 1122437) (lf 1122437)) (node (lf 129204361715851) (lf 1135017067461705752) (lf 129204361715851) (lf 129204361715851)) (node (lf 62128917192783) (lf 9298239979323086733370) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980599003) (lf 12348751928) (lf 16980599003) (lf 16980599003))) (node (node (lf 85771571798148) (lf 927843788759089210) (lf 85771571798148) (lf 85771571798148)) (node (lf 16443220149) (lf 1008916278163537948) (lf 16443220149) (lf 16443220149)) (node (lf 8389369947) (lf 860278797688422412) (lf 8389369947) (lf 8389369947)) (node (lf 17248952545) (lf 7453331383668640809016) (lf 17248952545) (lf 17248952545))) (node (node (lf 12282175639) (lf 6641512492847125954576) (lf 12282175639) (lf 12282175639)) (node (lf 9224227824150620029082) (lf 123158724870184) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15638241477) (lf 127558314983528) (lf 15638241477) (lf 15638241477)) (node (lf 3490125) (lf 990900776921169990) (lf 3490125) (lf 3490125))) (node (node (lf 86441664369572614215221262) (lf 702645109048705048) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127008023060679) (lf 1135020364117164076) (lf 127008023060679) (lf 127008023060679)) (node (lf 13577312605488510992464) (lf 7453367388276404027404) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 734172510832263184))) (node (node (node (lf 13356032135) (lf 113260637044780) (lf 13356032135) (lf 13356032135)) (node (lf 25841409253391) (lf 1134990677303558168) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929206034056095482002) (lf 1080987063388209216) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 114852675792886373586534460) (lf 13153992772) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10035172900632860393480) (lf 123156241842240) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 7010591510958326464662) (lf 1008892086491807772) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353181) (lf 14966898758) (lf 16980353181) (lf 16980353181)) (node (lf 3424537) (lf 945857082321141816) (lf 3424537) (lf 3424537))) (node (node (lf 12416393367) (lf 79167790317584) (lf 12416393367) (lf 12416393367)) (node (lf 68723839311925) (lf 1135030259721961512) (lf 68723839311925) (lf 68723839311925)) (node (lf 15503777959) (lf 120955406614536) (lf 15503777959) (lf 15503777959)) (node (lf 3473755) (lf 127550597431376) (lf 3473755) (lf 3473755))) (node (node (lf 2214830105) (lf 981868287690604568) (lf 2214830105) (lf 2214830105)) (node (lf 127556839325832) (lf 819754096281436212) (lf 127556839325832) (lf 127556839325832)) (node (lf 16577880243) (lf 76973062357004) (lf 16577880243) (lf 16577880243)) (lf 783715955561054232))) (node (node (node (lf 110511187370117) (lf 963865988708352046) (lf 110511187370117) (lf 110511187370117)) (node (lf 1966224) (lf 85766202294300) (lf 1966224) (lf 1966224)) (node (lf 103367511432038389123694614) (lf 1135024767264325718) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1007735) (lf 720976) (lf 1007735) (lf 1007735))) (node (node (lf 1237139) (lf 13423108216) (lf 1237139) (lf 1237139)) (node (lf 35737953542185) (lf 8053424168) (lf 35737953542185) (lf 35737953542185)) (node (lf 106390194929471084095471648) (lf 909832139229970470) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3408175) (lf 909830484191166524) (lf 3408175) (lf 3408175))) (node (node (lf 14698111123) (lf 8264952072126085890064) (lf 14698111123) (lf 14698111123)) (node (lf 138551150149788) (lf 98964099989548) (lf 138551150149788) (lf 138551150149788)) (node (lf 7315742795) (lf 990866690986868744) (lf 7315742795) (lf 7315742795)) (lf 3260777)) (node (node (lf 1008894837687255184) (lf 83570937135128) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 5436432397) (lf 963869284357554228) (lf 5436432397) (lf 5436432397)) (node (lf 139104664461493) (lf 11140726822) (lf 139104664461493) (lf 139104664461493)) (lf 981891931351760920)))) (node (node (node (node (lf 1335431) (lf 1134996726765027356) (lf 1335431) (lf 1335431)) (node (lf 31338833174537) (lf 927825091357048856) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929465358) (lf 927843783054721082) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 113643749955258445950812216) (lf 111062620389426) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1155085) (lf 107214598045750) (lf 1155085) (lf 1155085)) (node (lf 1387141674337476658) (lf 8264979100320919928860) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 138003542139083) (lf 1008926171352268890) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067577) (lf 846767994779959334) (lf 8658067577) (lf 8658067577))) (node (node (lf 1482905) (lf 119859854639194) (lf 1482905) (lf 1482905)) (node (lf 94905178124558541550665754) (lf 1135009369000722472) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990851) (lf 122609103142986) (lf 1990851) (lf 1990851)) (node (lf 3522881) (lf 8560199085085080240196) (lf 3522881) (lf 3522881))) (node (node (lf 121506840682637) (lf 8265069165716397735952) (lf 121506840682637) (lf 121506840682637)) (node (lf 1613893) (lf 8053588012) (lf 1613893) (lf 1613893)) (node (lf 16175194347) (lf 6936804511016068513804) (lf 16175194347) (lf 16175194347)) (lf 3187075))) (node (node (node (lf 1613957) (lf 13087211560) (lf 1613957) (lf 1613957)) (node (lf 1053937981793255562) (lf 927825094175735832) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6510223377) (lf 131954818023488) (lf 6510223377) (lf 6510223377)) (node (lf 16846250203) (lf 134152767569976) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301985295) (lf 1008913531397734458) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 8043708243428550230044) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321693) (lf 1004423672578670604) (lf 6510321693) (lf 6510321693)) (node (lf 3219847) (lf 8560136028093227171896) (lf 3219847) (lf 3219847))) (node (node (lf 12282159239) (lf 7600743184681767469072) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026805) (lf 1008919572671741992) (lf 35738222026805) (lf 35738222026805)) (node (lf 7986815079) (lf 7231754255613330292744) (lf 7986815079) (lf 7986815079)) (node (lf 3490127) (lf 111057922818122) (lf 3490127) (lf 3490127))) (node (node (lf 1564833) (lf 8043483061248158040088) (lf 1564833) (lf 1564833)) (node (lf 7896134315035445444742) (lf 1135024762163740716) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194345) (lf 8560172032700990390284) (lf 16175194345) (lf 16175194345)) (lf 837759150552727568))) (node (node (node (lf 22541666164741) (lf 123156241842220) (lf 22541666164741) (lf 22541666164741)) (node (lf 11745452199) (lf 85766202261532) (lf 11745452199) (lf 11745452199)) (node (lf 16443400389) (lf 1135039055815114816) (lf 16443400389) (lf 16443400389)) (node (lf 141304224719037) (lf 13154222148) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10035389081661512728584) (lf 10939727936) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9076653868811560468630) (lf 1134992876326813724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 1826896) (lf 778331) (lf 778331)) (node (lf 3522845) (lf 101162318168120) (lf 3522845) (lf 3522845))) (node (node (lf 12416393353) (lf 1008885487810969616) (lf 12416393353) (lf 12416393353)) (node (lf 33538661785629) (lf 95661806960684) (lf 33538661785629) (lf 33538661785629)) (node (lf 66527500754985) (lf 7231889363602151653384) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408225) (lf 127550597431384) (lf 3408225) (lf 3408225))) (node (node (lf 2214797329) (lf 1134990677302902808) (lf 2214797329) (lf 2214797329)) (node (lf 129207314800843) (lf 963869282075672628) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224480056519836713138) (lf 76973062422540) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 819744752580083736))) (node (node (node (lf 900799099506311300) (lf 107214061633582) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 92487031319405306755432466) (lf 981870486713892892) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 999917328870719638) (lf 1135026966287581274) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105595) (lf 16375513168) (lf 2105595) (lf 2105595))) (node (node (lf 12013723795) (lf 963883583041880142) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119913) (lf 819754091852234792) (lf 66524279119913) (lf 66524279119913)) (node (lf 1153045214564941984) (lf 1004410480452206634) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3309875) (lf 103359999246396) (lf 3309875) (lf 3309875))) (node (node (lf 8043618171440365453450) (lf 900819990696345616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516143) (lf 1008906378532012076) (lf 516143) (lf 516143)) (node (lf 16846250187) (lf 93467883945996) (lf 16846250187) (lf 16846250187)) (lf 3285391)) (node (node (lf 1368227) (lf 6715425574329711493144) (lf 1368227) (lf 1368227)) (node (lf 7315628107) (lf 8855446060660679245876) (lf 7315628107) (lf 7315628107)) (node (lf 2023543) (lf 11140956198) (lf 2023543) (lf 2023543)) (lf 107212585238552))))))
set_option maxRecDepth 524288 in
private def p32446 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdc8148128a0e314d42fe506f881e1952836c14d20d71d8436bc7990dad41a62778e32a0cf12245fb50658a6a15b4831c5130bf91bae3cc86eaa0c301846a4474f8ece1d3a384c7990e11417e2f683a10e521e5282ec261012608fa82dc04f20ae086282cc0570aae0f12319c2030c7218cc1495057819a032401543a187220e82010c5150042086282ac4dd0d6213d227fc4d109fd1de682a877913a20bb4587477986061de282aca1d18120bc4590505383b60d0c0b38184a0a305ec06081d4a09f07743b481850dbf1c8436f503183d240c2826c639066913e626e84f8a09715342b850498b42167c2924b0d870604dc16b4a0f82da00aa4e5c7610f2f1e643cb482b9056283c4e782ef1395283e18382f5161920ae18482f3060a283a3e8d0490fa20c1c415504986120c143f450478a9a15b2822c04b208700dc03d504184be08f281fc5250ada02dc508503d84ce16fc1374b138d021a243324a15962628525c7cb8f155e2a8c1a08a84a07713a430583b7090540e651a8061133140de5148a19068227da81ac6b3142240842925033907e238418187fea063137435884f51faa3df280fc39b0b0614925c7d01f173e0d0c5c74fad80763eb2817ca4f16aa01844d6502d8a2a008410d433787020cda606c1f309fd2c4e606830305da2c4a606cb2d05e2303250aca1513ba0bac514502b8032008403d5029803a01ea813c293005608cc0bc8338a04b1a0c33550238096086a810c5550aa21a6a13ec1fd04f9407e1a6835918493f2631c833694231acc7e4477994220bac50e46c98ef21d6c364501d83e2058a80dc2dd026e04fc040501983fe153410b50178176097219cc381067140561c086390671404e0b881a8a023160c04d8240841b07e4020820ca01f16b42d48524892311c424845038d6e140a5ebc48b0912320a4ffc9ff17ae36f41fd8de297af27fc5eb83f91b812f5e1ff89ff9b9a37242088db685cf0b9c4ff900f17aa0c1c5eb500f85da0bd45f149ff85ce282c4ff82ef1401403609c8480880310041fe8f308e531d6c394500b8372070c0b150098b8216fc34d4f818aae3e02215c4e5018e10aa803c6a10c5a162425b86550b721e943d38782871b1a8c1bc81e906b60e32802c6a50715400e1cc84eb09d20f1237ec79f0df940062c6858917913ffe0f88ffd818e03ba13acf9f0856031c13a4ffb9c5a087c6f84f299ff63ca42998f5a9ff714bc2988f2a8e4b041c22b42bf86fa0afa363c6c70e493f4e1bc8fd29ff30e6402880d107893fde1618f809e933c8c2088f489feb3c8c20a8dd09fe702441f44ff182e605bc1f44fef89d20504015816d03a93fb638a86f58f5e1bd20e8c1bf03a203ba7f5c75f0db71e9c36d4fe98272058a396c72d0e7102de31a86330a4902ce0598013016d08660ff82189fcf02441f54f8183fe3e0278ccfe71e5236e478c4fe79fce0ff41fd8dd69fcf3cfc20a8dc49fcb15fc1f583e7004a18ec2924fe38a6a15b27f0c1b301b93f7e31b84cf0cd53f760b4849c9b73100c1fd8db89fb716642dd4f9f89d603447cf4d7381220fb26a0cd731af210546a04fd99fb23ca42098dd69fb3104420b8db89e4b374c7a984151e493f5e26e81e91fa613dc7eac71d0ecb1d9c3b24fd383d20e3a7e8c1f101de02447e7c03b1f4200aa7e6c63102d60c7a7e5c3810c823f262cf869a9f8f139426984fe9f8b00fc1d34fc38bba041c1474fbf8a8a01141d746c78f421b1a769cfbf1da509c606982709f8318e434d4ee3834e02d23a5c6b30cc91b563a587af0da9369e6d38ee3081e3b627dfcee307ea3b627ddc0351f753ef6056818d032e07527dcc32903a93b1e7638fb91dc5039e0ce80e701593eee07480b09f73101c76c46c18d821e4c2f74fb78c1e050c16d4fb582b605540ea4fb38c1e050c2404fb1807a0e9a3cdc6d90ece1e6a7d7c63709513eb604780ac810b08046a34083810a00440414fab89ca140a002c39b00093ea62a682c900a6086a7d3cf9b02ba04a27cdcfa103aa055c09440058b06026c1f54003800a000c7cd4fa5811e097c11f4fa38252008c7d080eb01593e8607c80f703a93e5623d86108dcb3e543724f9f8b5e10aa706c4eb0b5e10ba337ce0d048e3912336c66d0cfe19ba7cec05500553dd610182af1ee93e6e2e5827c8dd313ac21546c38d861ba2399c75b0e653e6633e85bb0f5a1cb63d787808d7b1af43964f978e5a3e563cf87729f2715e42bb8e0c8ddb1e7c3764f91827207523a3c6c10e8d1dd62a083ac8d7f1afc3ba472f8d7e1cba7c7ce2d056239027c6c79f0dc93e2e0f184dd087e018427b80e11f131d8c367c7890d9d050609e814100553e1e09f813b005504ce09a813300553e1631b817309513e0e2c780a508313e0602b821a9eff1c3c3d787a29efb0de41c64f7b854e03ec1474f798142035a7bbcf7705f60b8c17b8b129eef3ddc60682e516593dde17482ff16190b9e7bb82e706020ba450742e79eee30341738a289eef0bec17182f914293dd607d85d3051d3dc60dd81c303513dbe0f5813702c53db60b7817307d939460ff80210a2a0872714c1bd038a06a214bc2971ede3dc472842979eda0a7414b8e289ee71a1c33f8171066d3dc614c8e1c9edf38ac7b6ce3f0536386a7b5cc81087e265a7b4c43d0866319a7b3c04f00a607527b2c1e90715) (ReplayFast.packedGroup 6 0x1414315c1ef09a613f2314c7130f5114165f18c070b120cf444b88931526130c85287170e361e4c3c386570caa19e431586290a0a16d2858ca0b215f01e47ff50ad8b2e2fca855c47717ed42a61d884288b7b0ec42168691090516de2de86750b6d429e0ee84f6a14b076c851509b867a077425f909aa1471abc7be50a183ea3eaa820c6d10e393e2e8208f8b17c62ddc1b58bdb067a226444a908118021ac40f48f7d0e3a1b445f6824f045a08bc5e88385214225e413b80a5087e169406e908f017202f4258826917e62ff427586e90c6e3e1481085c307be114c2b58524a14309ac13a424f83d21ac47be87170de209341278417081e423a13ac1ed17c62ddc5f681e90d623df438d87870e2e1bc444c8895180a09bc21e858d070a423c12985b90962027c2c9859717fa2fcc2738f8502e63ff413a8455204e01d41f0802aa13f13a42268f84a1031354840509d9efa094c379871a9f172a4c8438c01097e3e2a84cc6b11ef93fae7f581869f172a4c8438c011f1625e40ee833d087e426a7c5cbed1f162a4c8438c012132077419e909b97c6423e358908f1ef9426603c81f1086210f45f98c05018e168c7fe86e90122425e01d80b4a11f3f5427b4f8b9526421c60084bf16122a4c8438c011416423c7c58978a12b1b3c06f4f8b81463e2c3588be2a1271e1c2dd508fa10e30045f68a93097e423c5058b0917c60c541818e38a123024405a508f9416421c6008b09095e0cf48338be30d620c0c3d95067886210f45f98c05018e168c2168be30762419c8185087a10e07cc28084d12081422e38f878ca10f422c843508d801e1c8a845c4af09f542260fa8500a10f282c8208b0917c60c5418184d11c7142160fa84fea10741e427c508183de140236cc6d90e3941fe813807ea0fb165c2dd507b89ee41e63b2878aa0ef167412e47478e8e1c9a83ac62d093541be0e58162a0bf195482dc7930ebd41460f98faaa0830ddc8208119141541061bb8be31fb241646008c07097a0cf435281e116120c0c1c587170f261c743b284f7067a38e40d384cd1b062ff4316906ea06b05cc5fe50338d761d72813c0470092075280dc123202f044401546d381ba16e4369878ca00b168c2164fe5806a02b47eec01b00f51576299905e8a0b14ac2f6855d0efe14127ecc3151faf04641bb4fd18b46170a7dec3b109053e9605e80de9f471a8c7bcc4c109e93d9608385dd05213c961cd8fd09b7307fc81a4a158406409a508c03b1f4520ae01d8fbc8fa30e0c80d427589d609d23dac1ff20b51ece1bc8fd68f633f6479247af83b23de227fc4e509fd1eb627390508803100c20046358c6a28423d3c7d120651e960ff90408f430dfc80b479f905628523ccc37920091e2626f8fdc8eeb0e4c3ba476787ea36e2073c03501cd1d6e1cd8fe48eb308047d2438f86f20e3a12dc37f04b508c60fd823089ef137427b43af87260eba160c37d0581082e0fc820a841307e4104425d86fe097213fc1fd04fd1c861bc8f6487170de41c5438986f20e221c3c379070d11261ca844887570e4c1d543ad87260eb2223c395088d127626f849c883f138c20f471f8e421c7a369c7210da506de3b381b68dbb1d9c36e47378ece1cda39fc7670e7d1c4e3b387588da31d9c36846d98ece1b62365c7130d951d263ad87488f0f1e243c3473d8f121cf237cc7890df11bce3c486f28e071e64381474d8f321d323c9c7a70f491d563d387548e6b1e9c39a47118f4e1c42380c7a70e011bc63d386f08edb1ebc3b646bb8f5e1aea39cc7af0e711c3e3d7870e8e0b1ebc382477f8efe1e4a3a9c77f0ea51d463d087508dc71e7c371400f8f3e003a3a1c79f0e8519f63d8867c8ee31ed433e476f8f6619f23b6c7ad0cf914163b785048ed71db428246e38ed61412370c7710a0906de37181b68d771b840db400f8d76003a18fc37b063d0c861bd83208937137c24d447389c211ca23bc4e108ed11d627084748843138c210444b872a112a27ac4dd09e913ce26e84f2a0bb080482e505583d24152826c38120993ebe2738fae8a0713942814c0d89ca3032812c68b2049408e0ff9022a01b13a4806501f8402407a7e4c3811f913fde2ab8ff69fa71ac47e94ff187363fc27f9c39b1fe51c962ee87249ae70e6c6b9505983de3f1a7e6c37b1f993f9e1cd8fe69f7f0e4c7df4fc5872e3f127d8c3971f613e162678f8484d30e14134442f89d610ba11dc201047508fe100823e847b080411e43a7872e0e9a252c4e709490fbe1cd83ee87d30e6c1f443e787360f9a7bdc2031ef510a62758428884f13ac213442d89d610b216cc38305b10b761c182dc85bf0e0c16f433b87020cea19ac38106690cce1c08332843707fc10d421783fe085a10ec1ff043909061008240851b080c146428f84060a3a22bc39d08ad08560ff821487870e641e1448589d21212241c4e909051206274848085af0e0c16b42db87060b6a149c20305250a4610182908487080412143c587320f121e0c39907810ef61cc83bc877f0e641df43eb87360faa1f6c39b07d911f6274847c88ff13a423f44ad89ce12b2254c4e70951129e27384a68957139c2554f6d87363db227ec4e509f913ee27284fa8a031394280502d87324162808c2012021148e291902c9f6713a47d94fc384063f0a7dbc3831f6d3ea60ff8fa8a0e7)) (q (ReplayFast.packedGroup 6 0x40d42578a9303b609d489a912d02ca059c80a8bdaa0cf12bc5f18a9317da43ec833512fa06a1cdc21e90eea1571b5c38c838ea06b12bc5498be303b609d4603835d0d4a42cc38e86dd206a3014855809f226a440c0b2816917b62ff43218339225a1314600512d811e341c39b843117e609ac07185a3047e448e2c186e8a23f154c1e150ab95262f8c1ae90aaa16307d428150679a0e1cdc2188bf320ce42c2855c27516ee163c7e3503595262f8c0ed8c070d4a0d742578737087a162460090f50c5a40d2683d0ab223e25e48918c050d66341c27d8c00a2471cdc2218c010d6a13ea88fd0ab12f21cdc21f90ef89a23002855c97917c62a4c13a8c0706ba42ac05184c3016636ca867c6b709f542ae6838c0115262f8c0ed90b30e3a1b741ae84af0146061c0b49035898a2ff27e3c0a71b69341e21f873694173e041eb4737a15609d47e3908118021cdc60286b31416433c73c4a0ba156068c5054737a1563f1c8408c010e6e282c07180ab01522f8c5bb81ed04ea226444a90351a0e0d045ed838102e23f2407d802b21de12c45fe84e71f0a44b40ea50ef8d62349c3d981d5026a3e1c3cf4d078e6e42ac5058b770b1a2f8c7e39081180207a407482751a0e43ac84c8bed09621c6c5fe87871f0a16dc230855b07b140d639b90ab14162ddc2c68be31f8e420460086b103d2038c04f84af099e13dc5fe875f0ec61cd43c384190b720f6c1ee85930dd22fca7e3cbe316ee09d4603835b211d282e5f190ab141642046008b770e6e07b413a8fc720262f6c1a0903521d53f1e8778a0b8e6e42ac0f68c071416300488f8fc71809447e6038be316ee0d6c13a913c94172f8c5bb90ab03d2282a877c4d7215742ac549873716ee43bc075911f220a300288fc1dd225e2f8a877cb771526029c13a90ef1b5d445e0fa9104a1df0d645f150ab9526301c13a8b7706ca423e2c78f049f0730045e8c1f509f91cde4bc8b7722821cdc8408c0103ce2f8c5e8817302e22ff45ed84b10682423a5e8cf83180a1cdc3598bd122824204600911f1cf13e0e39b8be31f062ddc13a90ab06822f6c31c8339011e00ec05850ad8e9a1d82855c97922821cdc8408c0103ce445c7c1809f17c61ac45bb858d215a09d46839099211e43bc38c871b096206d405e874d0f0e2ff45f985b91f0a16bc216867b088a11341d490aaa22f450439b908118022f8c3588bd11f06027c4bc81e7222e09ca88ec3b50859433e258911c97a32f445f14f838e6e2ddc13a8be317a23e0c6d7834117b618e413b90c98d6619aa7c1c979014a2dda5e8d1410e6e420460086b112f2079c5bb8275095e133c84784f706821d8c0528bdb0d9e448c0b88639067203745e88235046602f41f68f9f17e51cde8a08b7712f209d46038be303ca0d6c8648c0103de1cdc28086b7227a301239bcc0717c625e40f28b7706b61a948a1809f219602f45f990cf17a23e7c1ed8f7d0e3a1cdc2578f82a2872ddc6038be306b625e413a80a51b5d45065bb897904ea2a4c0508be306b202cc6d7513f8dba060a89ec58b1e0944ee3aa875ea27307bc7e3c6b71f8d44de389849ca26b3df40c391338dba1c72898c0bd01b91b4e2cb80bd0da5175e2eb8610a25f12fc1ac908e9fdf02ac7f7512d9f0e3f0a895c16d02de00aa81ac275095e12c481a512983aa0b3c134472d8e5a107a893c7550e7544963c085b8a247079c13a80bb01ba1b3436786f50ec613dc33a86a304b6301c116822f17b644860b89014a23f09d425e84b1180e44767ef8bfca2371a04344866aa2331a941ad90eea15b02e406890ad0da5445e3598b7704ea2f44867834117b618e43354a0b8d62282a88ac6070d35444e1ee91118b3a107a887c63d066e44362eb869aa217167412d4a0b86b60e348478a0b22131c743b284f897ef190419c4a0b84ea12bc7b89109096606e40f58bfd141612245fb844d09521a24240510984ea12bc2599035a06a06a2883c637098e19aa882c6b509fd440e0b38343030d42ce1ae90b2a1ab0d4486a51018176037287fc69104d143f62608fdb8d4613da3d0c7630f0e1b3c3ae86f5017616647ed87a10446037a87dc35916ed434e1ae90d2a1f31adc2804f9189d23e4287bc6a521eb3df4879c65521e31e4c38b50ef83ca029486550ed822a042401550818d6a4202875c1e9211d43a684185b8a1cf13e48358150836706cc86550e59f1213e2871c6f50d99438631883dd0939437e1c590dd8db2054286dcf8705b9434e0ed84c121a5436632184aca1af113425650d582ce130482750d38886423a868c13705b5433e05d90caa19b00ec05750cb9efa410406e5087a11616e236fc6df0f553e2e0b58631064109d613a90870d663e2a862c5f10cc9421e8438c01067a301c5f181e9218a432625e908ea18f05ac24e50c5980e421c6008275067a225421f84bd08622fb44bc8bf320ce13ac2d180c714160dc421686e900f20e041da8f24a18704dc16e50c18a9a42fe0258218a17b1a8c25e858f20be13da7f0cfe1030d42ee0d58320a10b1adc84250b98b4a170a85bc54d043142d60978150a1671a947be508784ea1adc843509b82e612aa584c5570785225e0f784fc8d730714077450582d212ec316849c84eb3e2c602833d0a0a300421e86b921362a4c13a8276912712bc27e4505961230147c5869d0d6a) (ReplayFast.packedGroup 6 0x34cc2338d16a3eb139c27591f38136160c1f74c6b98d6320a8f8c43d147947be3bf85e8a3db1e5c3114a4ba1e21942392c4e909ce1c92523c32306dd26fe4df91ed148e130452551ed896a12ec528510b817e442a8f3c5f90cc934ae8f38d2aa28702fc2ce9142a11b010484651eb834602ca695d1eb09ca13a427591ed191a10cc69551eda3d610f469551eb89ca13a42758c9b191e10c46955165a1260e3a83cd0790b75405e3189165202d47a63578388a3cf1a5c34285c2a127424c38d445781fa115a8f2c77f0eed2fd62458bf4a3c704945c74725873a1c9289ac04d077d06ce261844101460764350835d036644d23cac64302fa0ce2394c35d06a2285a001c5330f1e1e5437e872900060e8287ac6a50c5a43d28b1c48d097a187c4e584f49613015c5844fc986d23f224dfc9bf22c627027e0c6b31f8126a6296861b0442159a35cc1b90d7126964d289a8a3c315348e551df84be08628eec54b0781476e28c82408e930c8c80846ff8e921bfa8ecc6910b85475e31b84a4a3ab17a42c48562a3a718542b151d1847e144410c51cf8b060fb28e6c54100860eb28e5c2c3043543e62a190f8a3930b0c14751c78d121a048e2c5f70ccd470e04c809b067112163078484a3830ef41e2804d07b1112e0ed913484ff03d42e6844a8017002c13f51bf868a2daa3cec71f0f3946f63ce871f071d46ee355838e99b70d745c846c38d861caa669ccd319da101c66d51b9802a008c05851b7803602c267bc03519ed46d600a918b804602ba65bc6990d0e32dc8c551b38a8246c62d98564a35f01948d6c6c90ac946ae2a085648d8f00c41d086c700c91b8639986e08d831b0439851a985ea0c1c5bd4cf987020e0c1c2823d19f208ea8d3c5190bf946962c1809b048533ee2bc86e2996f33ec65b4cfd80220e9a4d6ca490962293a4d2c48b091a26924d4c9a9128e12244d64c6789c602fc0db493992720bbc49d49919322319c21a899499f70e0c1c2901899f3144400d821c996f32dc67d8cf9081633f267bc07d19eb006c0574cb788ce33d467c840907e232dc67b91a38076068c84851a1a26606128cfc04d078546761a88b84a3170e148c5519b879a466601c83a6a32f04941ba519587020e148c75193973e0bb45c1519195162a241a28a94a31f023c11d518d8b9a03d4224518b8b8609ba8c4c04b0429459e2459166a30f0d5c3cc518586f618bc3b647058e0a1c52886c6af2197079486545db8bb644328c1c62f0ca9460605181d9030d45fe35b9088a2fb17c42fa900ea22313d44e586249f3b02fc888410183aa04047ce517b82fa190c2544c018d4630028bcc0c1018600aa8bbc16f02da45d6039806d005545ce820838ea2e3059c317831ea2df183416f516d8d4612cc27b516b89620f742188f3aa263079c21c9130a2d3181409882c0a2cf04bc3008472a2cb1c4433e50019f0e00ac14182da9f9f023c1008fce995332a48008bc498d7321c21b8c6a9fd707740b484b51ec73fac27a4ee985ea04b430182c0995340042c78ca89dcf3ba477386191ec53ba630a861b1dd12f5e5188bd718e141f62b0907c8caf162c32b448582861212873c1e321cd458e25989c498eb078c0a84a2fa2c631d42468a2ea2c7121c2448a34a16b078c85a51618c02187a78ec9ff08023c7420a8f448203041408081d4a2bf3d046ef83fd1e5d45762c68589179d2b4e25e84bf09622b4a8adc9f90b1227d252ac58d14a94566226847ca2af0aac8685155a2aa26b421889a2a2ab10fc21a8c94a2a71a9431684b721e945461c0817103a9447606785a32239453e0b88338a24708fc2d39122a29b453465389af0872325a8a6d14d088610ec64a514d935a10dc4d1514b8b5e03442164bed82622fb28a4c341045e3e2a8a3c295202a0a5a8a2c3210ddf1c4438b42518b320d0411782510dde1bcc37a871b04b606bc85151439fda096a890c36b224142660f49098a18f18c48635141845e0d0412886ef0de61bd438d825b0cea3df289ec999087231aa4c8c431087e2642892c1711f9115d63b691248ae715cc28385749fc3076436886dd1fc144be7c480dc8da71ab40f386d2a25b043408e802aa21f00d405650fb889a120287cc041041543be3168654a1bb12f42618ad6a06b1cf43b1501784f63f3280ac0fb051938a60a18482980f04e42414c0189ea416c3294bf3873a0e6c25341b5836a037a5f6c605057d2f8e00e812896ef05dc0ea4a938956071437449798dbe061a44cc62d0f1218a432a489582723ef239bc44d1f6509d65498b7717c609d444c889512f21cdc5f980c70b4610b45f683b5180202a405590169803031c0f68ffd1ee206a401b81c702de283a39bca930e6e2ddc5f18bfd08623002602ce290352301c07749798e6e2a4c5bb8be317fa300421f8978941f13ac21681d5076a283a5fec1ef21f12f8e6028b7715262f8c4bc81ed17fa10f439b4c07806e01bc8954bfd89fa30025f1cb7715261cdc221889718012dde5498b77202a2f8a5bbca9316ee2f8e26b8c0696ef2ddc5f18a93095e1a942c79035180207a487a862d099a2ff2833d0dd071d40d62698a92a02b2f8c1ad8b769f070e048874d07806e409c0154bdba04e01ea549cd0717b63e0c5ed8be3152609d425f90fb1c952f6e81a90ef17c62a4c87d9067013e2f8c358912f180a))) (q (q (ReplayFast.packedGroup 6 0xe742ee85248fab1f4c3ea852490cf2194433852490c3217c4308524a63b065405a531b85de4a1a339c14109051896227900c8c4318943398620a633113c23e5317889e3eca893c1f30a0513ce35184bd09e51b7e09c90fa8ca7024c11f462da1c2449c88941858c5a05a432986df03094c5609790dea62710c45165311886230e2949c30725254c3e987830705f6278a987c9e906022daa986c35d15014c2e5d484311745300634f84bd091a078c600867722c5133e267909aa02f180c26f9016a6131aa427c5307814629e2982c2811f6d4c0e0a182dea603057c1ec501786fa405a827d04f09ed4bfe3548b58a5fb12245a352fb809a10a297cc1b909514aee95d8c80a5ef07b492046d58daa054297ac4c106ba4a32334c4d70cd14bce1408fc8a5e30a047e492ef83860b7a976cc970862329a975c60108e94ba635684f8a5cf131c25542c18e120b02878c79921e243ba364c0430d9246aa972c32f03a94b8e2468c408bf70e8c2fd853aa5c3040c0ea479b891a1aa40a8879b0c3d4b7e0a182dca5bb007403e4f8986d619aa06ccf8901b14b6e0dd8482a54f4a9c5de52d982064af296bc1db06ba1e628e2c7550e2d25e621b8af2831705a44bc90ee831306240d5818a835b1a2c34191c482a7116c7d9414f82a606b40a7505b8362061232bc4c121fa416c32b52d5a58a015c2d79248993b329c529848919394b4e35590dea53b0fc494e52d18612289a967c05304352c464ed8b2b05da2c4286fc1e121bd462e046918aa59b3d9416f52cb88123652624cc5708623122964c48918e54b1e0be833aa58b015c10c52a380a64a8a961c48d128908262a182090dcb1b942b247058d56078438249a1934210c44d552c183c24afe1c5879d0c454a26345868325114af61928290a577123464352b983c6123409686a920d94ade36b814c9fd712347f552b588b611f2959c69f0bce187a958c48d17894abe009801b01014ab6025804905bd4aae35481e3091a13e2954c01119e94a5e94b8b8305c62e7a4f7c9f3090e27ba953c48d09162ee25dec9f7178e12245de52a580224a7a8c5c19301591cce01d918a8dcf1b9c3998fbea5470b2410d52a18806107a945c1e925154a7e046819301694a767f38e72a5372eb41838b928e0b3ba4382838aa5330bbc4f2529383c24a4a94bc2e905f62dea836d06d09f14a562c48ba0a52712349455291834e02ca947cfa102514a3682a8fd50e414a2e35891090e411b263648064a5131344332518b8342462c0944d2b9a5613e2943c6030c454a161e5804d23b94a0e21c8bb2a503272c27c4b91a5020d5c19f8b90a5032e141a58ba0a4ff101c2078d86a4fb395c20a8d8ca4f7023c058527995ea163c5ad52778b96157293ac04d078149ce597836514bd49c657c8a5906ba2ba2937c01b047d1ea635287a8a36314a48d846578d42195a369c43b0da549b61859156838f040c0e347f583ba1fd27e0c3811f8126a62a189a8a36714a48d94c6786fe319a889c0bf222543860b590e0a4d70d6485250f9844643e28b8c35122e142ce0ed90b2a1fb077487e526983e63fa2390c6b10e41499e06390049f0b139c7c25265a4ca499c4638343103d499e1a2835d1011499645888e306a2202a931c203040249861b8925f86ee49760b8833aa4b700f484852598a660e82602c1ed180938a63078e28a4af151c2a4869aa3bf15348ef519b8a6e466a7d8c5371f61494e2669252a4ab180c15f503589922ff2210c4f7206a1082929c44d24a305cc254524f8d221a2c2ef9048a49b01541df524b8af60fba924c54f0781491e02881d4a48b07b406181d4838f07240e392438bb60a42920c4eb018e075291fc1e102991fd625a84f48fe71fcc3fa8524a457121c9154915922a1224492523d83d2078452742a184f60a8291dc5a70a491ece35887b2a473162c35085b8a46f02f421d8597084148d604c84a107d948ce0478240a4631a0c3458664a26f07c43d6917516ef139c5bb47a9896e18b487791530f5206ac89b522f83ba06128b6c1e7087245b2881c1db220548b617782ed149d48ae3549160a4531da438f8fd2a44f34d42078d26a31b11c48c65225886e2e8a911c5d30bf948860d08fac9fd71aa47f5521f85660c5290ec433167d480627484eb2401486e0d090cca4330b0c147801d2395485e161830ea40713a42759202a42b023c11f5213834248125fac0e900f528165028bf5140d2816243848d140948460749044a41f139c2758ff299f707ec2948cfaa41b023c05a520b85f233a60a686d9071532962588ca48b0f33c42c3841719d1161e233841519a9158e2c38562a41303ec09442098a8601041118208a40f057c03d520585620dda901c5430a824806662902d19ad47fe0f486b1071e3f5482a4c999932122452451fd957612d464150e5887202f40f390e501bd47ee01b815f2053012c040445789d2139c22b500381f60a4269cc5d301f60abc1484d37802a40a2648c48d192134ce3548d3189ea34ae4e586229a4706941bb4d17825e078c24486a320da13d2660ccc11a4634dc69583fb1a2d34be02690029a571184697846b1a7234dc6608d231a561a3434284e509ce34c42338d330cca125c3248ca5090e32828fbc4e509ce09d42438bfa9983139c27591f71fe633028fcc4690ccd47de69b8417082a) (ReplayFast.packedGroup 6 0x12344e8505584ce09ba3c6cb2116722cc4575843327821e2c3c687650e3e41549358b37210229829ebce15044637a29eacd531aa20fc46a653d39cf6088c6fb4a1385de284a9e8cd930b663632995c13302c54b8610192e0970f2e1c5554c1786f2321c60b8c6918f64cac61553878bee14ea54dca9b154e2e4c1a68c1ca45b48b49c35193a32627a283cc6ad20f14f3e21e8c3ca1273da435790932149308637a910a970f30841a68b9a95372a6c1ac8343170d2a6e53c834115354f36355816708954d5e345868306d24d5a605c2f518154a668c9929913ed4f2e76f93c99b560fdc76a50e98d5a43a29c9c1e1060e4f0a9c3d393270d3ab66eb8f05048a3ab2310c6ab0c420e3a9e3c68321412e365c68a8306822a829dec017004a02d294dd29b18814c4e6208c3d1726287461f86a903c643a621e858d21d14a063419356a2073da46404a97a45a2a5c38e87650dba440c358903121d64a042469312a2072adc8818c28a5374ef450e4a97a45a2a5c3558f7ca2c34a6c4f549b983c2076c4dc489f913e45829e2c169096a48ba474c41d11d14f0e357838ea747313c2458a24913f4e8c183889ea7831abc2dc466986da1a2c3418668828b0b640a25109a2123f4a9dfc6ad21d14ef62468c3ca77707a49dac6b109f23f5484c4a9fa76a2a7c1a08a80a7731abc2da53b78d5e16d484590a2971b0d641a18b8ca76b0d641a18b8aa7432f4c1178c28983706ec0e580ee952f48b49d082e1152e3f245c790992146329a54bca97183642641ac919313ed4e861c3838f0d5e4e828a4cc2918f245245e953b3975212344f553a195b60d645e5539f87320e5c1e8522da72607840ed89c0986330c41a2835d153d30c661a834315b12a5e54b82ed13852b160f081db13852a8e38986dd18622b1455190e115a130c66188186983748b460d528189ee10f49765161a73e1ffa78ec1f30d063eaa64ec6a9090e4a04915498f929e263a121c6990d2e15f41218c9d012607524ffc4cb0cc910064ff8f1d0802105c2098f209ef310e461c46218f3a18827a7c79d256525d61ee8dc48417263c1b18974808b01141054ce98d3e12347bc4983891633a24a7c94f12a20d444c1414d860212340a6434b86920d2c558470b8d564e8237cc6f90e15253e1a2835d129d324e21a8c929dc31e748b04edd9dba18547704f4b9db23d3c30b8f4aa76307a427c51118bc212bc88852e1a5c200aa06cc0d909ed34ae3548601090e34aa9b6c19d03ed4b6e2638664926f24dc96d898d060224ea96dc2f905f6251a49bc27512ea0c1c49b498185024db419b497da5b63eaa03ec03500f924e64c08939060e0bd44be4981931a251c176898092f725ec1ab835d129925ee4aa835512f54ebe0dc8500a75b0eec02c53ab8dba06229d4c1db06aa4afa4d2c14713494e9e1da8058a18b1a2c34190c4889f1a4423e91a9089d4e96478843111d14c4e9898a30a747227c17787e0a7431a7c62d539f91c20bb445652bd8d321a5c34882df03aa4af4970c6990d2e03fc97053918d5e0e2a64ec0972721326e64d8c9ca73b123447750dd8d560e2a652caab18420d4462d4c9da1ba32aa64dd0dd1949290e64e8c9b1486293264dc48d0916326a521c48714854e6e2a783c4a733031c21453978d521aac62b4ac188662b0295fc6ab257d4e560618058a5831aac9604c178c02180c60b539383d207740f189b6a72315f4121538f9c5228ba9c6c54f07794e2e061813f00b12f5e62f8aad06a2308a517ca2f17ad19ce8d48672a7130cfc1aa835715494e1e51281d7155533a60978ce8a70b23e4478848711d54e0e243843118c53126624843d0866311a618c16902ce30c29c0c5f5246123262bd83ea901f2324407835511114cae355932aa6ff023404581d492bb10fc218895ca6fb00f40564fb98d321a5c9ac86531f714dee02883c0a6f315f411f5377812e07529bacc87090e31ca9b9c10b00554dc624392f4a6df063405a4fc985023f249b6c1c305b54dae008801b01694da62c78f5ca6234c4461e536791b210c446645dd8286177416f42878b3e08f411f8369012e0a1a9b2c1c506754d8e34f848d097a13d29b0c307091a12fc946535f89a645fa26ac4d522fd4d7600d83c0889f113c824535b82560b7a9acc57d04791d3e3a7871c9e7f10cc1ee8f3e88a7133422952b7825a4ada44fc7e905ea227a9abc5f90ccd4d562d485ad0d220e742ee900f03fe0b7a9a9c2852675215642a88530a494d468908ae6a69f081c8b4534d867e2b9a9a5d1130e7e1c729a4c5470add4d1e0ed835507154d160f3843909f14cae27190e10c624caa9a1c2f904e919a62fc866896df10c45b753418862444a99ed33d14e20d0c5b4533f8d321a2c34b8691209236e4100820326694cf61aa833f14e94cee16d82d9027e08620a6c6a30982053299cc68b0d220a2c99ad33505bd0a1e2cf868b066e0ce41018287047e009c824533783863eba835d06b09e94cd60e1833aa66700ec09453318bf24a22997c1ff04060b6282dc57d242905360eb84f50ec21d7c36b86db20b60532996c68b0d060db4333532b8eaa19f2994c5470ad948ee2d5923aa64f2a0c1ae8bcca64b006401380b4a6470d8c53b445388a64942674c1e106aa33a2990c2b10ccd4c7e08f8274a3530e741cc847ca32746a48c945dd8406)) (q (ReplayFast.packedGroup 6 0x183c96f4c098aae4b125dec36b224904061cc81008f1b1a7c8b14145870a44a2043c11f264205140438691255e501c3c680390102012c02687d10ce61e7c9988e368f1b021c0a292af0f1a27bc4648dcc93df16bc2d1826e8f4f41e49744547a7ee0a1e14382f3060a3022143cc1305d631020a2c087028a0f341cb932100de01e434882870f3e4cbc2ae82d9050a151c2fd90488a8f09bc2fd9414850f1e340a2808726421a0c850807907920f3434586830d22151c2d185a50bf617e43328459099611f4a0682871da606b49e593a10d2f103c1fa8da28a8f0f241e6868b0d061a4413793ed0b5e17e43328459099611f4a068ed314864f440d6cbbd254e27ba0a2c6912642021c03c8ecb0f3e4cbc3d3806f0d321a5c78c8547207e021c99080791d961e7c03787a71e320f2c714878d00ea1a44997900101821a6434b81ad1b9a0264076903d028a075278cc691270e3c6496f8fb71f66050c477828526a940fe994903f0b4a4d4a78cc691265e0f3c9c3854f238216bc9a9923a9d974c843c68da49b9b3c643b3cdcd080e1d9a6d2cecb1b4a101c2078da09b4b369420a8ec49d973b7c76584091b55505e35484f4a7a34e8471e85b327a15056348879f0f4e4cbc16c8285201d051634c86970d220aac7d08144a827104c2028da4922b005400e80808ffb244448a87fc9223504c3fc848b1221504e24684870fe550466c28e4ea7434e8473e5331a66228baa07c5250faa218424488589b6f10f421989028ecf1d9c2078db6a817361c1248e089b0b502c6c2540d8af60f9a9e8d3d11e43092470a4dcd9b9a0fdc2048f209b9b37041f88dcca817092c1238d7e9b0b4f9c6c254098b66393259ccb39087a2cda2eec5dd1f65501e00b801f010150160269248a8072d545a2848b13b150066e88f3907fa3c8a001c53300054b562458c94a43b054436c8386a3cf012c4774fc9838612a2251c099094605fa4bcc97915e9000e00185ee96832d0421e921c8f1b03a4043c0870f1a306c990901d21621a442df85a50b42479c7e482dd0f3e2a8c8b0d3d91c6d3f2634892d50aa238a47e48a2f26b238dc8b093cda79a3a2a8f3d1e70f1a16fc23383d8a7ff2bcc4e3848d15ed4fc69f88e3ca6431a2c34182b526414ff61828a4ea7f74f546fe4d5783ea3ff260bcc171aad4fe60f1907a8aa3154410b53a3a746316283dc6ad20f616e29fbcb2116760bbc58753f596422cec18389d0a5fb4bf44ee848713a94bf624692fca4ef49dc9e153f3a0622d528f3c68b0d06479a912cbab244a2ea29ead38327aa4f5a9f4cb930f662ea2989cb210f662cda69ec40f1a794ae65748af705de2b9282acae9138e0c1c57b478da7d21e3404386911836415413793ed05ba16bc06280ef03ea07c498992b927de4f9295cd2b927e34e849f7c40f1b054ae657a8af315ca2bdc4e3897925714fb6131826ea7d738f49f58d5aa7d31e3482a93e91c794fae10f8dfea7d31a440439312a7cf09241258e06a7ab09246dc5383a70634ea9e6ce110492363a9d2cae90f662bca9d0cd8d0492383a5a0cb4108622d4a9c1c2491a8d25e64bc8aec970f103c1fa8dc68f1b021c82a8691170e1e326fecdfd1ab52e1e60d82a504de0b7c062931106252a7e54f8b86a6af29a4996c35915e94c965948a6706b22bca989cc1b04de0b74062879f262307c407750a3a4ee428a940cae925162bca93bd08b27813a3e5c68b9c9bf70c4c5514db99b26088c6be4c179d1e088c6fd444f8f9e20cc2448836810f113c0438db90bf2305a849c3f51aa1423673882231be937f66ff82231d2936e634586910d321a5c80483d89acb0c141798b7a9ab300c493b4d458cce119433540878bf2021c60bc6830d16119c3324087810e4ca41ec844e95472a8c6ac8d4504423522551caa3044a087c6fe4aa39bda088c71d4a978a6214b474a48ef8aa20862473ce7d0bef0fec735455d8aa2099c10c439180621572043c44f07461424341868b0bee199413785af1fce03ac82a80e3035a0da4919833d265a143c286844f0d321a5c34883d126d64e6c01d82b105563e8401592df1fd2021c3cf845d072235946b383f11ac50e467c78e051c7e38d470d8ded072200c492c81fb01ea4232334c5c90bdd17ce6a58e4d044637ba227c6990d161a5c3488669201209ac94085f306da4ef4992844f0bee2a5a227c6830d16199423392810cd2168c34586910d321a5c804826b0b4217cc1b6936b0432027c19e83690d061994257909327b64c449859249277a167c7f3905b0a76239c0f4903121321c74265844f27062a8a473d3a127ae4f522f9c5a30d161a0c33381ad0be64c4c01093db274a305c473843111dd008634c868b0d2e1a440108db8a62720b44178c16a5034214334509396762c8453093cd162d305e34586830cce06b454bc5f320911e3634592808cd309bc13385af2662027c34586830b261a442b985f90cd2199c332935726d60cf425784cb24922a5c9368c07182e1e348498f6996762cdc2438b328f1b15cc3c68f6927b52a5e25786690b261a4454b929b2625424e9ed9093270631aa9f2d3e11c654f8e579903115d14f866a9821f1bed1e3659c8aeb0b1a1e329efc313054a4c0a60bcc17187d4f762d38d7327314f6e9e98d52a12730f46418c81156e15848494c69886231a29eccb3b166e) (q (ReplayFast.packedGroup 6 0x489e0f39308a3ab04dc967476b95d625a403089ea8e8b183c9814731876233ba397d2272059158e9838968875f15fc24f83ec801b026c2c1823e801311c42a083930c2a17243a2800d00120ebc39886bd0e5e1dfc3b9876b0ac617a23a2c5c90a8214bc238861508921d143a186bf0f1e47529c4d04101b546961a190a4830f059c1a88186831712ec0c5513b8b460eec216449b83ba12d4a13913b0935464611d80cb23490d2e8c8938906962a6288ac5130a1615c2758c27b1d61438627491148527176c14947578876428a39ec0a70895107e1ee863102d6438424e8757035e1cf420f544984ca0862a23c47b078950ae04893c708554f062c693c081c300dca1540db81b606bc07045bb8d4e1c6438d87970f0e16ec3115445a3e229342198a3aa3e310c48f8544383860cdaa20c6a502d212ec225510d817a4432a1fc60905ba0b7c1428314893b13dc89d849ca28b0d0c852816722894dde10f82230c453cae10b82150a2249ba6f3c23b01264dda6ecc3051fa5370e7958de71b86101c6ec50ab854e0c520a7c14f1e6b07848554dc1881a102c6e0427d81ea09f2795cf2b081210547ad4f2b9e6a103c7954f339e66102420a8f569e673ccc2078f26a5331a448f382dc8663101c1985193a532464a968d1a90902075407e91789feb102420a8e7c9e8f3fd420784071b753d0618292d09e73294c1818c5c9ba33d5c1fb8f46970f3d045c38f39080637427a0cf4d1bbe0fdc7a0543d8606295a8aed15d1796163c656543b8a2214242b6540b8a2a14342b653538a2e143c2b6522b84024d4a913cfb31f013e5e7148c091b4534d61c286b70b4a1a6a141c28305ad349e29b854b078e15c236cd40b1cbd12661c08383054e0a32198c39f0f6210242028de283f707840f28942838f123438c87970e9a1b5c18381e909321aa47b6812f279648ac36c8c750a56010c7cb4089826e0e0c3078da30d360b7c1858331038d003e0fd8089001d348621e8bb0997f32fc693920f1a420fd469a4c63883a11c46314cbfa44e32fa7eac43d284d126624c8fd5278516b61c285ad0d353d8e0ee8f62a8670ab47db54318a960ef20bdc4c9112d05de0bd8176a75f00d4a18479d82fa190c19b461d8f3a1872975c3b1200946f63418681237912b60fa84c509f905de0bb802a87cb1134769915908fe1a2430581c3028214941f284aca1e707b47fe438ba1e60e2a8d1d13307151a3e3478524a1b31ad49754f1982fa436268cc6b5098e4ebc78c463b8c7618fc2924d158b461ba2677c0c70859181e2a486070a49339e12f8c08997332e467784670816339a685c04d079202023bbc7530eed32e6a198d151a32103c1fa8cb92346342aa1cc3b124cd3456a198d1508163462a1bc091016150d60d190cca867101c67747478e8e0e82a18c091005550be3a98730a85b022c04886e8a85703f401554298d6e3f4213ec5cd04f94ba6036901c80cb00bc03250ada5d242b423a54278d5a13da2c8c64b0a5e16427cec0bf1f3946969ac91a50dd1473e04d91cea843015ca10542583e613f2a11c36d0cd93d9e00b8025016108767b3821ca60f029498354218aae0f02a0fc60b0905176628885090ae117562ec85d50d353dfe2a6821a86433dfc190541d8ba2173c34d4ee183ca1aac770838ea83718e419d541983ca50561ad8f7ca7ef04440919056a7db07941a08f7ca0ef02fc83b5345871e1c6436b923e9f2f1c6438e874d0eca3db49a291ab1f2e1dd236cc3030db14f462cb843b0b71037e0f280dea79718042458622a5d7134427d51bd87623ef40e5842ca2e7079403080dfa2e6037a36cc06118ea1b647e94f6d825e122c97544998d5a126272cc6a905f646f49154a0f8762452a2ddc67b0b7512660f3844309f111e61838fd288ef16741bf84df0e321c7438a874d18ce1db424c847280d7168c35985c3018e499c1d9804d00d60e642d186e909d61acc2a5847708f11a3e01283ec88f300dc0408fb522ee14747b644778d1e11dc33281a50ccd11de29a8570876701ac06385a30dd2499c27581ed01de0ecc27585a308f21acc23b43b38d2a154c1d98f6d1ae607540348f8487671acc28485710b8501ae06392670732168c37484eb0d6613540f683b10766170c2b583cb078e09ac60480ef015202ac891912108ee11e403585190a3a18447c38a0e80d717fc1d48f6d1ae607547c2812b088a1754080806b0c220b3409b93eb27ca1ff4419c4071cb111e635986350d3618dc6b944778d1e068c0d0866a80d7208c4148827068220a4419883721321d3c23b406988f201541e1400180d60004034539797260c145d653878aa61a6a9aac11502120e1482b81d502de43b29a9c1ff04d14cc68088268a1ff43fc16f405180a20efa892c1e51ef93e762ce8f9d224a0972990d17301b94c6603f8047009a10b2886c43b22194b9e1238e4ca37f0f0c02886e896d32da48df8b78a5bf013403f52cd89ae19b2962c68b0cfe170a953c5690ad602da8e0c1431c523ecc60492cca2c717e43365143826e0c52894d10b1f3a449639f86faa10f450c84c50798d5e421c1c44a5d868a2972652ca5f165e0d4458a4add868a2b72618cc3119491c2e354870aa07f1a9c9cb4f198c6e4b9a769c607263113fe0f984fe9d9700c492c44538c76114a267c637099d189630386249b47) (ReplayFast.packedGroup 6 0x1f2c1e8892102be241421a882e89ff07bc1fc87ed124d07be3e3875707f21fa428f850d0a360e5c28a839d090e2074236811f04ea17f49df891f03de0d7c43341efa78a1b6c38b81ef09fe0bdc41f47f385ca4d3a3e3c75710260fe43f6891303ba0e743f48397023e2234236851f0a1a245c2fe93850d524efc4878169096a1f1c827835f10b51f1e1cb839907a2502c03c89210f8d1fb61ce87e9072e047c236851f0a1a07cc88285fc8eaf04641fc47218b2e1d5a1fcc7e910a21c8448988890fd2214439081ef0a361454286851f0fe600a41cb801907360e74409846d0252245c2fc82b5056e0c1c48c835d1d6a3adc1fc8ebc8e4321c43f6848b0e4223e23f6c7ed0e431c84a054889a1023462428c8510a3e143428d85150fe6123448b48718ff6122c4934851890e12243ff47f1920a242c3f8482f87320e7476684711dad1c868938720901f0d74a2047e98fd2068c74947c78f8e10e447f480d8ac23e62390c397073242c439047e9872e0e6c6e647c380f24e7a3e0d1a122491c8681583d089ff1c8496b9347124e24c434e84fe8eab1a941c4473b8dde45c22b7c1710665148e8af85231e36100c6dd452387f610546e3449785020b6416b868928850a8e9cf82a30a46355424b850d273e14542b844979d1220bc15ec2231bf10a8e6aa939f07320e7424288eb05460af424b830b03de1fb447c81e1025e1aac9a24497a73e38dc15ec82f0a1a14541cc839b044a39b47318e890ade39dc49088e885474e7c444851f00520e6c1ce8e6d1d020a8c451828f1c4609ec45a84971d0e0af439d8e4903de47fc3aa473b9c460a6c2348e8c857b0b8c15e87831ca237e2151d39f11120a8c0f782f7105d0a8e1ce83970546178423681ef095e1cec8ff8e490eab23c40d284d106ed0a8e1ce8e81073639b444482a303de0cfc39d849711691cee444835723fe203c47e908111e10a8e44481ef05461c0c39d87190f8642648f488f1216223d239dc399073a12144758ee111f11b360f086208a8b078418193c2808b1514022462d896218b2264c4d722d507be26481ef07320e6c9cc41ef83de239436688d509964efa366c6cd26ce233446c81ef11ca1e0c43884b107ba444c316873b0e7222cc3aa875d0f822034890822d22511f063c48671260d1b360f788e5222e13263c182730992234446c87c10fd2079c3c1887107360e7442880a52202438c366822f0e7222cc889946e91a323440f784d111c923463e081ef11ca4efc46a892111a2233446c843512e91fa6221843911ba132649088cc83df07bc2c7885083df132446e81ef0fd224849b347e983de236426488dd1e7e20343f48bf311aa23461cd892122d623323f4c1ef11b212f426488dd0f0621c43f488d1013e2484466911307ba1cec39a841891a307bc46c83970736500446888e09043079c89784f68fd33cfc40684cd11a913260f788d91e6e12bc26488210f0621c42cc900727f21fa2803cf3f0232203279bc1ef11b23cfc4068bf311aa12cc2648f5310430e641cd8437104113263c188710b321f040f3844320f507be79f880d09a63cfc40684c911aa12dc0f78399073614045fe868311ba109c2c48f37119a3d4c20e8f4491a3121c24688d128ee1fa279fc1811d2524861cc839b28d520869cc88cc902f205c49088208f071e0c749c027072e00641cd80b51b991e0ea3c826b10a2460c47288dd28da23341cd839d0f063c6446a858b07363cfa3c1c85111ca2374350859711660d3c2199239200e1e0c46a879317e612bc7495183a8f20e6c26788d510a251b4466826b11ba163479f490b891a242a476c48921cd22d61cd839d116a3c644764e938b16460a68cc51f0a1a0e5c1ce8d1908d9248649584b5124138967498e25053238e29dfc39b073a475a87ec597277d247686a90fc830b247445f83510309205e40b84bb0982247240bc81b0966205a0c3c0a3030d51e6013839700320e6c0588dcc9a3304942fe441f8962107a4bac7c1004e00641cd90811a32203405788d5014625d2264c4c917e551de1cc839d28eb04e423f54738da2036aa38c6b509fd502e1cb839928160f3aa36c5af28d951be78c88d4a8db0e641cd80d1085d51ae2d1842697e705cc5f950e3a262438c8854e0d81a23832a34c43d0b1241ea946c4bd2519519e0f59150a4ff0c241828a2aa4fb49fc93e546597d21234501546385020c52a30c5530c1e467a7b1c167097e0d340538f62a8bf0d148c1540581320fba972c5a3280930de1808b00829b0d8c0a645dd8c1e17725ebc2cf25c92b7615a83148e5f3e7c3974aa197ae2b74550835d186d2b761a18adca50725bc9418bc4a8bb101ca2dc3f51ca9469e28491a6a8b30fa46e64ed18e8a041c7d94e5d87f63b421f1c0cb07c52a5e54b8e5f0a523972a2bce890c2e3a32958d2b113e94d560f59354a8ab0e14064809903a9500e5338a6b091a26c297ed2fd2805514e0d093329e673ccc6f28f3328a6375298bc407262d514e79984071b7d4c5e1fa8f1e988f10d462343b787320edc98b8524a58710d459f49aba58626aaa28c48d13b5513e06380c107d508c671d86151c7d002e18c800b04610f8e1f186e88dab122c09786d51ed951362d1939aa897031c68a449b82d2126a984d02d07a14c1e0ee84b509ed4c0e2c6843d097e41ea5eac2f317a9))))) (q (q (q (ReplayFast.packedGroup 6 0x235c0f2881d0d9e1c6c3fa8929283622f41a0838705c20bac16b88a8903b080406e87c9813e4e823e2c7af01ae07fc10083b3083e169413480b903ce1f1435887c90f6613dc9f0876300b642523e4c26b0402009400b87c9015a4e8425f88048f9307fc10085a504d202e435887bd103a4e843e4809f0f9a0cf4865481d8a42143c28e851702321f523e4c2012742027c865834106a61f8c08b88848f8b0ecc20f826b0402035c3d7868f004a005c42693a1013e02b446591310d9e1d8c08c87e72556237a3d7c0d70766107c13587bb04023d9c9d040d78766107c13587c701ae1f24135868f08621f1206bc1ff04020ecc20f85a504d207143e38203087e217c46b80d70fea24a4a0d88bd124a1aac9f640d78766107c0ff85a5040209a405c843f0f8e1ebc46b81e510be1c74368881d0ff2018406b809f102d20761d9841f03fe09ac2d2820104d2071421f87c711ae217c1018025002e046440e80ad10320284a088925060a360c42dd20505621fdea0d836e8f5f107c1d9826b003e005c02d807b02320ecc0ff82010f8e235c0f2885f0b4a09a405c881d10321ebc367871b1efa1aac49247f58d4a50623f0c6b30b85143608f830e883f1f1c1d987e1083e1fd428682011ece4e8442f450d8f8e0ecc3f0841f0fea248c34789030b2e0cf428e802507d6235c42d885f05c214323fac33d0a3a1a3c01283eb03fe145c13b80c52456164c3fb80e9277a4f6c73e81a71fc648c43fa47f784024e84431884d21d607a485183ff082e37123f0c7c707661a3c3f089070862248a3f0c7c707661a3c6db441f80320ecc3e6851d0d1e00941f587c70a42143c0ff85170402005c13b80c524561a442c987e127b603a46e693a1074e0f2442b8863109a217c42480791cee1abca07841f22b221723f0c3b304ee0314915868b0d061f3428b8fe30cce39f43f088630fee423c496485b83fe4f9442d80e92336373242dce7b03fe38cc1108df690a3235c3f38489119d037e05e80de90874ee484591e8907f080c100925c9073503c724482f83c20c0c28d481d867a1f3440d884d10160d34458481b903620141a1884890370d041ac8808902f0804151481383ca4f0a3ffc20303fe08040e181c521fd1fee42688e3069e22c23fbc86311b60d0446047cd840608041998335038a1a2c91547c7876607fc10087c70f991f5e6dc8d3a8f9b1f5c3478f67040218ac86c87cd0fc21fdc9d08dd70f76028c40247f7886611043e247cd8f9a241c46d8863125a02f421a91188feb1f84431858f12591f862c6858910d11f5e06293c724551f1e2d28269037a140a3dec30322e51a3e06885af24550ece13783b30d1e1fd21d9c68f07661f1c43793bd1ece069c8bf887b21d60ecc9de81a71ece45fc43d80250a3a12f4258888110f201ac1f584ce8d1f00641d987c7108621bc290850f0a3a145c3de93bd1ece069c5fe887b03d210c443a944b00d61a3c44086c10b1e12f43f0886c8f7b1ef443d90b104d91ef64218201087e10c43de887310ea499c85783b10fae21dc24493cc8feb210c3f8c20127411fb610093cc8fd307a485143b384da1fa43e38e4f0402210ca08851d01d2391c2c6858f07ea21f44408e4507663f9a3f4c7c70402210c3f2d3bd28211f1e421886f06820d6c1a9886d11021f1c43547e18c5e43da3eec43d0fb312fc87547cb8d42162c32846c182fa1b023e3c20304020da482647c383ea224a2d4c5a904d1045600c81f1022a43b48bc80a901dd1e0e0ee84c1282d1dd626b94228edf1aa49434757866e0ccc2c092148e7b07a421b85970a350a8624482a08e1b097c1374707834602448664701990a2adc25d8c788db71ac406f46c184060804321833a8a47130432a451fa37a3f4228dc6af22c914562208433127d14362c69078873b1ac41ce44ff8e7e4d02271c6a309e912160b484b906b21cf2190c1ab064111b60f093c287f310c4316439da4524ec21cdc43721f90e6635a9088872f1aa43fa437d8a561b043ba42bf83c641b2151d3831ab50a86097923e83df0bf41848274830b078c9b14029860a4bd2013c5612795006600c8027072e0e6c1518fbb0a450066014839700320e641cd839d0fd207bc24291a908fe51dc340868903761404252846d030a04a42fc82b5102e227c71c41858fd2049468c81ef28ee0e641ce84850fd2147c0148397051e11b45de85e105ce06141cc839d03de11fc0dd87e923521a0428094770d220e6c0e5842f0fe21a24252812b0bfe12141be87ff115a247c13a88c503c605ac13d82bf0e1a1c1c633870110fe0a8419f878286fb06141cc839d03de11fc0dd87e923521a0428094770d220e6c0e5842f0fe2138c34484a5025617fc242848d0d521f843fb87dd0fca0df4318827b24aa1c1c38487010ede0a842ce833f0f061f620c2c399073a07bc23f81bb0fd246a43408501025651dc242851f0052143428d83970a2a00643fd892711560bd423685e11eea061449585f9025222445de88bf04f64954383870105420d1c43041858fd20e741cb81ef28ee0e6423f81bb23521a0428087fb124e11b42428f750bc20e6c34484a50386147c28686450d3e346440b85fd10360adc0eb8337030907be1fc811f03de0fe427f87ed112113fe27f81ef07f21fb49c2883905fe502c1fc81ef270a1f1c1cb83990f86) (ReplayFast.packedGroup 6 0x95c424858d1c9d096e10182010ade413412b80bb004a147426a806b117a0fac31688b1099e22ec25890ea84af02ec10182010ade413441c83192102132412b834104b601ac3164257907202ec2b783192102095c46b806b0862232a316c8bd086222da264c0bb0ade0c64840885f107210f4218886300d6215a18cc4c9040608042b7904d109218b418c8e208c5b080470744c98992163473e44c9840608042b7904d0caa132406b8201118208bc70744c98caa02ec2b790811072080c100904d004a147403583eb099e18b445e88b7099222ea32ac0bb0ade420441c82030402413406b80250a3a2124431885f00d60fac32a88568c5b035c1a088d7119618b44694655899e18b442e44df818e1ba212dc8c1087a22f212bc8db087a235a05dc0bb1016095c05d86551009095e10182010ade413440d40bb84ae15bc05d9085106902ee05d8203040215bc8268025002e1eec3df80ad0ea902ee3e380d3040608042b7904d004a005c05680bb2822212205dc6750f9a1f1c12b80bb02d2137c0ec8203040215bc826825b040607fc3e488470e8a216409786ba8f9304b435dd4710fa519d612b86750ade080c100904d0fca22ea33ac7cd0176095c2b787e510b902ee0698025002e02b40ec80d7017608040508d852281096e06b80bb06fe1aec0db87150df6449433a86ab04b61f2446147e58d6a441a3e6c0d3040608042b7904d1162009400b80ad0eaa21323e3c7c706860d3442647c7840608042b7904d103622c23dbc4af22c5096684c8fed04b9095e3e38257040608042b7904d1036213212bc7c710be20140ee8203040215bc826884902ce1edc10182010ade41344248e1d063a035c0ff8def04ae09643e68847109a137406b837f040607fc35890990e3a1c540db886b0ed91f3640e80d68f1312d43c447c78f6e195410182010ade413406b822f10120d6445847b78f6e080c100856f209a1f1c42647b7840608042b7904d0f6e22c43e3c81b0f8d1ede3db834d04024ef40538d9a8f6f080c100856f209a202c40d8e068f570f2c2b8475584020d34a08456f8ade1d5232ac2010fc915be06b88110caa08bc2b782010f5519563db8655100212dc25e88bb02f622f23dbc8011022163c40887550ade0804a0881a31e251eae75488110b1e2002190c62f0d4a517c19090f68eab20441008755277a36123aac56f1c9d19562b788011022080c10086c106661f340b887fb0caa229c40381db097651049f390f48cab1edc1018201066a19fc19981710d82200432a84af21122054260881e8cab080c100833302e2195404f80d70ff6200435281650ade07fc2258803040e37ba32ac8110ff62004352820304020ccc0dc83350cfe189c0b886c10ade361440c90f70caa076c3d588030e3e0bac3aa48198d4a12bc28087b90e2e1e4c40c47b790221fec40086a50406080419981b9066a19fc31381710d8215bc0128017015a1edc6c287170f2619542578501103321bc40ac81509662062437c6550a46207e25d891a8ff71f3444e856f03fe37bc06b8207105115be4008811040608041ad83650ff615bc40548019022080c10088e310020d041ac88c70ade207a400c81101ae21044008207115e1f34463886d845e1f1a41dc33f10751ede352912521661eda41dc2e31d6120e606b825504d92046408883b01ae0954402826d01ae09549af826e9023204406b82550a42143c28e81ff0a2e213443488231092217c352834521321c5437a883504da21bc83b885724ce3a7c41c83b110a920e600f81ff0a2e0f0c41c85f3078e21b472748398032007c28b83c30a42143c28e8079107121be1008e07040607fc06b8207108e1d1442c885f09ba1484287851d0a2e09648c2860110cd21ae2ff935a8f73080c0ff8f7d071242640f082e1106e1ee43fc483b902206049328869107621aa436c4071d3921ae426884910be42cc0b384c10e3a1b74917483b90d2204406b8255109a2124859871d0dba20d4136917f095e414a41ac0d704aa09ba408c86904060804199817110222012413c50309b12046408835d1099204606b881110022076103882290231f34423480183fe37ba3fec1db21ed1fd612393d68f9b080c0ff8201066a0ccc34492ee8f9308bc432479b825e1a8c18486010f3631d4326906a8f8f080470347b985d62c3445447af843e37e2390c801091a24ba369c5210406143c28e81ff0a2e1d14347830b0ff91a3e10181ff0e8a1484287851d0a2e2c343fe441f844237fa1d9c5f92845035e1d980d7083e1b4c347872108721ee2347c68f04d620c421b883a8da7107c06b83b30da61ee413580c52456208c414883b0b261a2c0f487af104e0d043e2c58d21451ebe36087cd107e20d419e8803096a43aa369c6d301ae20a2369c6d30766035c20f8721017a1ac4100882306821f2486546d381ae0ecc369833d0f9a209a369c3b301ae107c3698721017a1ac410181ff04024264865871d013e1d943d785a5104e09a436081c5106a506c8b688408f5f08049d088628e431a3c41846d383ce1a3c10186d321d61c8445b86c1120212d42598811177a2432390d10d082e1c82369c68f067a1f3445b884904021ebc36982471c1d1ebe10082451c1d107e06b87c7106d035e3e383b3040607fc100841f0b4a09a405c81c50396035c3d787c510be)) (q (ReplayFast.packedGroup 6 0xb5c432812b1836016c316424d8a42143c28e8517108e09343ea47cd817604c41ba468f81ae081c042820303fe211c3a2885904a62c343e9886503de122c71b42578262095a179c5611c75095e1b780ba84a7021405d833d01ae0954170831504de09b4426813710ca04c4355825306de20141c486c103b61c7442e8765210a217c12b84b5282d0bc606b8255004a005c13787e304d9093e04281ff0406035c10388470e8a216412687d3025e02ec19e825505c209bc136884d10ca1f7c0f0862d0c02088c95f424d840607fc1858b0c810b02ec12782b103fe035c04282071bda0bac17988de810b093410181ff161a20e4127820105e237a4042807911410bc605d833d01ae08bc44d87db06ce1b0440388a70fce2272127c0d704aa09b4126820303fe0bc458680bb01ae0954100824f0d1e202411787cd113609bc09883772016506a3e6c0d703fe081c1728dec8d1f093c126820303fe0bc458680e90f9a0bdc172889c849f093410181ff05e22c34441824f110d0bc610082030176035c12a826d04de04c41b783772836093428780250a2e005c178857100f202d435c42f1803202ec06b825504da09bc098836f06ee1acc290850f0b864cfc187424d90721fb4126831501ae095410185170ff203a407682f126761a3c3408faa85e30bc43e647f99072093418a87f9100120260ff8201010a37a2400c1ff27d6080440b87cd043e1fee6be82491bd11fb63f687f981ae0954012801704de1f8e09880b48fbf42c436947db8176226c1b488ae849b02ec15880d703fe08043ed8ded1bd208bc3f1824d049e0c0c3ef47db81ae0954136826f026202ec10387db06d21b043e4824d0fbe201c45788a70606203c04f87cc8f93035c12a820303fe145c10087c88fb7035c103825504de09b40988203004a07fc00b87f90e8a0b5c3ed80b5183502161008e05043e02123edc0d704aa09b413780e921621f6a3fcc0d70402093444d87df045e0c0c70247db84024f3436988510ff20c4c12742f185e21f7c17e888285e30bc417287da8ff31f7c452848911511fc604387e08fdf12ec87a47e783b612ec407824921e91f960f0921c8fc7035c12a820303fe145c10082d72676070c344833b11860c243f147cd84024fc23e4c2d72676070c344833a849f035c0ff820705d637b2126c0d703fe22743f3820705e237b2115c079233104c6098824d002e007c11581190102093c29082030a1e14740ff8517040203a431587c907924f3493387cd0ff224a446b8925060e163c4888e3d0e8a0c4a3e6c431121212343f747c984021f1e36c840725951efe65b8ceb0442332a160cd931c2a092474a4253840607fc18782530f1908ae08c81ff058208ac05d824f03da1efc7fe81a7182e102c6fe47bf83fe2a8c10183130e8a007c28b83c507ad0b06160824e8f7307941c747ab8c6e27fa338c6ab0ce11e3693180ba8ecf154ca234755819e44ea390c13525d107ee0f481fa8b4f02449be428389ca34d209dc13b05050f8e2d383e2893303ec24c4705997234a237bccb91a091bce65c8cdc8de3006412a80d720ad03660f380d885d30ba495b46bb83c61e32010c5a5004119d69ee8cee8ce30c1c4c1457d8afa3ee232bc3072581195617d93a88c5b0c1c969456f86ca195a271c1d719d1133e06793a689930bb438244b38d564c6a160c1ed017606842878017074e1474077944f0ecd08ae08c822a84b70ac418742538d120b7a115c22b09da093c098824d03fe096c12987210b1e4fac18a86d30625094e05d833d2062094c202840b24ce0f1c797425b89da07b405d84311196168c7fe8731034e214412d936911c5094e21884bd121908ae89c82530ab604c40f6824d0176035c10181ff1252235c16087190e2a1bac37a84b31206442c83b822f040e22f4454883f06ce1a2444782df05ee306c02d822a8967143c28b92670f563ff2129c131049a02ec04f81a722fe24a42c782530de61c6c46b82c181760cf435287b884a702ec19e8252849f02ec0d0824e84b712f4471424f8fe204c6098913910bd04c605d833d0262093c84c884c849f035c10181ff0e8a211c10385210a1e147428b87150dea41dc42b85a30e622152098c24f01760cf406b8859108e081c0988605109a426417582c10e31093e12680bb067a093c42681e921321c743b284ed10d2212412b84e30d8212cc42e424f862e093405d812506e1093605d833d01ae093441c84d500d6093c117884d10be215c0f490990d62167405f871d04b21d94103884704ae10c427c4257840607fc3a2885910be1484287851d0a2e121c433424f907201ac26a8203177a02ec19e80d703fe22c445e88b703d2167405f8259040e226c3a288b9049e4ed424388c2849f080c5de806b09aa18b2126c0d704aa09b41018bbd01760db419e80d709aa01ac12b824f049a21348438856849b02ec1018bbd09aa01ac1b68257049a093e05d833d01ae22f446b890305ee442c37b86f50e221c543dc83870ce242ea126c06b01760cf406b8201049e232c88586f70de2093404f84312741093e05d833d049d095e05d833d01ae223c4439087111502ee06b825704b621b42b780bb106a13240358838899315bc05d851d004a0fac267825b01ae215c42e83f92102217a18cc43d21d5096e41c8203040215bc826825b1182) (ReplayFast.packedGroup 6 0x192c8f740338b9a33540fe8cc9053200cc39186bd075633142a682c323c2408c00880f2806714cc0fe8cc905320a544498cbf1d9632cc01b815f2412068c65a803307410eae67288a709d6112407992850755112600888b7075722bc66b40f3914e173466a81fd19921ddc14a8893197e33940799209034632d42048cde81e732cc76587270ea61cac36587230e861af40188147023203c402088af0e8e018c66b8cb501a633d445b40f1995e172444984db240211c4021849108920eac24780630c2603c407980bd0872079c81984f6914f33843bbc89308ba32fa14cc299199907f60fe829b0aef22fc679439592862504243894683fb334414c8ccd112632fc23481fd19e6069422e829519c233942bb8cb50eee119c66a85330066226c45b839519ad226e0088be28eef32d44498cbf08ba33840a3815f196600bc2e68cd51d961c8c39587430d9646349008747808222ec03145cd9126119c65f4577912632fc67884e709d6119c66a83fb1fe633621cac747231907f614c8ccd112632fc2348cc11136480c22e81fd19c233cc1ca85cd19ca185445686450bd233c43c785770dc50a6634982e1112632fc672845d05320bfc17b81cf09d23ddc62882dd040a11c6670847124010a6645f8893197e33cc14c920108ba33842748ce508e218645a3429999ca0b8434981cf040a0b7445f8893197e11743bb8ce119e6186457b88c1117e0a646648cf3053a334414a90150646331c43f88a7196923060e781c109d6051c0b1928519ae22bca1784908eef22fc14c82951982186c2c38893197e11741708693039e081416e81c119c232d4664803b034603ec904828f028e058c233851319aa34bc4d48cd70eee124245fc89308d232fa45ec2ab10fd22ee06a8cde9173049486648b789d213ac45a4299853233ca45ac54b07890bf645a82fd05ee287245ac9d105f22c82459d20323a522c68fe8c7c915b161c45648af88e23efa456d213196915de2bb857919b247d466344578b8a172422b8ce0915708d41b748a9844632ca434c1e110d1096605f859d04b1203630086a71019229e1248cf0914b00d48db807e9147006c03f48a188d6199244fc12f057d22765ab85e716a9226e2958cf28e4b17242e58d110e4a3402449c8931136102c1ff8d1e913734941f98d2c9127139c2758ff31126330c2068d2c9127102c20b8cbc91230b7416f830b0521223e25e87b2898f131c8444843860a158442147298e5226d41a289b6911b0acca1945238d420d942c58522911700d45ed45dd8bba22266048e28910f220c442c885147e121c51c488589123242441cc8d25aa28ea2f7c5cb0a5e192c2bc85ef0f1e1bb437e800a9103032c06786c090ff03eca29487d8a6a488a43dc17d0c861e5419b800d1f863c6243cc4bd096e2fea43bc627067521d68a182de90e710fc438c4bd21d51e3633f86b30f1921be70182491c4d21b61248e9890d707940b487c090d304bc905486789164c52432c58924ed211625d884490c306f47d5418783b2130c0c3485f889a11fa022c12d025e0112411c0171045217602a924690b31ab48534857897a3f523e2c5970f8921563b4871f08f1214e067802a90a30d64875484d815202ac09948498d4a163c1ad90f0908f113487d84cb266d21160b49075238a4b5a41fcc091f3e5082370cfe71fe618fc92d84cd08c249421d6c6e1075920d628b850f0ae1072600b882881130724044481f865a0dca40ec08d26dd206e350858921dd20660ee9302822b131428081bb21f5042608481148dcf12f4a3440458dce01122a7c54f270d205e17d8f4f230d006600c935481c30064070481580324eba31dc0190c750f9600c83e48c0f00643034177803205da408c01927ed202e00c8fee9013006489548078032436a400c019254d1fe600c932a8fe7006497047ed80324dca3f3c01924751f8e00c91368fbf006492747db803230123eac01922f91f4e00c91748f9b00648bb47c9803245e23ddc01920011ed600c90ec8d830064896468f8032406a32bc0191f9d149600c900e8a430064683447780321ed21bec01920910bc600c8a14816f006405b425780323e1a099c0190265050600c814080570064015424f80321492126ca0504e904c609786b111d9005e06b825504da005c042813105d62132098c085049e093412b801701760cf406b825504de213409887cd100a021c0ed83870e321c5438486f522d241dc42c88570e62214a12bc0bb067a0d9c1b486c1100a21a442e884d03b6094e85984bb02d24682126c017049e021405d833d01ae095442282e504de09b44268131100a076c1c387190e2a1c2437a87f320ee216442b92670762214a00bc24f010a080c00f81ff002e211c126884504a61f2458687d305fa20d412b87bb00f60df2126c08503fe080c423874510b2035c12a824d10ca20d4178826c86fb01846ae42f1810a0c241788849091618040978295049e02ec19e80d7040607fc09887cd100a213432281d702ce1aac32b862d0712017438c871d0bf237ac700874d18ce172c1be8f6c85e3122c300812f01760cf406b82550a42143c28e851706ce0da4360880510d22174136884d03ae42cc34f92f5101e11dc3168861013e215c02d8d56849f20d434782f101ae081c04280bb067a080c0ff824d1072211c127884d0fbe))) (q (q (ReplayFast.packedGroup 6 0x19743304c15955a124a607c689064e0b6a602c3710516231a5fec375010e0dba5fac0ab12512fce16e82df054a0c525f8c4c11a2d2fa618590d097cf29b459789df16ba4d845ab4be38596124a5edcbdb18b52f7e31e824e8c174384305824e97b728ac2448c5297af078c49d4aff8c82093a330c661092529562c78a549597452c8f94aad8c1a182412749a584aa035c1c28233065204cc0ea4395934a0e52255c63b02ee12aa546c03d0161285621e8a14948315fc2494a15887e2682508c235049d2816249833b0bb618424ffc32906dd26f619481d4936b0e1409988c493530d94515447b80aa11ea4c1caad069a308a4bac97513063c5c30c8f0a9307185c30d8f0e92ff00c429686c892a7029c052895292eb3b0c75f86151d7525060028dcc8eaf023c3ab823a815b0234056493181761acc4008666925f50b4816421d81220fac05a85111fe20872496c08d263924ae30781430d7e1eea10ec205196e075412b821c9253086c404825703a9246e494891b154d24a61ad83591579067e0cf819503a9248e04789232199249e55c8359187d2496939835906b629b2491c08f0aee065c02985ec924303ec47a491fa87e0c4a48dc3651885246695182190c264daa48bc0410a8646ba489c80903a9244607d802a921f03ac07181d4921b011c97d490b9b2a14a46c947019cca1c047314909816e19921f7c63b07dd241e35f802a84730a2411c802a920b4a5c5b38b6b05de09d2481d46504e923f60bb84a891cb301c46d48e391fa44f447282ef11c5240631d84a48c9f312c1768c148c9b193c3268f5a91ff050423f40958132025434648fd987a304417782e304e923e618588f091eb176c14748f1a18615242b848eda32e0dc2475c5bf26910fbe2bf83ee91d30acc18748e592fe10e460748e39ef2261a014cb7914e22dac5b9802915c5238631a837691bf362473482491c151c06277870091bb384c6c882491d21236e5d68ba5090e2ea246cc17911af05d4015447b88f6447a3dac03b02aa056c35f87b5015e06342c348d581320fb2469c68526d5234624490e8919f0d049dd48cd8f9203ba465c383026e0752463d25f0669215642a92aa918b07c406281d48c53121c2468a4082d305a43508365097643bc31490748f6b20e435f803b0f6a02ba461c6f104d1230612f800c917f014c02781d49177012403780470aed22de07681d4916710cc69048af831a0752456c0370eed22a656991fe914f03448024893812e0752445c883175616245d748838b1a163c644487f87d60fa42bf84a890bb075440487769057183c0a191c11da200ac3e4817903a90f06348855309be0f023e0cf7715fe09d41778b00806700cc42e47918066222a2a7c0330a9d1dde019928e8ea700cca2a47518066519a00cc03300311d1e0198bd68e8700cc6f3472580664b42149c033052516b601985ac8e4700cc92146bf80664dfa2eac0330ba91a6e019941c843b00cc10e4693806641fa346c0331f691a1601992448cd300cc92b46578066402231ac0331f81176e01985da820300cc0804613806645422f6c0330cad14860198520828b00cc0a245cd80663e0a2c3c033204d15de019882a8acf00cc31a452f8066408227bc0331e4913ae0198fca89d300cc7d344e780663e6a272c0331f41136e0198a10892700cc34d41d580660752248c1db0686468c829448f806e481a22bc03517e9111e019885d07810eae29585ed23ca159a019ccdf0066101c67841d3840e3e720e0cacb091a26f2079c48d18a100ce2e68032801314ac00440339a260eac0a381d3117e347439280330382124c3a8879101e5070645f8d1d038218640af8d028757074c27284e909d6220c68788bf1a3a1c940e080330756342402688b7198214ac30a85ed0f221afc45985b31a350eae20e8d0d23ea483c67f8d1b197613a42728249035903ce07985ec83a700cc68781d308620eac243931e875700cc27484eb023e2fc20e9cd0f086213a427588848383224c65f8469196633940e08033112632fc67984570c32119c1c88cd4839f078c3008d32838333946598577112632fc23384e909ca073c01983ab04ea281408c848f09d213940198275140a04640a38491114e115c66a80311d9614cc391872b0e4e1d0c365877f038233145ef8747088e19a44078a8c838313a4272803304ea28144498cbf0382046419e811d0c2a330430981d323ee121c548816907a222dc00d8ee317c203bc0ed87c112ed124627484eb2611123e27285e1112632fc346868509ce199c26c41cf823e073a238c3d10a9615b20e7cccd0756224c65f8467054e13a40e7869309d60c4c98482de8893142c2b643ab806613942748a2f023e0a665f38be903fb121c13a40f38a5e346a078c3d9145d019e82382de8067019c01981fd052a332443f829880cf33940798777117e224c65f814708ce019c6798ce119aa32cc299803107421c8c39587270d7a1d0c3658753115e03c2033c0f3112632fc2338147117e33cc66a8cd7196648040188ecb00821cac365806700c622a40698cc1116e1d1c00d943519690a662c38cb481e700cc14c81fd052a224c65f81a5006e057c9048cc8806722fc6798cd1114e172414c81fd052a224c65f8cc901f6173466a8533006633042c38cb503464ccc672815f0c2a32cc7658cf10e4e) (ReplayFast.packedGroup 6 0x3b46928039001a4fc41d78d9b00f24f3471492fd0b1e2f6c93f943c9b371a0499786870fa240a485f813711961f8c28894049b33092c2078e469b17141c7e24d179b1a0fd46c54ceda4fa1fe672f8d95081239f228ec22512fd13de6cc82471b3d127e158837106ee0c540ac8750871b442c7f6838c875f151c03c879e859b00346e640f9880e1b62031c03b0ff1014e5988431166d010607c809f00c642c402080bb0392021441b833d0d6207a484e404181f2147404880630082127c1e5826b1812349c72f80e31d1633b473e90b11a2e10147488053075e0ed432b84f725fa4fac18982cd103a243a68bc09101c633b41e5856b0ad20ec41dc83ef0cae13dc307879f062638f228ec49f00c639f46938e5f07e239ca24fc06301f203a46768e7d24ce01042b585691a2e39cc048875b1fce0fa432b85190a3a127c01e83d09a2f0fc41f98e5f1a1b119c748449f816a127c0b9890e9a1307c408c8cb299bb383c1238e46843b07fc10e4cd386120c0c5574c538c2602d2031c0f900c6349c93386e118a60fd420584671cdd314e73583ff08ce39e2502c03d016917de2e085bf04d608048ca808f242a463c28c8bdf093e243c9ca88d6893f0504502406381f2018c2fb840b080e0fd472d8e091caa091c048849f1c81014e40e80910ad615a41f78052940b095c6804767828e34d2363c90f06760b4c50245f780c609ac250c00d28b9018e07c80631cae383c1238e4707f610447358e790122127e0d3909680c709ac00685f71cad014e0758657121e00cc3b3404181f23ec413585d901f201040318c0924ce014c23dd29d1cbd014e686826b00c642dc029801101f2334c3638e09121e091c94f8e40877b0c241818c4080c703e466980410bb2018c72f847b253a03ac2df942d289610141f68e91093e48d41de447b81f2018c72f80410bb2499c94e406381f2334c0208d0d04d6176407485bf0b8203ac2038e091a9a091c7208cdd0a96314c031942d2896102c1f68e5b0942127c1dec47b0cad018e170854b1c8203ac66983bd088e018c0448f8f061d314e7168ffb0a8e2cec57d8b211b460c1c1178c5313a22c5c1928b0c99bb03e4020840724ce516c2ec8fe6854b0ddc1ba82a51969335670282471c5520d66f482471bdd1cae957825717e51b1e203804080c70ef418a8313054a3422020cd0d04d620d407c80e301d6334c7078e7d1cae091c7238cdd0a6217646cd854b01a603a42df85c11aa637dc0208cd51cfe00c407585d91a2e50b4a2590b11cee0fb476586c70e564f943658063028e0c4c39b8a2e9b37499c6cd4cd58a6a15c4334865b19aa0acc9f286c69b373f9c2fb4cdd8a9a406485b8011003604fc66e8cb29a6b0ac418a4d0d8bb203e41359214984f1b4ca084aa5809a00dc0404831810a20b23e3c4e500551b4e6138aa515320d3c55845dd8bba092c1238d9c8bbb36bc1248ea6838328bc663857081f3366c07c93a1216207047ff81f101de030406186c1002e20dc21888308aff183c2ee84eb238107066cd80f91b764f3485886b903a2306c2e085bf04d634342b4856b1b8e0c5436987c71a4e38a42bf90b705961a142498bdf100207022bfc3150da61ae40e88c1b287e34d4127857f09260b1c19d812508ce0ac488d81c08f8f1f1c9d04dc784d6366c07c90b127420a8c9e68dbb27e23e5c0a592fd1b8a30249338887086234a26e2d3f10546087c3fd93ea9a1b4f345178d0d271e183c18a8c09054e0b7a6ddcc1b1b7207c480e80ef061e0304061810b02360ac405d802a81f336ec03c883500da09ac86080e501da17042df8dc50706232c07c815f0d82047c58681790e4537166cd8dbb00f2151c0af93f09b77366c6dc93a1216236ec1e687c683830dd4a088a9f184e2e3c24381c09b774f3441a92af145e4e3c7d980e1809a03826dcc79f06264fc26dbc5cb1cfd366e1358d5d801a34d66928d339cfa3654696c3f71ce534966928d2c9a5f16042494d2d9cfa36342018e6a9a534ff45124d2587ea103c6c54d21801a347e7198d1d8d2e4f2268dcd83049638aa68ccb2127762cda68bd1dd254a111a0e9c3dd03a5344e11282c09a233c846c94d0f9a1e092c1228ea49a1f3b041248ea29a1b4f347cb8a2e9a131d14a108e28939327244e782fb13b9341e74482251aa933f610b82150a0e33f25eac7c104ea0c145ea4d058be637f412587d69a074ce495e434b984e0d2a680c5490c2133fe107802a954b0d041ad8aa4985f1ca44e24c2786b20d941a68c26847708f411d851126b930766178c43069e307267ac6b30ccd30be1ad8341185d33ce1a9835f06c22ac2678d1ad000133ae55682da99d3047c1bb4ce5837a072c0668163006e01fa65fc377197e0dd2670c1ed06e9337e228847e99bb07b40c980ab0d0a24a266cd04b22dd2c6658c862f16ad335e353862295ff0cec31e8afe99ab14d434d85fc99a33fcc2c24ccd82361fb2664c3231f8621fc2c2481d807620720b4c58b02d1331e2a5941e97bf0e0424984eb17bd33162c286069987044c0154cc1a85a02d265dc689197526f64de8742997f0a9419d4cbd8152202a65dc585155932e695d8a32996b190c9634791806a462c3c84cb38d7e02d2657c0330789324619d8374990b080c015447b88f610940ea4c7585121f22629c0330785308e45f82148cc3)) (q (ReplayFast.packedGroup 6 0x1504017866f1fce35447c9804303f2088c8d58cf10ee6051c7c686e321f20aec03283f5117a387c23585cb1ce9019672282b10619010e6fb83f51be900be01085410a52416c06983d318a600bc111897f041233c45988e571c1208bc0a3841d048e2c5c72a8e410122492c45e8cb4805f37dc2038df0804339ec7f383f51ce1003e2508e690082087425086b91836014c2e186990d1609ac2d880d3001e1544477801b0d0a4de41518e951b2a00bc6eb941117fa0cec1618281051638f41bb80211a26149c364400f872637f42658e951c020a8c0218d951bfe385c0178065122e1b142958f8d001e3a6487c845f05763a1407a8f751c4d132e74a8d5b12fe397a250c21d0082014c2e1826b0b62034c26588df26f2006c4778e671b1214a46a784a11be5132e020826b00a6170c10e86b918361a6434584cb0aa223bc008801b117e1a149bc81f11b0a2ff419d82812411132e1c985b1008209ac02985c3043a1ae434580d30996003415193a11a224f542948541236637e46788d7d0ee635fc0a382091f1a33ec11790f90b8a0aec1eb8b170ef20cec7bd93f08997345c6f593db07ea384a250c02f122d087610e8d950082087425084cb1d2a4e8413580530b86167c01c91e701ca03b49338dd7282234b4053840d07ce37fc74884651d3214749f882210c2e1334535451d85621a4418a830f00da056446582df01321fca265c26b001a087469944a1843a1fe224fd3f10fa20eba07cc0f92741087624f804104d6014c2e191e70b42167c345869124fa2f6c6c284a105620872250c03927e20ebc412933b0fa20e8c12782851809127e020826b00a6170c2cf92671a4a00349d0840b07ce132c46e421da3ce039407686990d220c54187807300f2056446588d710620b7c6c287cd064a2ff2029c04104d61a7434386b30d6e127c07480531ab614741eb809f043a128228ec09f1d2a38f411283d709432c8459b8b3d03d20d6c84e421d9bfa147448792131cb6393a029c041093e03a435b86b30d0e1a04933826b0b6208742508d4f0dc2382c1238e432426399c2948e61007a03ac0698e2f104a089402986bf121e1d1c16d879f0fda051c10b853d19e11b861e98e0b1cc2091c72192131c5e20cc48c8546843b16c4020826b24ce1a0434386b30d6e127c07484a1043a2bec909866f8dc219bc1fa8cdc983b351c1238d4a95f716c4020826b24ce19fc35986b7093e03a434086870942087462983d3152e2bec1fa8e1d0cde024460e8e5b080e390270ad2e71c29307641880d3121e0ce428e8767183a37bc01689171c9938762d8804104d61a0434386b30d6e127c0749267242608726a6c1c3197e02a4055876695f7484c66e451d83860b2470e421d8942034c6a6851d007a391410e890f07ea4a7c370866e843b034c722805387ae00f407580e31062398c0298aa3043a2bea731c547026e095c9c78e5187ea02447364e459cf638cc2948541044a33c40a58e768a3b12846a683d301a61474728890f1c8a396e48d817118393916722854705b6101c3a38e409ca3034c28e83d3106639162038e2c9067151c09b938f1065147673d8e330a3a395a6a6cd4d048e351a6a6cc53007a35246a98d4b104a353494f890e904b0724042883d265e0bbc4124d4d9a9a095c04890929a9b1e7c6a880910265314e6a984071a99246648782db0e8f064c1928374894303ac0718747231e0034047820101d6038c6a88919094200f43b38613196524668c7808f040203ac071891918a60f4a48cd2150a22463c116838d12324f4a629c03d0ece314a6ccc4071de11d9e12b813306251d1e90a8511231e023c11682010e8e2a8c1c683d3007a1d9c3f6800d1c662bee1fa8e30871b2cc457d8b21166e0e3459e4d519aa20fd46a94747842e1d1c99d47ed8f3e1f043f6813327291d9e100933b0e8e201a24fc6b30cfe010413585b101a6127c35c8d990ece380474a88df054636546eb802f1c9e36ec6ae86c91c8a37f26aec5270a563a64159922324c11d9e6cc849f0d720104135867f0d0e1acc2d880d31aba237c1518d851ca2242c6c985411cb61d9c72293d48ecf15043b38cf09cb70a8c35c8687008209ac2d880d31b7238740a393fb19e139460698d851bf24f5470e8e4585860cec1588370922f088c48b4e1d862607c46114deb9c3a39140178dea9c8b103c73d4e1d881e354a709d08d1aa1366624f8c1b008209ac34086b30b62034c6cc8e3d1c023a5446f82a31a2636ec16d8d951bae00bc72786c90a4e14ac74c8e07855a488a701c10b007e1f22700c00d1a65366624f8ced008209ac34086870d6616c40698d9911be0a8c9f88d131bf2242c6c9854119e2052c9e64df9849200bc70a8deb8a521b22648c2ab1921366635c8c1b0402003434b8d9919c20b6c3cf81f101de308c01f809301862a8c3f687c09b33366468b4ce1864633843a146978d2e38ca6f4c2b11bcf50446ca8dd7848a385a686c6b30cfe1caca088c1d229e246a46bc20100da05640ea8743012e235a24fc49f19da09ac6eb800d274236542068d0c9baf127c6994dc793a62d0c1838b22893f09ac24f8bdb801a349224fc26b24ce1acc35b8ced17b6039424f8d848e57039407686870e56161c0ea815901011cae3598681106236746dc90290e55367603687cd1b3723641ba4bdb81ca) (q (ReplayFast.packedGroup 6 0x407580e301d209ac0078c090b62034c54b822f015202ac0998613231e03e441a8c1d1c2a08e61118238845f010454b8055000e051c00080e904d6003c60485b101a608bc11d8dfd124a35c478a82391d4108ee1178041152e01540038147000203a4135800f181216c40698065106a307411d87f50be508ee49282391b3239ea11cc54319e108be02080550d66170c34591f90cd503e66fe8e951bfe150c6788d5a810b03ac071890f1f22493202ac04101ea00040328055121e02149098007000203a480540858002010407a890f0326001c07480852015015607c80650082000400781c300aa51342e1867f0d6607260d08c9106ed03e60328007008203d400080eb01c603a409c8f910326402c042921281eb1a1c34c85c2810b010400080eb01c609ac0078c090fc21fc45fe8d03061d0196003800101d6038c135800f232a023c90a918f22461444016875100a74dac2f6402d80aa04e41e240078082001c18982bb000203a4135800f181216c40168dfd1ab63a546ff854321f23e343b985650a562b7474c402d800e0c4c15d802d04d6003c60485b100a601942948085106a088c2a186e521f102160208007062a0c4c016800103f209ac0078c0927be2fcc02a944d0b8619fc3598d4d010a163c42040658082001c18a802d05623852029c041000e0c5418982e1005a000407481f904d6003c6048c1d067a4f7c5f9812b00aa51342e1869d0cfe1acc35b8d4d0392021422790df0f9d001e020800101d207e4135800f18122a8c0038e3d0f3e368c16e8055289a170c35b92fd1d15001e020800101d209ac0078c09154607e4003879f1b460b7402a858f289a170c3598043965e2d7418389de800f010400080e904d6003c6048aa3005a16c40698d491c7638cc2948ded122e150c2038007236238b47028773048e33ec71588bd08d6386c2e58e3e805b010400080eb01c603a40fc826b001e30248ca9215231e159c0168055008626f430983130f3e2a8c4928e2a805b00048ca80e301d617b2010cdb508123bca000c053004207c40a380f5008207e4135800f181216c40698e95005a074435c8dfd05463ffc077803300020304365877b00ca03e41e2944d0a7a170c2b2867f0d66242c6ae8dd7282103e6020826b001e03d40298021181200b46fe8fff03e203bc35c81d100660a8c069814700021b2c3bd81f91836030403280f907b236ec01f82df04061c9207cce950b6249249bd85c30a7a19fc35986b70aca0e344858d5d048a5042032d0c327e2209466687c0805b0104029802103f209ac0078c0900e601e424f8041001e01e497285c300e63434010c1f1008207e4007826b04020034a25802103a21ae40168c1b01f20f6401f8724804309ac006944b001e01e401083810475014e07a8065062a37a40208065062603d40fc826b001e30240298c1b17e608ba029c26b001a0194189838300a6003a117c04104d6003c60481f9005e0e0c021823d03da159c3698e4e80cb03d402081f904d6003c604822f1b460b7402a944d0b861adc0328e9527e24f3420f92fc80cb01040fc826b001e302411782dd18360e0c032422f84d636e43cf8d2083f31a048ec40f98d7207440fc80ee81eb03d434886990b42168c07c822f1b0a0a2c35c8c1b0b461a64348804104d6003c604823903e203bc01980c127360f648068dbb01fa00fc642874485171ae460d800f088e07c411c422f81f209ac07a859f0ca603bc0f8800f26b2003460d8691181200bc189822e81f303d42d1869104d6003c972804d00f20f249cd82cd1b0a36e40a1823881eb0104135800f181216c406985c30d0219fc34386b301ea306c35c80f927aa4e0c6c28d110a5208e40a38fff03e233c4019853d078a3fa465f81170f1a042211cc26b001e30245f98db881f303d435c8c1b0082170c35b86b30d0e1a04135800f18120804006944b01f20f64145839305be338468283bf03e2232c019874320ba00fc11c43bf9812010c01781ed0da6163c5f3439386260c3c0f88e0301dd0a2e020826b001e170c34080f5001a306c60482dd203a08be3cf869683f300cc82e8511078903e61168c1b181200b411d838d03e200bc6fd40f58082170c340826b001e302407a8d8501f20f2401c81f881f303d407c421d86ea0ddc104c281067507e6395849e81eb003c02085c30d0e09ac032c00d00a700841e48dcc80871d0c017c2dd28c60b7a016c6b901de111c288905c8043003c02680e501da09ac006944b24ea0efc288823f012e3e44957400f804239a4020800f01d2008402985c304d603ac2cf869924ce16c4016803d1fce356c74a85411cfa39cc20e83f3239a3a4435e892d08ca1dcc74c852b0aca37f445f88ee805b0104007802100a6170c2cf926708f639f2010c04100a6170c135800f20b603ac34c8021005a23bc00888bf1c16091c94f8e42805b010402985c304d6003c82d80211cce14a40748d4f01d6038c34c85b101a639847058df3048e150c11189171c8633c4203802d028e394c0d088bd0eee2ff465a8467010e42c41eb87008043010400780e900a6170c135905b01d6167c34c92670b6200844778011117e00bc94f866e805f16c4020800f01d2014c2e1826b20b6499c2cf802111de1a6407588bf002200bc7f3945c805f4a7c66e40218726416c06980210a52) (ReplayFast.packedGroup 6 0x1efc1bb837103da05c4962823d0a5e144434c921503260b3c19d469984d62a8c0fc81ed00021ddc4118c1b05b61a646d283a50e4908fe5518215042e1d4400d801d0a22144c0dc81ed047e0a3c259c7f706ed03d60e880e900021ddc042cd831c66103c71e4045996e332c10f8cb0805b074400080850ab616fc07a8779138e00b48cd81f100022bdc0e890b11fd22bcc3a1848715dd00b600080f503a202142ad85bf0ef2271c0f88af715d21aac4118045005a20cc25982ef15ca045c52c811b0216076c3e48f7d01de232c38e809f02ca44fa259c6ab07121c643cb8623096617fc8ab8ae4906707c48588258805b074404280f5008a00042ad85bf0ef2271c411856900591de60008af715d21aac18383890e321c543cb86f50ef22baa418c205181241dc9338aec8ef3000457b8ae9060e1aac9e58aef04d62b84858873115e62bb424690770ede08143bc404580020114575482595de1de66d18ae4808b09ac860805b00022bdc57486ab216201e41e58af3138e0c1c24690df1d36011476740f5810a07443bc80f5233614dc693904b24ce4f943f2c00121624c2a3a3cd65173e0bac5c140f58ef202140e8826b0e8e03d43f287f5826e40723f2c28720321f0207ac747010a074413590c101ea0aac5864747810a074413580010eee1fd43fc83830fca15343a347e5800207443fa87e48ff340643f247f58eee1fb60748da48ef3047c04287792162349c933856b03a20004411826b0eee1fb47cb87f38d8a38da3f6c7771a4e466c80c93e527d638dc1fa840f035a0e941f28e311fe6360a3bcc7ed07061de4042856903a209ac3f981f1026e08f415582d68fe700043bb87ed07061de4042856903a209ac3f287478e8e08f23f6c26b010a40643bc85690b7e074400088230fca00b60f88fe907a21c8480e802d07e650b466647e58eee1f069f293eb0f1b101c3bdcffb1ac51de60e8800101d201e43bb8da4810b00043bc8aeb0ef202143f880010ef61ddc3728b93175a1aac1c4871d0e2600045c989eb03c245fc2578baf26be29e42628ba70dc643d420185048ef71fc408b81f9077d1b963bb8701175e2ea425e86e4801f01cc0074779810a074413580010ef22bdc8588af30e86121c7cb8aee8ef31de40e8877b154514be13581f50d6e14bc11e477b84d630241eb477984d60744042807901d200048588f970d8a1d0c6d387778eee2e7c18189f68eef0c1418489e88ee72d9483b8bb48ea32a8c3df82151846004411c474781d636923a1caf327c612f425f8af906da296223ac6b31fa10ebe4048d9a810b021485881d104d600041d7847519fa2a8c575447587ae0ea46048aa315e62ba457b8ae52132180c38c874d0e86271c0f88fe9203a2bbc095848708e91d0e177872b891a38da1d7c3af023e42c4000879f0e4b1c0471b43af80f20f241d78e37216200040d681f908c211f2042c7f12162074400080850b4603d41ec874303e21c847f4939b11b61caa07ac0e90e49021685881d10002208c07a83d90e8607c4390901d20163fa40e68c1b199a236c395942d01091d0e000879f175e2e4c5d68ba927664a3207ac0e501d20744000882301ea1d0c0398d9d0d191cae858800124ce4c2c2a3872a8e871e7c6d24725875e3692380d3b317591be660d901c8dc31be483b42cda7020b320fecb7303fa2dc2166d0c506f9074669a80010e020744158830f06de18e41c090b10d660b8416686570cd2183c370857111b614d439286648dc307c4000882300f208bc465857d8182030c36042cd9a6a0004411870103a20ac4187813706de0e040f890b10d660b8413585c31fa207e42d0857d059a1d0c11e822f0dc2111c472474381ca479c68142cd83e201e41ec83d7059a08f401f882b27350746380836d03a20c52395cb9325162ea20e8c0011046057c0d0818f0212055c0e886848e031c049024725895e1b920c9c193121d1c0608c8d3483a72d8c5798b7f1762074c5e046e5972647fc5d446e3975e2e4c53c880f174d1b8698593db25011b2e44487448d931ae45c3800d06751b1600090b10359073e0d68b9b172e2e7c0e789e8877b0ef450e830514691af629589168d331ae40e880ef18ea308a1f7c21900360fba34bcb3d166e1304530468783ea03ba337c0bb035200dc40446538386027412b45c599e62a2c1ad8a948b3f12c425f8a648acb0d34545454386721b4a2a0c30706b6277a29ec30727e5149ea1683c4847712f411d451d86820d6454444cb8706095c01581d502060b7a250ca9f171e1234243862922d628e224fc17711a911ee1f88dca889f04b43f2441f83262134487441d851e49821f9c6b903a23ff465743d3840e41da1dfc37706ea0e361408be8859b004411c803285172d2c25c8a6684b33fa47b4424587ae4e3a11ec219002208e445f420986ee0dd460782088477130c5334239a53e1ae2117c81d0d7101960f7806505ee0bfc514406580ca09d209ec0391a1503e609e8cde80cb0c241828a0080ab504c76d84091b5101061038258801f367446540079eee2f52000c007008203d400080e904d6003c6048055017603e401e822f00ca37f47278925015204cc0c6890e80cb0154003814700820004074826b001e30242d880d300ca20d460e8e150a5208e2117c6b30b861a2c6a240f980aa02ec00381470082)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x784300838f0e321c543a687970dea3db49bb83a920ee499c5d8422b85c20c5411583d705c20c5411586c50a1b09ac15ecc090579113e21884bd176d0af66aa82bd1d1108ae362800f067a0004411805b01d2132c8ff822b095e1f6c22787f107a5132e5e389f317721aac0f0812f20cd113e358814e882b42c45cd43d393f20d744d94239975e0d7453c422f86ae0d54543422b9fa61c6436b89eb216a2e920d8c9ed07a62792020c11f15c5003e007804100022bdc0d889c7047208ba0d8c00100821052007c00100822bac0d882e1000201045748af70a1a1c643cb86ab001e17042df855b104609ac858856b0ad22bcc11586230ede17fc3008ae517be2bbc18591c084572bdc2438aef023e15fc18741b180820b840008ae915ee143438a86f504561c643cb86ab001e156c4e38313062a4f2c2fb8aee801f01040008aeb00820b840008ae915ee143438a86f50456113c0d8800f104609ac8588af31c922bdc0f8848707ae0f6457783b9074a047c363444f808200044e3841595ee064c11741b18002010420a80010082271c57b81b100b600040208ae9060e064c355850d10ce113c38a8aef15ca1bd41158da28363000402081b1082b01e457541b180b601040008ae905c2271c0f083870e2a1bd4115870f001e2bdc189831503261aac3168867025606c4577860f0e8a00bc13c82a915ce0c7c313862f19ea2be2020c0010082105426587250fea1d1a392c041001e38aa265c041001e00043bb8e2a882b000420a8079272e0104265919b0fd9132e20a807900024e5c20a807300f203a4020800f04d63ae46cf84091d6a022485f84478a0e0e9a20ac0e9008200043bb84152336369220ac0e9001e010400087771b3e3ae413584091d6a04f404491891c521b1475d43f39a96087c6f743ef9e0a36bc20a8eec818738ac72682251a9502267158def04423932020c2e104d6000406183f3018601042e085bf07de003c2658137070607c400090b11c92236c7148089198e490422344cb861e047c1f7404181860b84135800107e6010400785f287e70814604926709950fbe06181d1045f003c72441d1800242c438040c38002208c13581d10b7e17042b5856907e608bc1029019216e32dc165801b003a030c32b8bdf0c760fbc0f888cb023205fa1f7c001104609ac933856b0ad2081465b90190596195c1f7800f000242c43648eff1e1a0fd477c450d8d560e22117c00f0082333c1f98001104642c41e88e490d921434185938b02320e94360810d045e0304274450d800242c428686c88df31a2466246c9862638a40d643f383a209ac2b4856b0b8201040078ccf1c921b240f886f9061604dc2bf83f30076342237cc50d0d9342c41358c0900020c4c18a81ad0bef0a9c3a241d18082003c13581d0805300a413a452f807a24b2020c0410bee466c074800f000242c40af852e8d8f0c3c34cc383105514be380852e8bef466c074800f00f20f2c1898e290d8a14be77f8db108123bba265cbad17262d845d186ab20ee3fb41c4441d880e103c6d64041883a499c007800104d642c426580411c52236c72444cb883a003c03c83131c521b14724441d809a09ac60480ed001e000441190b1083a0c54187807900e60e0c724882b11b5107620e90b104d60394076800f0002208c6678e490e02236c1858f910082512c04c87d3020a107e0fc900c883b01e41898383079201d4026826b1812039407480ed001e00044118e490d8a183c0a184cb03aa0ebe04c8dcc847b05d43e9404197262d845be8ba900822e8a109cfed20ed07461eb8c090be500b67f488da801f0744000802d001e2ba4571821315ee1aac17d83890e321c543cb86f5045608e411e855b250e188c57285ff218508f60e8800f0426000457b823915d200b457182fb0d560e2438a86f5045608f4572823f83f2430a11ec00115d20bec35583890e321e5c30192b315f251c457993e3073a000421884bf15da01ac52c423983e200048588af3090e2bbc57580791fd1084e000802d001e2b8c57481d1138e078417c83870e321c5437a822b15ee064c1748213104908ae000826b10622b82109c6ab10d1064e000848d01eb42c4579400f83260744016800f01ea01142e085bf0002208c37c841f06ee0dbc9b586350c72152407181f120163fa42f686c683270744016800f01ea01142df826b0326084c85b854d002204fc11e823911a607b41bb836f0c6a18e430782d10d8a1b22109c0010eee368c3f9419380021ddc07a802d001e16fc0e8882304d640643fc93e527d614dc693840f24ce1f942b490b11c6e06b407c83a51da60f941278193016e360c2fb8cd083270004411824f0f9209ac80c837706e207b432080ef0bee107207ac00f005a0744000826b01da03a4072919b218203d403c91150326232c96c8b0c832724146d2400f805a07440c9800f15461efc0f88001104609ac3a8823d026e141c28885130b421834109810919d62384801400f8326074411580e503e20004411826b026e003c94c87e08457064c03c802d01d2074400089051b0638cc11f86b3081238b411585391fa2170c944930a847f000448287bf00e601b403c80e503e2208c1d78f912162236c71b419381ea00b40e8826b0f7e2a8c0c986b30b861684477823d03da226a0c9c26b03a200b407a823f1546) (ReplayFast.packedGroup 6 0x9744008639082a074c03581ce882b2dcc19f8b8a84bb0bdc19e866b095e47fc26b841484570dfc0a6800f00020974117802883a707a48ff84af089d0536060805d001e0cf4000837f03a6236c09c8cc70ae214d408c814d19ea18e454d41d38b82003c19e8001104615ac2b481d304272004335846919e9074e0078001104609ac0e9830f0afe07f408c822e83a701e40f88fe90e4207f4084822e83a317e467a40c1801e0cf400081d10426137417b80c104561052060c4dd05ee11d410981d100ba07c4007833d04d6000403581d304560e0c09b8b73067e2e2c89081710c261a1498580c101ca47449ed44dd8fe2074223ac213057b01741358079057a0f5a1fcc22d1841084e0e8805d03e2000413583f911b604e431287f1042600b4187810d0d96183c7d991c91122118c22e92310c69084e02e81d107f2000446d87f103e2208c135806d00e6084c7148c090d31084e0e883f900021fc417b826b08ea084a1fcc1d104ba0174007800104d601e41ec83d718124f6c3f8841509de119c60b41d1801e00040e8825d045e00a41bfc11f00b90bde17b830504e90746007800104ba1d9c117823906fe07421c9ca8506ba2f3a1bfc05d03e2003c19e8001104609ac03c83d907ae30249ed8aa309de0c2c60b8393007a496c05a88272896023c3bc879505430d0c66d425d823201720e9c06b001e0cf4135800103a608ac17b82eb16cd074e19e8b73067e2e2c43d930b03a5084e5d48b6116fa2e8c7e98207042507465bc81b186ba29c20a6cbaf06ae2db202fd1c70c0d0176858805f0b82003c19e8001104605345cd805d17422e4c4f481e30ab620043bb8b9f0cd633d424686a922210176000814d172600040a68b9b09ba09ac5af805f0b8216fc411856b0ad201741bf943906262e541c1860f17be195c5c2863b07f22e620a6c05f0b82156c007833d0002053412e8777054248b40e8844f095e47fc0d88a9f0bc2132e31c8cf4889f0cf4335866d0c7217843108b8e85430974035805f001e0cf40a6855b000207444f581e1039e2f1c31085e1259909760008777029a00045d48001029a07448ff84bd175d053602f85c10ab6003c19e800110461ddc0a688010cd633d425785e103621b842fc8314836347fc4f986cd178d053615080010eee05340d8825d0bee07841c7871d0eca113c955888f179d097602f85690ad617042df800f0002208c12e8bc906260d143078bdf1715113e2fb81e1071e1c743b283ad091a113ca0b43ad88622ed20d8c0010eee0a8426586c5073a113c8ff414d8542000402f87770ad215ac2e085bf001e208c13589f30a1a05345ef81ad0c1e06c2150c00100be1ddc2df800f24ce1cc469384cb0d8a3f4c7638719062a1b5c09283d305421b1a02fc00100be2e4c858805f001e0cf4000877703a20eb402f80010dc90eb65d4822b875a47fa0e7d30b073905364f9875123fd017e858822b001e0cf413580010eee1dcc5cf89e916be2e6c24681e30abe29dc0a68ba1075a505c0e7875d2872017c37a90771729073e0008b9713d22e6c0f18b9f091a09ac5af9417039e1d845ca874d24ce0ea47b6414d891a09ac0008b5f001e05343c1835117e22dac3b08b85172e1c24982805f1dd22dea2afc0010ee627a45cd81e3173e1aa4246826b16be08ac007833d06fe2e840358b950abe017c83b86fb0eca0eb427a455f80021dcc115837f174201ac5ca826b16be003c19e81cf075b12bc3df41cf93d22e5c0978b9b03c62e7c2468777282e073c3b0875d0dae1bd40a8822320ed0dfe00089e917362e7c1358b5f0eee1bdc02e9439172a017c83b86fb0eca061202fc205040e368c5bd405d800227a45cd81e3173e1aa41358b5f06fe1234427884b0eee003c2d880d3172e1e6c300805d00be12f40c286bb039e1d843ae87650bca178c32386bd0abe1d3437a877120ee3db42cd83ac8ee708ac37087728f7f1acc3f0868b0cd51de62188a7a84bb00043bb826b178e2d8c4f984cb0d560784a1c838f17621c542ce80bf0dea097410282071b462dfa3b9c0010eee08ac71b476f886227b23a8c4bd13f11b86000877704d606b47cb943903622f1c5b189f316fe2ec410386e11dd106c67e987150dea1d4424681b113c11d465b28b83040e1dca20acb7306aa2a02115c00104561054000822b13d20c4c18a82e10e8629dc3b78b970c1e050c316826b00022d7c4f48b9f001e138c1a8875d170a1bd40178205181241dc3a8476f80022fc43164751a4ce2e52316c7f1174114364fc834513cd08ae28681d104560c54007800104d61d0c3f882e10ea218b23b3d30d179118b631683128ea30f4c2fb805b029d1d0e09283148e4b0d145c5462d857a38a2286d0b1062a1fc4115862d06260c54007826b00020f4c39287430a1a0f5a3a1c26b001e0c4c18a800107a61c9441180ed01ca01bc03a8e290626050c1c181d502ee183c1708c09005e22a454f47258d960a0454f848d171d18b6189814307060c54007833d0002208c0f687250c5a1f6c07180a910160ee41eb472583da0394037807512251b1e53e835d177d08ae858822a8c5b18b460d86b901de1a14060810f024200aa316c0a9015606543b3890e8bef1aac3528bce84570b8400084cb1fa608ac38c86d713d60a845d244cb8d8a09ac0008bc716c627cc5dc84cb0d56)) (q (ReplayFast.packedGroup 6 0x53a40dcd851bcd053e40d800101d209bc05d807500de03b407284e500560c4c0a7866d010e20c20a7c0e501da13941d7831300ea01bc05d802b000203a413780ed01ca053c7d58bd10d0620c613482c908ce1b263a98dcc829f0c4c714826f22960b8402d883101321d4c1628333184e053c3648e76906302740bc8c270d922e1a415cd911b1e13bc6c6414f829e312481f86af25d920a62f28e468fe71fcc13b4825800209ba40dc0ed01ca22b2405c2c5064a0752403c0ff05e111ee204847a829f1794624814f28891d462d7939a875f1d44137825501ae09dc03a80ed01ca03a418a8313027a01341d784e5054e00ac3a287f704d2026c6e647f9a39e3e7a1d7c75104de095406b827700ea03b407280e9062604f402682c903aa13941d7802a8fef27bc9cd47f580021fce85c826c8fe31a7c0c547eb9442121c51447e783be1b523f2c43911091d460268001091d073e48d81ce816300d42cd80b08e5f1cbc60445e5948651143a884330bca32523edc69119751f4e2839062820710c45d940ff81fe040a3e7c83d0f9e0c1c41447d1971a260c74747cd83fe0b2442e47c595d62eb42b08baa8f7f0ff41f347bb87fa0fb23dbce571fea36322bdca1f144e10dc51243fd8af629021fcc29b1c410bf679383fd1e7909fe1fc82fd04fe2f723cdd135233e16ac26f406580ca27243cd830726851e6e61b8b2c8f330d941ac8be4848710a4213914b037a072c1214795881e0fd46e44783974a27ac2458bac8ecf1d9c006423984722e4a3bcc38318291dde8a5894087fb0ff46ea477386062bd23b8c60d217d1bee3b889db0df62caa3b8cf411e711dbea1e8c608ecf452c002413193d62e4c5d4813117491d7607c81ac8893144c2244751886e221237fc7e708591bee1838b58877b0ef49fa46f785020cdc344802e876f0edc71446f5a5622f2a372d0450b3600dc03d83ad21564ab2370ccf912451b3600d88ba8d97122444f46c788661f122f7c29b0bdd1b1625b88488a3b147499e41d199e6074235ec5531f2914761a9851c8d7712dc40d469983ba3e8a263c6b5098d0aa6154887c8d0b1a9c83e4321868a0c82335c1e91cb1191e99787ba8c5b3e7c6044621937e0c2464d460b886a10fc8aa8a3b0bcb122c64645e3861226322cdc0131fb915fe3638b968abf3d1c7978ddf08123d32286c77720a913fe27f84071cb913fe76a83f11dbd113e7978f2308163cb21e9c01311450d8e1e9836306ae0d74548427f8606280a13ec27f0dfe09f220ac44f082913ce66c857089bb0c1c52f44d58862221223ac305060628fa227cd2906060c2462c441596522d5418389d887f30bf4581436397c20d8c55543d395b2316c1aa8c02875b4cbc403435180aa0d442068da0871723dc9ce87ea8207040c0ea437f81761f2219fca61167a0d74590431b867e0c6a1a8c0551d910cfe652835d06862c7a18dca6d14ba297a171c1db0d4a0e2a15ed133031109ae3528a4b0f31097628c85811a02124a117c1ed099a06a2115c4bd0d46417c279421986ae2be210ad30f13ee4d0c5cf42078c16124a0d8cb7903622daa0e9cb9116d1074611793231741073e53c8baf17524bd45c94193a3aa07c445f88c5043105363b38b9a822f0bfc17b8b9e821315ac12740f58c9635ea060c0a9015600aa035cb6f16e501761e989e8801f0eb4246876e80030004007833d00ba2ba407a806b039e2be40e883831046045c0848ae302e24d32035c00100ba2ba4007833d138e030457c81d100ba00040608af915d209ac570800f09aa01ac5798aed029a2b8c19f82f915ce3f4c89083f90e290536000805d15d2030457c84d515e6053423c8af6829b017400080c115f213545798ae903c2003c19e871d0eca2bdc0c982bc8183000402e8ae90182003a07ac00100ba03d402e8001001e2ba40a681cf15f20cf40e8805d0002003c574814d039e2be4572826b15c20cf40358aed022e2b8c19f82e315ce3f4c43d871d09fe2bc20e7c35706ba2b8c08b8a58829b0174000814d039e421457c41cf80020174574800f06ba4d7c52c414d80ba000457289c7025a2ba417681e1001e0cf45798fd30e3a1c5437a814d039e074652c834315ce18e41aa81d115c5073e000826b00ba2b84007806b15da442c633822d06364d420a6c00100ba2ba40078af901830d5c1ae8ae3024a296202ed0b1000209ac007805d018205345cd8b9f0d52073c11586b316d60bfc19e882319c6081c0e9855b0b7e085453b81dd06922e1431c86350cd617fc2578d30842b04243e6818d0d71081e5cf8b6b05fe2d7c5bd830f040e1c8410a8e9a84572e7c5b582ff16be07c44118ba117220d8c1c08a7702e204245bd830f1846081c74d410983e204dc465868501ca04220e7c0c1000205345cd805d001e0cf4135822b174209742ad8b9f0d52045c53b83510ec21e5c0e7813706161c8480e811b216e01e43e891c711f10d460ee82bd8f6e505a12ec001018218b4115c00101822e6c5cf86a9029a0174007833d04d6045c0e98a770ab607747d183510ec22e143cb81cf026e0c2c24b90c12039074e00080c1029a0af45c941cf973e1d1c9438b7a829b00040608b9b00ba07c44118b9f090e2e4c5cb80791fd204e408f810d023a0c3c3e483831a1203ba060c00f0002208c060855b0b8205341bf82f70456) (ReplayFast.packedGroup 6 0x411c9f29329078e4d4c13b813119de03142f28269207619cc0478c1a857f18b4816429f808a0afc3bf83b70832277414f85f90b1a3b9a14fc41913ba0edc15f877f008a277c2c5843d1dce17842b7829e88330afc3bf8045091a148c97e93d90bf210643ba8a6a883310f42c684bf1032029c42c85970b321d7c5a18afd0e6a0ec470683db0831148e15f81e3091a1dfc0228b5d10ae1b9c3af86790f26148c0928a6a876f0afc3bf80450e0627744518619076e17e42c68726876f277430c877f25fa4f644ef858b076e1c9e21e8f5a876f4d4ca1d8535076e1e7a381c55b057e1dfc022848d03c6163421e85b7024a1e2c5358765097e509a15fc415113d0a7e09289b083df049c661404583de01144124215886225aa0e7caf3053e255a0a9c971091a24d2022c045000207bc15f893513e6054c9ff81ad042a09ec4f68439039e4f9222dcf9720310afe0f793ff057e123410a8045000225b40308153035a09ec6b38451886a2ec215fc1ef27fe06b410a80450002054c4fb8bc712e20184000897104f6359c21c8bb483df21ec03281ef008a054c15f8e33071710fc000839504f610c449f42bf8002250c6a48e3301aa360c71e80b30816163c71c84d714a10a7e21f8ed8849b118443e41ef80ca38dc0328045000207bc126848d053e41844bb429f891a38cc0008d4900c238f44c583531c561ccc9f7424d808a38cc00082751a9240bc2778e3908d2116c71f41ef808a38cc00081ef02a60934246895f258609ee0008839223a168c1d8842d01f20f4406583a5005509364b0843f16a907be97e90610729073e43e844d13e212c43d989e8829310f415f4045808a08540a486f51c6d052602282151c6e01140d68153042a04c47198a0f1165011603280450292281c4488a088293011413a88a903de05243958bfe829322a40f78e37115207bc022824d029222a42c693eb10fa118c228845d0e1a19b4a2993f0829309d424681ef18061c9c9f5887d089a117443c8ee4808b22a444d804503de0bfc5294045913638dc5218045149a054c0988e33141e47c2022c89b115238dc521838b008a2a8c4448230808b22a444d8e37071612346a48061135609fc0a480451486156c62b8353039e38ac38c86eb0e06089c14f82051b46306413d8c3306d62b5445688ba871722a46a48061008a226c71b8a43194e26bc1c588bd09ae427c71c84b1194522f64568adb1177029c6c1438b913622a46538e37148632b445d838b097a38e245dc89b195a35248328e3d1c7e192422d8e389137019444d48ad81c6136a454c0651c6e0194451c89f11361dfa44fc89b16a522462c6843d1dbd1dfea288b588e4f2ffc2c58c028cd738441238e488cb317b407745e999524faa299cd130545116e233845b006238b222dc46708ba38b471a853324b21724393877f0bd219141b0889085cb0314098427f995238f20a9c06522c221ec0a982e508b61964000893d146209fc257929b087e1eca32cca3504fe15cc118445b84fe116c0008d4920720184246899488b728bc172857307172a8c174c45d10f9054e1c58b0307160b949ec84af1676274459b81e30cd6505c599876105d2054a1c5c065008a0b9471b8a2f0716116c43e8aa30ae6176488a90710a6a17042df8659040d054e0a98b0e9137163471e48919a4638aa412c2151c6d0b9613f882505ca224471b466b96762c0c2f0866b1641224651793d915462226231887d9f663e0423e847f0aaa4b3a172c8250a6a15c42a582e510f7019471b42e58ae64f644818841271e0b9417f8c1290d30954098484180022102412c0651c6e209403291611083352471c8e3309de28c40308994904b019471b8065000215cc71c823120d2320a3d7c7af1aa91e6e724829d1d191dde6c1824b27d5120607f829086a314dc7e2426f8b1a49e202ac35100aa3b12136cb55088625820e7d3c3071e40fc65340e181c2053e1c28131904a09b2070c14f280e4abc18981310c1e050c71480e1090104c618a82b1062a0c4c0a78083000209bc07280e9026243643cd8a2f22961f349858e7682630c54189814f05c22a94041800104de03b40748915255e501c02d8131007200ac81482570b0e073c0928bd121421314340802f02fd073e5178125039d04c68a58001026221045e84131a2961ddc91281308eef1ddc40d41cf839e39223cdc08728c21e6c58492f12661219e6208561187d217621e84bd19110b8e1ae82e2909f433c420c4c528b11f3674587cd1b1d1ec600080b0829f2b740a7831486631ec41988840907b00d490888c2875f1104649414f829e02c40a783af04d91b964a08268875f1b941e68313029e0ebc3bb883c90970a045ef8689155a08d49b285a89093212421f843113112126623898a8c17182c1ca48419b823cc42078dbc9063170c7e888c88dcb20c40fc8313029e1b9241ecd370b3620e401b9045054e095c37890fe90671bc42d4483184ee053e18a82b1029d20a61fb8f44829f0c54092814e8f9b092c72444a79cfa36341258e46894336dc710414f81da03940a7807500de02ec272802b012e07541d7831302862094119809b012e039421480e900021ddc233846117a2129c5c384a11051053e05d807500de03b407280e900020ebc137914b029e2024272802b013a20c418687cd045e16a41f34831824a))) (q (q (ReplayFast.packedGroup 6 0x3fe430682dc843f017c71b87af0002087c6938e7702621054453895c855f12bc818421f8ad215ac2df85c1008a017c71b800110720f44098879f1b46212c7fc826920223e7c1e2855f002249ea0e0cbf7049d017e0e0805f25fa2a8c2ef845b0a65017e10f824d03822a8c6d185df00be11949ec851f1b4600143cf8d1e843f07042ef82af07aa3e5c12f8533043d0f562ef81c1055e3e041ea93d90a4614ce29993f088cb1e7c9f842af9546087e1ec93d883830abc29a805f008a053c2e085bf0d36070410f846508b612ae15b881a88cb28bc2b492fd1b8a4f9480f85e4843f0abc29a805f000220e42e0814f0b7e1a6c0e08a2f0ad2093c10f84910b020f4423283a5151a006c048942d0c1612ac4438e33082a45ac3148c988b0340b4604942d01a23e7c1fe82d50aed12467c08f7f07a2006c546445b84be04c210fc2af0a6a017c00088390b82053c2df869b038228bc2b4824f25fa01149f293eb08b61e7c248821f055a0b5c0e585a9026112460008395203e1884098445b83824bf402f93eb055e000402285d525fa4fac9f2808f151a1e320e0c1c100be0abc29a800110724f642ec83bd0ae2181c2a592b5108107060e0805f0b820abc0a785bf0d3614d40008839008a15a412784910b02116c40d888d0f3d16060e082af0a6a017c00088390b82053c2df869b0ad2093c2f484908383017c2df82af0a6a00042c093d9209615c40e093e50a96072c21689908b030abc4448131055e14d402f8001107217040a785bf0d3615a412780451b461604134808b1171175615b8cd48b03053c000808f04c21604546865707a21af42bb42af80be175415741279072049409381f7125518867cf838b8fca1052157c2af07160ef22f4cda30f3d0e2e02f85bf0b82053c1578001107201142b585690716093c2ed82b9024a0e462b58001107215a41278391100218f41ba43918b7e170400088390ef21e7a1c5c05f055e0e442c082a32742052c1c584148bcb16fc0008dcd0c16349c213439180be053c15780450cae0e44307879e872300041ca92fd0b7e04941c885831b9a0294693846708c2109c58984a50c1618846e94391852a206c15193a10556052c06a84c90c32293c1c884671055177e02f85d58002091402242af80be0114000824500be38cc20c93f10b7e17040a78001008a124415793d90baa124c19587a5053d175651793d927e220e4303860f0a6e148c2a4c77b0812360a157ce33083216fc2e0814f000220e42b58569049e176c2ea8125055e177c5ef880106e90abe41c8607055e0e52248ce3327e2160c68e42af9b0603546a4429f9b064f9420793ea848b049405940f1846a20ca02fc05f008a0abc2a48fb7092211ac078405f8922091414f80c30a92011415c828100be478c30c861b1d2d15263cf805e8a47097c79542458a46017c248814f008a1e7c13b813104ce0994107854901d609142b7c1ff055600ec2728fb7125e00aa2a4c05f09220a7c38685328923011414f805f0922152429a904728764fac1f9821f2466125c3cf45498a6a15b42a49047055a0b643cf421f906a087c60e44918922148e02f829f0a461bea2a8caad05b11246022805f09224d4c0a78551057200ec07d879f04ee04c410782cf01d6241a2a8d0470a6e4d4c2b98045055600ec089903d0f3e04c41078fb7005624bc1e84491a08e14dca1d8491103613de8ef825f24dd124614a870d0546132430c849089e300ec370918b03910fce9f583f3049634ec10f8d7c89df04c413b80c504d11246155839189921b641c885cb10de1242264cd9710da3862248cd971b0e35646c0447d9546030c71e8ce7048e3812179c4710ae508c6098827701c609a210bcd0f09ee36aa02fc05f053e2a8c11880c3042e38f213fc4271f3e1542118c05f053e2a8c13f8045056e1c349f881a10ade0f641188a3480bf011409282f300be11f47168419007602d404884fe88fb119c8348e388833346c71e4369834200ec90642e981de09da13fc29f04fe2a8c71e82e90186085e68d82471c0a1d6412f8ce70a22091410b42e9853e09fc71e805f1546123438693f122ba0684551848d008a0da4719856f07b213bc2788abb185a1244971427f80be0a7c174853508d209fa174c05f091a38f48ae829f00be0ba4224857305e611f41e842f3853e017c20c82e98a6e119c13fd04727ca13bc71c405f882a017c14f827f149a0bcc527427f808a09fc2fc829f00be38f455184c90cda0ba42f244c980be0a7c5518205008a0cf4155836d0e1a4fc42b783d9145e320c94d8fb7099115be230925b10fa1cbc1eb8a2e89931324608405f80be14d42f485730ada152c2b783d08bd3017c2fc804480bf18b45268a4f00be29442c585e90c323a6222dc25f08b518b602f829f0bd20c240a58ca71956162c6ad45e980be09fa2b7c29f0a6e411c2f4447d853e11f401d881b1c56339c3bb447d808a0ae407d866d08ba18b202fd353089250ec2b980450ade19b422e81270226105471e862d0bca017c23e462d808a0ae471e85e507723ecc31982f1026117962c68a428adf0a7c1db8415083301142b99353053e0f442a584190f823e041558fb688330a7c0a7804514861064291c58d27d510666048057205a3fe47cf827719ce4fc404880eb09ca049c01543b78ae60e9429b856d0a92) (ReplayFast.packedGroup 6 0x1ac7b790c31b463eb43048aef203e121c5c3406b95ee1aa4000895703ce09842b58569107216fc2e0814f0ab62b9430182ef071e1c643cb8623090e2bbc08e810d0c4a03c4127405f801e0464098856b000220e42df85c1029e003c02f90c3161a2ab407d8235052d017e00780011f5a04c42b58569107216fc2e0814f00d6030c02f800706de08cc11a811d0d8204cc26783eb1a3d03c612e81cf027200ac02cc3b900b1030e20c80070236042c15c82930bb603c4127406b84c215ac2b48001107216fc2e082370d3604d402c83b904ba093a016c11f06de04744d2401980d615bc098829f04ce097c00c814f001e402c016803f05e214cc0c9821b04ee3dbc0fc92c50fc20efc2a180c285e3093446d421b801e00b401f806b0ade0a7c00c814f2016064c08c821a8327111c0c9421b9f0200fc098826704be099413b92a9219a086c01185130aaa4b143f08c0709e2047c2358299228e0bc4199402d80d615bc098829f04ce0064007802d026e3dbc80e827705ee236c7db860f0c4a047c801863516da0ddc0e880c285ef003c0168131053e01ac12f8137203a3dbc241428785ee310417f8bdc805b01ac2b7829f0032003c7c08119050e00b446d88e5037607c443e885f023e1a2413b8bad14f22ea45c9896908c611745d38b6d0e961c2c25a835510d50a1e007801900d604c414f811904be1244299803b002e402c4da8091050e13fc716449182620a7c12f806b090702cc299429f954601ae00c800f026201ac825825f0a6a120c248829f272e38da14fc00f003204c4035825f209614d429b848309220a7c46d851f9f6611741984491a79a4fc426486191882047c17b4483801e01ac2a691d502c607ac00c857307e70004059429f801e01ac2a691d502c607ac00c904b0a6e15cc0008f7f25520a1c6d2406b803215cc000800f026233942df85df04d24f9403588f11ede368c58685371f5a236c2a483f3019b0aac523406b801e046400c8573001e16fc000813119ca09a47d6805f000e0a7a00cc06b0032053c007900b019a064c2ab83d6819b01ac098825f0032003c13b80cd08a214cc7b7856f20160f643f981f9258a1acc1df80c3067205345c784870afe11847d944519ede02ca066c019141601ae5518019829e003c80580190bbe005c0988265207a097c2a6819323aa09dc0b181eb00d60334228811f1b4e045e17b811716d5114600b85df207a17042b5854d0aee02440118cbb17be434414bc11f0e4503362b585a9279a15dc0488cbb0cae20041df406b8262177c12f8f7f25524f343a38da68033003c00c854d2016053c0c98277019a447400780190a9a47540b181eb2016053c0c992a900ae0074098903d04be170410783d103fa1d1c235806b023e2484259406b823e23d414b806b1c6507f613d93f0819b0064007854d2016053c0c98277003242dc2b58f7f001e15348ea816303d606f4805814f032607fc8ef80cd078e38a445380b308a2047c360846b08ce07f404e875b0cae1d2c168821d052d11469f893a108d6132430c9154819b00642a6800f23aa058c0f5900b029e064c0598cec808b17042a681ff1f6e183c2ed8bdf023e400a00cc00f029e04c400c801b026a1c84066857700b2133c13b83c70b7e1b9200cc00f002e0064098813721862c3480e81630d22182407d8277037a15ac1348aad039e08d4015811b200500660078131029e011429b801904ee4ca480e81f1018a306c1f2c5ed09dd00660078131029e16fc00c81bb039609a42f683e48033003c2df80010262005c00c8163037a09a47d683e5853e09ee08f8006808b003c13d8139039604c400b8044846f14d42b485c10b7e08da13dc00f0262005c80e801902c609dc0de85bf27d609a47d6927c846f1a6c12786c1039f08dc13440458d8201141e8405f823e003a022c54b078a1d447cf809b04d1003e02f827b001e017c38081ad27fe1bd413b8131008a017c2868aa304ce1cc44598e32824f2bcc52c8af915ce435434c400f801e01142b7805f0002003c28681ce801f017c0008127008a1c040d6851f001e1434719400f801e1142081c10317890ede4599282874b452c0984045808a017c13dc50d1c6d054e21680cf216d049e0a9896c808b017c3808045078e14dc02f81ad27fe1d741d283b700be208c1f28e29000216fc2b4827b0a1a04c43788127053e116c7bf92cf0036120c1f486f8824f49ec2488268808b017c2868da5024e15cc02f86f527fe06b4411814f008a0f441dc83b10bca3e0401d8125125603ac0fb45e591664f92093c05f0a1a369402f850d008a017c0d693ff0e020f441dc8001029e1f040938f808bbf1ebc71b41a1834202ca2eac537208d087e05380a51291017e02f821f1c6e1bec2c68e8a8b0316bc2c0452392b610fc59b421f80be087c22d8523279915be6838e368a4715bc02f85228b5319ac745456f808a087c02f845b1c6e1e7c0988265000220e46718e8b1cee38441238e4926da15bc01e918b03aa394412b456f82621e7c10782650b4a338c2b783d0843f017c10f85228b0303441344523877a38da1eac93312c20c1c4ac421f80be38dc3cf81310b4a148c10f83d707aa09a43e681f9170e1d2416c45238a46087c02f80451c6e00f4098879f0b4a04ec3788269011e07e41d64523843e0f621eacda30396)) (q (ReplayFast.packedGroup 6 0x1c00c80c280a72bd42c48af88033006401480070ae6000435b91270ed641642868d691ace02cc69e4019800e0064098853700a609dc994814b0c560732029c0070032119c86740198052208c104850d1b4a001c014882304120f442a58131029e006401682770ada07d48508bd1018a14d4341805304d23e0402b806301522fd2031c81d09b6051415c40538052208c00c82770cfe04c4062800703ea1124a1d814f011e48cc02980ab032a3dcc30982570066201a016c0010d6e41640594029800e018c0168029224e1a1c13b402d80c6001c098802d008a01aa016c0070262018c016806b829609da016c06b00c600b41de93f0805b01ac2ec80070d6e3eac0dd813104aa035c031802d04be049c3cf8bf305ae2ab4191853720223732093c00700d61adc82c8063029e00b486c8375065619a42b885371b4901ae00390d90ad215ac00386b71f5606e482c85bf0262095406b8063005a0dd45ef868900d6001c35b813120b200b41ba90cf00c608d41c884671b4901ae10e846480c700b400381310032011413b8bd1034e428433f911701c607d40a7936b103a17b40e44041808a09da00cc007008215cc00080188083001c020800121422f4434181a7039a0f4401d845d21221cbc1b482308083001c00cd291003100b6016800703e600a402082e9000e449c01640418176001c0168209201601ac0f9802903aa04d446592690082018c093821b0002213488b854703f9086e8938276824f07cc28190510d0650b409383d6841304c4805806b000e07cc01481d5026a232c7bf8f1d04d2010428182e8837f04c40a5c0c50d0d00b6016800703ea13f42698007005a07d47d5867f0d02445c0df800103fa01943cf86fb130216343698f0d1e2a35c4112814a83fb07f4104891b11063b02104c47d07ad07f6492826f1d8106fe003862b005a001c09880c503ea000407790a10d0606fc0e6c03d0baa02d40478230837f001c0a7802d000215cc850868328760f440038131018a07d4077936b09fa00042628d73085622d422e85ed10fa13ba016c007005a064e89c82768297186c0a589dc818704c4022c6b7217100b6003801908ce1314059881b239e373200cd0cf04ed003e5748ae515c620ec5734007801e0464061833d008a00640038af315ea29643ee8ae8800f04c412a80d7001e011413b901d027204dc0f8872101860cf40038019005a07f403180911f3e2d0409383d704b23462016c131001e011413b81f1018600a401640c3808a003c01480c3032609dc4f7901d09de04dc7c0842c8327030c02280070032003c13b8721203a07c409c812707ae09642d48aea824f40b43fb84ee818702ec022800f005201049888276808300a4020808f03e2018a022c00f0232049c02285a3001e00a400c8193039a04c41348aeb001e01142d180c3003206fc5848f8110fa3edc30783bf023e18d47b241cd8326049c11b4193824e01142d180c3000e003c0148019201640147e881f9258a1acc09882691f02086c868881b06722bdc69c831b12e9049e0078045024e04c412f8193000e168c3f08ce88327001c007823f00322bac0618193001d01160078119026216940078029039a09a406180070032402c1049421008a08da0dfd3cd27e23da47148546808b00040fc92c50fe6301c3598045043a06fa11bc0c30032206c5754209826216940078029039a09a406180070032402c104821b80024b143f983d70d6608747c042098002206c579895715da296421c8001258a1fcc19c86b315ce247457c41cd8262097c0618001000e006400781f90fe6430c359812715d633a42538419023e238a093c00700021fcc359813104be003c0fc90c3018600641ec8127037e33a40c941bf95e62bdc5748a5915ca2bbc57c82ef26e1064e13d8418824f118480640f18b460004a1690cc8187003c08c8001001e433404880290082001c00c900b03f24b1409887f30b4a1acc13481c906720c6c061883f180e3da459b8b210d2e40c2061c00f0002001c1eb84511f0101ae0df81cd02c5017e1078130808b4e844ad8b3108722cda020c2010076023c8ca81330aed001e0078029000e15cc09882770e42407409b81391efe010413493290fee14dc1e84041801e001c13b81f10e42053c0148658800f003c0148019000216fc003813104d215348ea816303d601048258537008a083c02f8b091ed210b4575895b16622cdc5308b2108720d6468c405f800220e42df8fb31c52508422e86c1285a0cc2022cf7f25522bac2a393f08083003c00385bf005204c4134854d23aa058c0f58001029e156c00c856b00be01140358af315ee2ba45778a59090e180432a804080d7003c00385bf005204c4134856b0002170402f854d23aa058c0f588392016047c059881b04120dbca0d82d117bd01162df804480bf003c2a691d502c607ac00c8f7f1f024aa41e8824d03fa2bcc57b8ae915ca2bbc17784871b4d001e22d8006805306f483740078002003c00c805f000e23c47b790c31b462c3429a8fad0d123da471b80cd0f9a33d43cd8127092e00a2003c05f00322bac007805f0032001c0f5825900d5001e007805f0262176482e8001107200647d6806b023e001c20c8e3306de08cc3608f6902724eb44c8406b8a8e38da02fc0010032003c2b4856b0262017c5798af715d2) (q (ReplayFast.packedGroup 6 0x9a21f1cab7187a121463c42e583e203be17280ee879f092c6c941039166040a11ec17904790ca67b48c810ac2320a17fc8b1090e2acc25a8c6e857f17bc25c8bfa83f707ec31e417f83f6194c0ef898a815f2d4c2c48b56803320e400c80af079e057c1ec815f0d661eac2b4856b100216fc18780b707a219941c1877902fe447417f417f821a057408c86b308ba197433083910a9e0f1400d803307d205fc19482be879f006418a40af815e00647ec40af803220e41e785690ad602bc24c830f058e17042df813f97be0bda057c019062a04640ab815d023a04fc1878383015e0cc209fc019062a057c1e88119224e0f3c2b5856909b220e422e85c10fbe0e441878383021a04740ae8157023218ec0578657059604c4461813f12810bfe1f186c0827f1e7431d813f07be1de215fc7db061d006608f8018848f17041fe4019824a006209fc2bf027e3e7c8c8401985620c4c059851f01660a9c17f80e107a20ea42b5856905c220e432a848321b2433c28184c50372473c57f8dc3048e350400c8e46890702cc916855f035a4bf41ca84a70c6610fc0108359090519560598dcc85ff0bfc1ec465383f618f451245dd87061efc1f483e70596073a241cb2918b2313c4c58483144910762ee8eac80431074010464f880e350a18dcc170fae105c6fe413f8fb60b7c0e5813f1a2a22d2123c247080e107420780191a7d091e01080191a861024123401980320c6a123cd751ac235ac1238d5e8b8b1e642e2463d83ce2f5a26dc4db11e918ce21f8ad713822b2403087e68b5b18342d643f7802200741da42fd87ee0bf2316ca13143d17be2148a9081b302f406c43cfa6020f3a10dc21b160908ee11d85ef14d912462488ad315b212dc56746298afe0a7413a45ef897e2d5a2bbc8b507a1006600c80610aed08861108e7a88f730c421f857687ef11ec1fb42259c66354c1128e7a86c710fc1b145df8bbe193a251d2a90945124625f8490899b102c3ca422f82e608ba123c2470bdd08ae266822a8c471a94a0a41cf8192073a310c2031221187e41c800111e5182641c800110c5181e1928cc88a7b0c0c29e460383fe24a22f6c4e1101917a634886f88a830c142a045e583c623422f1cb4f096a2d522efc30718150ed61da84f086bf20240d4434786be14741a38a988bb708fc16d45d789722a022ddc7f90b010a6e0d6829a8acb14745ec856516d516de052894c8b57230c13942078d02081a11bc237087e24da14ece331cfe0a7472343cf879e0f6402690428b532b5c25c8c9e8aff3d2c76e86190c363d62238c47107b10a3625f84b115a103fe07f828c8923130c2484577931e253c4c2834312a915c65fc848b141903566d980d51add0bfe17f83128adf05bc04e4429896212fc54743c38dd210a42d583c28adb299c535848714c509fe7c0827e889f3e7c604844e8ac7111442245538aa6122c2b18441086a325a2b1c9af0866268a2a9c553088210d46474553934e10cc4ce454991021ba207ec0fd11fd150e00b882c8a5f472428991ca8a4f005496e44ff858e0c9c24944f1888e10b226dc3810519133e2a985d6892f0dcc1c08496894720e48da8814892f075440f84928463065c118449189723282241c0610da911f65ae8b55098229aa23acf6b088210f44ca44658d52187a22cc2a70f3911565ab8b2f16ba21544ef4451a20610f4634444f8852109c06788ee875f28541d74449987e32241ae8ab8875f0ebc4cf84331341111e0658852880b07c42be80ee8517167c14543f990ea0c3a1b0c15703a9066e1b08e468323066c0c881d487ef3c7c1fb8dbe87cb095c16f43d58b7611b21dcc74f1ed9019e556806686d30da49e143919f660c3a082c10509450da684585b686c30fe473f429b9c923a3414d8e22840f1a243488695040d0d2e8a58f810b010bfe18580e0822f045c17f413588ea312c18481348673101c1fa8eea829b053419c8c5b06ca2aaa19cc35b06b22b62195c6b30fe90bfe5748af705f62b8a05bc0b70ccd024e0498892838317340e042f98d7e433217bc0fb0e450a7e17b829f136d0bde1ac89a88473246c11c42f192a6158a142c2850aa107260e483d485d317e43a541d38696074a10dcb2906ae2d5a10cc21b15c6086457442b99792316c1a08c34853f0d6c4e242979502252c21c8a7a85273bb477b83fb1e090a1e4ac928b12bd082e4bd820b12a109ee8ca8d2f24650976341942c84b3113c20284071eb908fe0e586528437086c5978353161508de11f8259046e289212cc30105f2316211fc27517c20c1c503423785f6293a118c111031a00cc015422b88aa494210dc36106b62c02104c58f0c5e08aa0fed1b5266507362f885f5049d02be35f80ae8393072418185e2839324ec1828946826b11d450f4127850e2c8458182fb1675018e8df943080832d5459482fb160900a64ae92c312bd00663948c2f14560d0c50d40078052049c5758007008207d4093806300322a8c09a81631b16475209ac01900c615bc55180070082049c014878310fa11645e84041826200640208006824f00a4411814f00c6006400380c3026209dc1eb814b17a203140fa90a1007a14bc34181d500660f947c082110286149c12b406b8e8e4ae2031c06300d609dc0988029000e07d4882814b17a2027c26284d30dc501ae00c83d880c7) (ReplayFast.packedGroup 6 0x9e01389b300da09dc05c807314b102e601389b3224e0372039c15114ee01cc01389b300da252c0ef8a810d621b6c06f80b914f62a14540810514f24bac53e415182a229da0efc027224e26ca0dac0f9023a111a039c07314fa06d4540863f020a2a120dac0271366194c0ae806d0a0609da082c487036901ce02d8027136601b453c807315060414a3a846308c20064003410580b6001c01389b3023e29c453c83b114f62a140398a83224e2a04354813914ee04141c2869507060e0453790fb14e629d428e859d202e29fa082c0271366057453c8073150604e403682f900da04141e38461083d041600c8469066101ce5428a79004e26cc312805b00da252c17d86890d2a183c53981f31fd23dec0398a7b087604141d492370e721e043428a58820b29e401389b300b651d423083d080e7009c4d9811f0272077c40283b11102217c21794751f2211748e7810500e6231a0f9c6a7004e26cc09c806d129606f40f98a7715020bbc22187b310261c7438d86d107aa16f453d43d58f0e009c4d9806d129644c420b93d085f7009c4d98c07075201b44a58a7902723ef453d92370e821c7c542811f14e229dc17d8812836b29dc52c839d02a30c14542402782a22a1452c8309004e2a0435483d503c613e43b08797036a2a0c2b08cd70cf61e9a0dac02715022a1435483d503c613e43b186cf14b20c24000894b00c206d487343d5804e2a042468a8482a3009c06ec63f1501009e013894b14b2018453b830303c2037453e812f07aa054436b8719071e1a9486c8a8687ab037453e848b1509009e53b80dd14fa000454186af14b20c0c23687190f2e009c54240dd950a037454186b707a9037606e8a7687ab42844a58a7914ee1aac0ef829714f602f421a87bd14b103760ef8a79052e037453d4297876246f4430842c81bb0c1c0f08597052e0374543911712950a5e2cb843310c909c618383d483bf29e45428271083601b40ef8a83224e0a5c5408a7b0842252a0efc2710d06077c8288a8083bf2a14138841b14f601b44a5843b0841037605e81df08660372138c65915062a144d985af04e229ec34185932142252c21a81df017a29dc06ec307272649dc38e86d10e7e4a8406e4659950a26cc2d7827114f600042d2894b14de43648678a87098a29dc21a869f14fe0c1c9a587b888371a4444a841a8b5f2a14540848d0b5e2a0c2d1865914f516be2d7894b0886108432e45af83c600045418a8514b212342d789ef14f516be356843721061a1220dca7d0836168c1388a810c7e2a0c5428601090e19744a5806d13664aac3b08a590f2e15841848cd684e31a0c13890a1129509c62d185af04e119561d886548cbb19840ef8a7b0b5e29bc2d18a830d4e1974955466193663c7454089b314f616bc53785a315061a9c34881e714f2225453e8487244e19763d08a588843079c05e865d091a10844d9465da44e1da438f8a771bb22962210c6a90b261a442438a7d201a301c22683a914fe12c421046598002252c35490e500c2296232ac6830d2225f20e3c1c708f1194e02d80068c7f10f421f8a830002252a31ecc8123fe30fa319c6330d5a4bfa319cb530d4e2d522bbc57707b117be074919b19d9178e1c1879e8baf01b407045c58e7642ca2d4cf491e9914060418006822b131422681150a021a2497c4459856211622bec4bb21ed09be59591ff16a5014e13780528acb2ba457b89c710aa2bca2afc58914ad0cbe03688ac83231f441978a9e824302ec347410f83da06a40878121032114ae0368001146610f45184529811e448a28fc3591891143e5d5843d175113a655d8c4118fa203c64544e7987e2ae463d880f19110b165b98b6b111e2de204bc2c5012e07521fec06d000229521bfd32717390a3614685a8865f10dc197837f153a0d04554437f869a0d6460f4329897e0ff203cc51d00f20ca42b24361a33a2e820d2c18f06c106460d2837f0321127e16b877121a10f163a2916f078912664738e56868f0d1c62c44818bc629aa1e0c1ff00ae00aa1a3cc4b086e3172197cb9514f60d0c5c442e584ce2f8a04bc097065e476c240406d823201b211ec43318bd07c65608ad483a32ae421e8ab680db01b407481f1000d06c60e881b083e3055c0f8806d023a0c92039cc0728ea118c589406d847a02ec2be834703e21c841728073047a02ec0a787c7026201b40aa86c8836317140d8423d85ca08f40728349829e1a320bac00102e908f608f86b906de04c411e825501ad0d1e0af82e486532e141a48a7685ff2c24134858127190a664938baa82eb3ff42284079868e1592036c119023e1264072814f00da119ca12406d82ea1264036807300f24664287850b0a12141c000919b08d6055423384610d1a1f8c11e849f20060a6480683c128e90a668cf83c309ce0a6471282ff0652399c73d8e8318c639c2273ce7718d6515c71b449982ea001a15fc2bf1e010e4e1c9835b06b22b7a241c14f03a910a643480d682eb04640ba44058a5614a474c43fd8bae2f0215fc429057d05d60af81750176101408e815703e20c960a78cb282eb119c0af810d023a047c23581f1240a0dbc0ba838104060c943e484e882eb0ff4071817487fb101435c820128350fa68bd9011048218fc2524175829e04c41b784e702f20c3c3ff837706de48c44d2817519fe))))) (q (q (q (ReplayFast.packedGroup 6 0x403686fb0d5e0c1404e83e10fba04d41e784150b2e16e4263855e845b1c3c270837b0f3e18c47e68f8b04f208b4157823f07b61e24282841521b2295a157c79f0bc60b840ea82db013217fc227876d0b2e04d2142c06d0c1e3edc0a1864704f207543d681651012292415789c282d701b403a806f01ca03b407480870276073c03280010df61e7c2f182e102d6273c14289d50c1e3edc0a1864704f207543d681651012275c4d882af8c620d0c8d286ef063d0a16000806d0df605ac4ee86a7139e01d403780e501da03a4043813b039e1e7c2f1846f09c21804098825f04221434142802b04ae180c5bb82d913610a164e7834113ba0b544d8856f07b60abc4ef858b050a165c4e983e10f52275a157c06521020db420a92fd055e0d7a16ac9dd0d4e273c0ed82d513a63e7c1f082d9890a275a16ac9cf06821b1a0b5c06d0a1a0b54036807500de039407680e9010e04ec032816b069a049452f416b80da0b540b581e303ae10543158a5e82d70b54596806d0f3e0b640a18b250c02122c270808700021c340e7807501d208fc1ed825700de0394076813b0df616340b58b2707c22c8c1cd8597098e0a14597416b8b1a2cb4353816b0c620c8452f862b082a10f4258849c86432cb424580a71ec6062c20a9105165d0b6603680010df60b5459686a700ea01bc07280ed039e178c0ea817710122c9c52f858d014e062c7f58b2f222e105216ac06d00ea01bc0e780010df60c1c35782d502ee20245a78a6b090a143216ac06d00021bec16a858d0a190b56036807500de021c286806d0f3e03b407285e303aa050c16782d5039e095c0f080010df61abc18380e90276019417083410e1a3df42ed871d07b61c4c1908b5d06aa12bc1a7839906da0b621aac30700da431c5a784c725fa14f21a7c00100da1bec07480ed095e0e6433782d9882a120416c83e116850c86000806d0df61abc0f083411efa1c5c3c987190e9a1c54183879f01da03942f181d502862d1c270831700ca0a542f786450c5e1f2c190835511da3c5209dc06d069e04ec58e8b15060e273209dc06d039e019400086fb0f3e178c170828111b2075497982d50a1a1c3465a85db06760ccc1ed8627067a0d9c1d5841b165a2cbc593813b14bd106e1838ac516ba2d3c535858b0af90eae4e789df13ae26c42c584bb0ff90d3e03681cf0bc608243e3806d00ca1e7c14080010df605e4286870d25e602741998cb507b60cf41b3820104660c145628a57138629242c587ee846728a451589b7144604ee353813a84030c0c1848cd318c23154350813b8b1612ec44c408780da073c032879f05c201bc03a813b005608cc10080870413082418183091849082650c8305142d021e100807505c201b43cf8065027601bc0e7802b010e368c00086fb0bde0dec10486a70ac20c24182927f0e0a28843178601069e1db43c085b50b1614321a7c3050612165c2cc813513f63e7c1f085ba84130804043806d0ede0804036879f00ca01d4170813b00de073c0158233010e000437d80e90c5e14342c5834f04120c0c1d5862b082a48f421e90bc87570dd47e389c285b3165c21b87e884130b84036879f1b46314451480e90a1a0d3c00086fb0b16019403a813b00de073c0158233010e082420a862b06ea3f1c5574209869e10f42448208840301b43cf806500ea0b8409d806f039e00ac119808704022d7416c8b1c846708cc09842d980da277459681e105c21e7c6d18b4709c2000437d86a100ca0a5431783451efa1c6438a87170e9a1e4c286858b0f960c841aa93b70b26165c27782d916850d5635083ab0b2a14fc8c24321968e01b44ee812f0b92172c2e384730b8a4bf43158a6a840301d4170806d0f3e019409d806f039e00ac0438201165e0b84036879f1b462c9430084e100ca000437d81310a1a162c1908233162a0d3c142423386aa08cc14086910d164cd2190c0010b26165c2778b2305b3026c26f42858c5e1a9c8c287810f4616d430b86508403000403686fb0d4e01d4170879f00ca04ec03781cf0056021c6d18379060e277c4ea84e10c0204c428685410b1608042778355045a026c4e6832109be18bc25789d3228a165c4d88575112e10dc20a42019b46275427083790d22164c16c82790502273431791850cfa1c54388862303560c7a0e7c0170f9d021e03680650002021c0e7820109dd073e03680650f3e0b840e785190a160a120e7c06d00ca021c00084ef026201b4032808700ea0b843cf813b00de00ac2f781cf083617ec2a8441b80da03a403a82e10f3e019409d806f0056026c04384df01da178c04985ef05a625042fd813d0ab20f521f7c06d000215ea1cdcb2b16522c8c0f1839a87ab093c29281ce804300841f743cf80da000437d8433026a2d0a0c9c06d03250e1634082c709b50e0e6218c3b0fe22a9a1c0d15510920c1401443558046004c11988c286a70b84003432f82be038217dc5ef07964b7a0fec32f03f902062df84f080ff01fc036808085df047c286429781ca22da0f9c03523160f4c073869283bf1a041fc41c7862a4bcc18941a98c723e220b7c52504e504860d4816f024105264f1848d0d5204bc0e38b75261e05220e3c9e3000225940e38b6a82a30d541a98026820b142c283921881bb50242d983ce8173195414b401980020062039c06d04ed) (ReplayFast.packedGroup 6 0x196c1cd4481887a187a239c67f0d664982237c96d00da27ca231c53507de093a1aac03505f5045608a86810cfe0d5210fc0a5004d01260248047043d11460f2932080b3083c02c44438d4e1b2a1cec6ab0c3a0b6a133c26704e5076601381db03b2259a124cb2d073a2d52110ce33044237da0a7c14f049110ee0a792f682d3053c0b4407d829e01f204ac14f01290a5e0a78296821f053c0874097829e025a218c14f10150b960a782e481ff053c07f442f829e13fa09fc14f027d08060a7820085ef053c17b4421829e1eea0f8c14f03e1107e0a787be883b053c3c8441b829e308a200c14f0c050ffe0a7890e8067053c01943fd829e153a1fdc14f0e450fbe0a7869a87bb053c33443db829e195a080c14f02010f560a78520879f053c2c343b5829e159a1d5c14f09c90e6e0a784928733099c8f34385806e0dee814806f20890d8622193ba86bf053c35986370cd10d5687d844d1f910d3e0a7800110721d2c2b381cc869b416401342a18da6009c1508360868f032c347434390ce2c820e0c5a50b9a15ac2b48a11038106962288001132104ae0a782b102560d041878315034a27fc465434182ba0c52194c30721b90c860e6866c8127053c04987c683d7053c0f5891283e7053c0f9404d807201320a9c5a32296054a13dc63504f50c7e01f9208863b168c031946a863307ac18643179e6a48fa184c5df0c5a28fa17fc04b23f601bc24742f9800201b44ed42db83b646ea16cc06f00f50b562eb8276855f256c21a8b30853f349c00c400da02200343ce8aca850b473c3ce901080171bb437e85cb0015013602683c900fd0926054818d04ae243a123cde10816375209dcdd50816119c6f041038206000409d4243811e3b8a11fc23f07ea0ffc7a8823f07ea0fec2338f26847f3cf498b840b08ce3d0a119c3fd00da00048ad4025804a0f520eac01f03a908c60a787b4845b053c36641af8d6a06ba0fdc6910709013e027944882ff05fc27681fa845317bc041421f832e053c45741fd829e07f210ac6410c0d08162d2884a840300ec11841c1817607020f8c1ed1979075600883b4839f053c17c40638a96018a05bc0bb016d017614f805c836f271c0368956835f18dc96d419f843e009c051895682d707c421e8431158504ce0a092c880fb024441c8035094601f4099819e82d3091ca1d4167807201fa03ec07d19ee011c024819e8293205400341458652009a028cb090b02014417f413d84ee04c42d28268827704ec10a896c827710d421f8bb08257098409840ed896212dc5ab40e580da0c5205fc00700df175c037808581d20212043c27516e605245b8407588ce2f42037c06d0a1a05ac0958309017e01b403a806f01ca03b407480870276157403280010df61e7c2f182e102621c340db8cd3035e059c7d9860f1f6e050c2228647028a1eb404c8e2918aa04f431881690936100463084d1082906be0b5812b061206bc1e74167817e05ac095830918a202fc0b5812b061201b40e7806f00ea03b407285e3040a07540bb8c5501d2021c09d8317036e2e3c66981af026a000437d8167082a0f741004205825605ac0db8cd300da01d403780e501da03a4043813b062e0c245c780010e1a073c37d879f047e0f6c10081670829080686c8bd1098a08020dbc06d0f3e021c000870d02d606bc09a812b061202fc03a806f01ca03b407481cf0bc620240ea814318a218ac036806500021bec20a834703c6122487e858b083a0db463041af82d604ac18480bf00da01d403780e501da03a4043813b0aba000437d842d0e62113c1d48c51025e14340d7862b082a078c24485e5087a19ec85641af80da14341ed8309062e019400086fb0f3e0b846698b8f02ce105485091170d0206bc10041678d5a12247b1412b817e05ac036807500de039407680e9010e04ec03280010df61e7c17085ef1452158409589b702621434386834d02ce283c7cf8a21036e10542438eaf1bba09247af41b787b601b485091170d0208cc0d7c3e10c8d059e043806d000205ac37d80bf1452081402d81350866158434287850dd608a2095c06d01d2021c03780e502d6000437d80bf145215842ae85ef0a1a04ac216813d1e6504ae036807500de039407680e9010e04ec05f85ef00021bec0e7816b14521e7c2f1880903aa095c167845b013a050c51086010256288c31885610e0a1a9c1bd81350b2e17b43b683ef0f0242042da858b24fd04ae2b087050d4e0dec1f08135086616342cb8eb31d560c742ba40bf82d601b403a806f01ca03b4074808702760c5c0e780010df61e7c2f18305060602fc4e1880903aa095c22d809d07b604ac52483e1079e04d42cb850d206e1b1c9e081af0e5904ae24a806d00ea03b4072806f02d60c1418180bf138603a4043813b062e000437d862b082a26b481b8318817f05ac182806d060601d403780e501da0b842f1879f00021bec03281cf01d2021c09d8285148a1384357837b234a1c7438a8713017e00ac12b864716ee17fc340860d149242fc318876d0b2e28fc7cf83db1f561e2420a40bf800201b437d807500de039407680e9010e04ec8d2871b0f0e1c7438987150686076c0b3816b060a0c0c17085e30f3e01940e78285148a1384357831706f608b452487ad025606dc157825f19ce026c12189fd017e04d2157c1770606)) (q (ReplayFast.packedGroup 6 0xd7c04741dd887e12f44cd41b3887e10f42588993000231ea0d4c3b3043e029c4b240a1848e379202cc0a100b22d540d490d9036506a602c862b16a9028602c8b55014229ac8408b5d165a00044b081e515ee163c1ad9153206a2d3a050caf7165a02845ae805921b22d52050c00112c202841ac821c80b32bdc02c8a6b097e09245ac805914d613b40ee826d0351077627682490c662d6402c8a6b03ba01b41f4876910b213d421b93d925fa0e945a143e98e3e49ac59643c987d2402a124c00112c201645358af7087e12fc0d4c8511659016602c8b590002258421f805916b200044b083cf165a2bdc0d48b5d06b621ca02cc5b104ee2cb457b83c900b22d741ad887080b30f240368b2d09da06a4156813105aa0c5418982490f6603141b693d925fa12bc090814300b10f26000843d16b106a659684ed15ee0fec13b83c9119e4eec58e833d03510f26276813107f62584596800700b6046435884ed055a4f6497e80df07910fee03682ad049202fc9ec43f782324bf21e7c1190e8506ce1e78b5916ba29ac59683f7036625821fbcb2d06ba42cc38b879317a21aec2628b4e879f2d645ae8b2d14d6076c5aa83cf15fa166437343cf96b229ac5968b5d16aa434c4b0806d08fa0d7481890eb27b24bf421b83c9941e2d0a1d2c0c700de0ec485485bd07a2496c60d41a9977a00040d484ca873b026c68a408f859a1f82024ccdd1cf9009601a80252442012404741098ad204221c5c5bf08c50d4e0ab815d0905059e223802b02ce1ba212cc06f10720fdc16c80950a91081e2ff81f90ab60e720cbc2590b51063685b88ef0b85059e04c848281cf13341c58de2811311d4a35899080fb006c00880e701d2462c1e7407b973a00044b3404d9396119201cc6ab0d4e2e72004c32f009a466c235846108ce25d403e806f0792059c01c90cf22aa3bd47838f051dfa00247814039809a466c235846700fa01bc0c681670792118401c80bb00f6166c04488ff06a63c020c6c11f284a0fea044c04d233611ac233897500fa059c1e4806f0cda118401c80bb0036012c03888ff01120d4c5ae8f070c923c120b3cf0d1e12102c77f407d88d6466c4ba81670096022459d404d809a0f241d2404d8072063402686910d061a2c230807f0036011c486842101d201f4103404d831a00e402680bb084e33bc27884a30232149a0c6c467031a065c130cf13081e36ca0cbc40b081a36d20c6cf051e02105c6d7408f81763eb4047818d032e1884015875704c20eaa1fdc975229a18a21f6c11f07090b6616c807e803f004400f801d26d6233204ac0950d810fa6038807711b10f3603688391102345210fc0a3043d0ece2db8026845308a400343af831e06642414115898a04521c5c4cd1051081e25292510b4d03b6076820716a10c9e1cd832707f50df604d83e9239d09164929270807b04947d8803d048a03ac192920d00020f3429b80071f524ca427743538aa6145451e843512890c8e01e943685a73c14168c6491e01087626182bd2165082622d821c840b155c02b840082ff3d4c3258f5481e749fc4ef8307165d019617082d105a61704032879f1b4600040e48839055a41640bf84150262143428080070ad2016c1e5820522960c8c07992fd110a1f9435882091f4a41049f64323882a0c8c09a84391ced0c8e20a83230872371a191cf4d0b1e1152169c0010ad61402168c2e1000214042e0879f0262083c286845b000207241a984570796416471493cd114e0e2c9d042cf832a02ac054825707fd0ab626b83b300c9017e008801b00be0eb2090c1ed022202ec0608120852f1acc7ef4291898a433a147c6b300320e8c48442898d5609ce05e8450842b486c8c5808b81160d22103c4bd169507c623388a082df34ac5cb41498822101c73c41458d6e131420f41079af619246bc40f98ba2173c1ed4025811e443a00ac025002a3dd2012c0f9000d005607c85f5004a0ab42e98203058e0c54243806d06fa005423840f99eea34e414483230bea174c098849b090e0b4401b88c2804b3dd407c85d3055a121c16982c725b2009414b8006804b05241568d39064603e424382c7004a17842809471024e4fc44b48ba517262eb446d8ee081f304c410187d4804b0ab47d985d30cbe196c71483fd0c1e121c101814325b2198c3ea845f069e09cc1ff8330802b0ab400a81a906dd005629c85d304060094144801506fa1f844748266802b05bc24385d3055a4b643318025020e3ebc1448023002a0c8c29c81490352080c86c83a7028a03e410383b10429051626786110a220fb421383af274205147a98f3b0806374a0b7c5d30a72080c0b740258ba60ab41478025055a0c8c29c85d325b2198c32f865b040607c414882730b5a160424d824f0b0a117c43f42918a72197c2e9820306fa10bc3f08267a336001a012c539004a07c616182d1059e07c2012c5d30a72196c32f81310b5a00920a4c27704ce197c1018149090e13ac2d081cc829306a432d865f04ce4aa48da81f90ba60ab41478323040614d42df83db085e05243ed42678ba60ab40d491b5052107c62e98203090e0b741be82668353135c13b86b3035234e2071c0e303e1131e000883906f9127607480068937095406b85248927098c9ac415582ae055400340f3a7461fac24480f2891f1bcc3b644878cbe) (q (ReplayFast.packedGroup 6 0x14e0088a6905f20784257805316a604bc996903080a713442628b5b169a0d741294011801e01b409c80111622014c2698b53025e09ba029c00f00da04e40088b1116b60be40f080f300a62c6c317812080a701b40298f131dca0d9c18640f381e604e60369081055a2d4c097800f23fd00460088b1b05f207845ad862f068a04865ad800f024104be0c182f88243014c87b401180b205c4036812f16b6135c1b581c7223604c40088120825f049417c8307160e179c1ab8c010c562d4a096c1e1077246ea088cc4106ba2aea008c0110036083c1d640ed83e6462206bc06d0002289c2198a1e818b040c28f816a815f01b40008cb880bf04ec6f240559a7e193c6a0404d809a436402a8181015e25bc10f80b300be2eec03989f51796122c5e684c31bb613145e1880f173902be5e6805517562f445ce84c51786203c04f81be809b01540c08bc5097e013202acbcb004e01543158bc480ab2e7403980af179a0ab44fa805f177611e402a871909621d345e1827b22cd02be03989f5018a0612026cb9d00be2eec03989f5091240c40268054811f04bc183831680bf017c5ce808f028e1bd45e58bc508f2215438c86d71756025c5c0860f02863ef40814097860e04b491f408f8c56009c0eb808f179a2e741bf80af17020bb406b8bc504a6025a06bc4c100a902be5e5808f179a009c5ce90b30e3a1d942718307178a04547d985631785025e08a8bc2811f023c86c8bc4811f2f2c04b8027011e2e0405780c58ed21c7c23c8b9c815f12341cb87371785023e17a8847178612d40474097828e183c5c08bcb025a0bd45ce803921b21bd418b408f973a01568ff80551776122402fc07313e901568ff84ed0c121bd4036813917561ecc1db83b1036a16f2026cb9d02a22dd43e8837f175601349798b8105d62bd2026c2e10c121dcc1e489f48087485c22d84b306de09dc19685c105ca0c3a020c29306723bec1f88ef2801f0134020813104aa035c02181ed001e015402f8111031e0f54003405f83da01b4009801b01520b64077405586da0392007c04d008204c402180c503da01b4000825501ae12bc88d8121204a004400d800f0626083c27783e522c6025a007c043093a12bc021804d0242010488d805f03da01b41568125202640540074043809a010409884af04ee1acc2d280ed055a010c02a911b024a3dc431a82f7011e0c34007c419001d023e0b182de80ab0134257804101da010c0cb808f055a11ac02a408f8262095406b82770086204415685a5015e0674098825501ae023c13b419d8d6601546938d1f162610b420f4197809a01041b680ed0629010e021836d062a06740e84043a37204c413b85a5223608ac41e804282c70ed412a80d704220c82076c119009902be08c80af06da0ab484f9081062a4bf471b40af815e0a5c13b40af845e03a4021c3cf000d01060268125009a02bc02184bd02c603b4594895f03ca2c1402086770c4e494c02c83f7102d01060b18043097a086c58280af1652257c0f2889d008209ac2c78af282c702bc13b91390099010e026862b015e01344b18b57087e2cbc08c804302c6277c5ab8183891a01620b1c1e70d624422057c04d000201b43e180af16ae2d6c4ef843d01e62cbc9498058815f1f0c076804d095e12f40008b530d4201b44ec80af165203cc02c81d50e321c5c3a68793032e45ec58c8651113a049458240f3824a0862026c4af009a08ec5e8804d047612bc0798a6d096e058c53240f3809a08ec26184b905a612bc02c9425165e277c07986ab025e122c18b4163a84a26c424a8329129201642458163052229a20b1c58908823d32026c163009a4364257828b030609dc3598b290c6e20dc17482cd0e960164020839b0bc2081a0c1c06d13b2075c0008b5316522bcc99290a5014e1c7436e81b902ca060a0dcc00116a6429438c874d00da27647d78059032f111422691671689058e02690d914cd013625784ed097e167c31b816313620164a01804d14d210f426e84ed280601644d8844314c611347d98248809b016440180010e96432417482cd129217842438a5b087e17fc180804d2555058e25784ed0b3e12fc0368949087e18dc5308163089a15b40dc845f032d06e6336874b067a29a41b08a5e82c713b403689490c6e058c3368b130e960cf436f8a6914be15b41b041639006475c31b84a90372070c0b182e100b201b44a481e70bc217e464e839114c5058e0b1807101290ca6531811514c90b4e5a881151691096601b8258853742cc8e28504839f01b40ae8157039d02de05b81a7121109ee2228f8484db0c2c32341bf80de06fa124c79f062638da033d43b00cd04fe15380fb03f604fa043c29b010d091e1698f0681fb008c07e40ff8c2603fa0e8c1d1000d08ae359827a840703a47f24015802a381a0eac1e10651007600e81d4827f080c09f421da81a17720f9c137093d07769ba8c8083a303a420e41b381d207ca060c28105ad01a60368312806713b40ee8001006612fc0e8403383ba12bc27681a5036600cc67780c70002120422986ff27022172019c1b309da069425781dd018e08741f08173087607b401982470c6e3e1411580690a2e0302123c1dd0002217210ec6e90d16426a060c0c103da0f5487941dd836613b40d284af08ea077431b85a315261d2c1ef8839039a) (ReplayFast.packedGroup 6 0x99c0cf82e10c5639e426b8127094e029419e812880ef0054038c019000d01ae035832f022101ae71981110b4a1f840fc8121000220e405f850d022e01ac0388077026e09b41c680c903d60efc1508009004102fe73d80bf00b2186c73b4111800e16943f0804502420b84097825f27b601641ec8127094e39ec0a38615022239fa0a3c4a7067a0b840008d8d014a0a1a097c2e10b4a1f84022812127420f64093c39f00162ba457c888f15e502fe9d0845b017d04866c68121024e04bc0078413001504be0978aeb1b1a3fd4005412f800236349d084a7014a116c19e8129017f08849e980be82532564875895e824f0d4467641219b1a1edc000839f001644e40cf41118262098c00a82b302221f84039831482230acc1bb810d8232487a082c3bd00da09dc060c3bd018203fc8938001130e10fc61e40c18a8e0ef409382e1020a04dc000845b218603040fc85d904820f4c0034105820a0b8402493a10366001a082d39715d503fe08283bd00da03fc086843f190504360828305027504161de819300da04142a382e1024e03fc0868305167a298419f90b30e3a1b7426180a30311043664586a503ca064c0888f7d0e3a1b7455d81370986028c0c3918109d230b40b28643050203041048336820b51c41de40ff92b60c144cc40fb819e1ba207bc39f1e5214c429680151ead03ce019903081db01b40708d56806300c41d040cd85720d6c39240398d5e00e45cf40998ff637fa015ce57002e00aa033c067002e395c04c846b00460b4478340999e0a11ac011406788ce395a02bc04901e6129a011c64d02fd005e72b800b002e008c73b404b8096015c1eb4023807e0164033809908d6043408f824d019a03b41d19047061e16fc165802281db0264033846b007e0164086824d04ce03360ff80cd0afe015c816815702ba113c2118166819b0f5c17f857e8133019c230887d08ce50947b4406788d634d402c82670afd013e3248eda802f002c72b8e77002e013c30a8058809f11ac73f40179cf6019c133400b9cae03b40058017009e019e1588537007e039418a811900ce03ec0fd80cd025e4ca42d5406785620c5408c83f90d021a240f88376809f03b41588461001601e429b81ff0baa412c18782c305961f7c011cfa90a9a07fc158804f068217041ed83af1002125a00bce57001603b400b8023023e04642a680bb00f214dc2ea904b061e449c4989217059616fc2e0819b07b62f7c31d81d308ce0afa011c00b01da008c01e84a700ce0f1c2ea83131c52170473b81ad08ce13ea033c5372095008e076800b00f200fc2a68fa900ce066c01582e108ce008c09082c480cf03ec161920908ee0c6407f4023a19e175200bce57001603b403c803f1cfa391c73b80171cfe1184325802300560f3c18f8129033603dc5f783c708fe15c413a4023801603b403c80230057119c3364023802e391c08c81b0802f047c07682a7001602ec29b80170626119c27e90cf0376019a00bc0ed001600f425382a71cee0c4c3a281ac801703b4197813101da4f6c0058e4702120ac422d801704ca04141078315007e05741a983ab005611ac04c8022820b03b4005825b1c8d002e07693db007e002c1538ff7020a0f5c1d3400ba7b60cf4090846b0015048622d8048801739ec73f833d03364f6c2028e7d1c421284325845b1c1e15e4005877d0f1e16442b085ea81db099c1128221070a03b4235811f0c5103b61338225007e08841c2811902b604840e2804f04ca106c289855501da49b4801846108d6119c8bd857f284a0542090c267044a00fc110804b00fe0e1408c806d002e0d241e48177028e048423584670afe05461468e78828f08941f6822081eb35e407a8d6c8273089400a8e7e825f16fc2e0832681db0884076837a804b03a401241098562051a05fc32f1aa5024e036883901a2024c2c040958196428412e8686802b005405f407d80fa115a00ac1510272373403c8007012a0e1400088390b8216fc1f7812f0212160c0a880790272025429a80151b4a464c25582e6802b058c16b8015103614346d24163839604f20a8c079000e02543d8413980f2099a097c001012a01e428040bf80f204bc05f8276825f025403c822881f3003c989409581f202540368079114a001a07cc079000e025429a88eb025e01b41e9919b01f104be0368037263103e62ec83eb1b99025604a80f900da20e423482771002432204ac0f9023201b441c80790a6a0adc32f865b07ba04e40a8900b00e23f8c04a83db0be204ba0a8c06d02320adc07c865f0cb60f7409c8535002a12ca09cc83902620dbc131823508c503e629a811f20ca03e42fe407995ba01cc15a8535061e01e42e982a9058e131c31a8d3880f32b74187813700da20e429a84f30ad201e48d3813880f301e429a8add061e04dc279856900da20e4331880102320b340e6834f021a047416581311156230a04ec1e503d225b203ccadd0a6a0c3c09b84f300da20e403c85c1042501e68d387d3017604e2020c0211ae60102011c023019204c2011c06d0036008c297809d02f215bc1b78079033606a46d740cf819e0d1a0a3c3cf039e07f209dc52300022ce209cc5c10715041e0838d76825f17a43ed8d0082430dcca38907281e70f3c7d640539fc21c72008c2771656014c5e88b53025e00449ab800f2061)))) (q (q (ReplayFast.packedGroup 6 0x19c07781f500da306c02786b90dee000c02d84932022137c081405b80ce03bc0fa813100061604081404f80ce306c35c810f000600040278f8100de0b0c6048ce70666206c0a5804d00b6175401080011036013402e800280b7016c02ec43d153d016e02d85b31c9d013e03381310296116c098914b0006206c081403980ce000c005cdfd081e1f5a001ce7d000616340054031879e01ba005ce77104604c4036850d0002013401c806700ea001c189800b13d200c40278700806301b44f48001009a019c0a58bd1222e00c404f84af059e01741b480270356112a027c001009a01b406981ad08de283c39e804e8063445c119400b80da019c0038313057601d404181310a1a00040268039001601f45cd9117252a39f2005c00b01ee0954000804d105e15142ca87190dd6002c0338d53044e00c4361820c810701b42868001009a034c02c856515d206dc03a81f503c209c428d848b0b2e3eac5758aef237a2bb203ac0010f8a156c033806d07b20e7c00580750ac901f65cf89e90ac2123495581e30f4e1d8433d91ec80f700ec0a78257064901be00380678bae019a035c03705b1019e042806f0209012650283d88007000c000804d00da004437d80490262097c033800b073e1fb49f240678262097c005839f00020b5417993da80070004026806d0df6000c03584a680070004026801100da1bec0748131001614240368067002a012427b923327ca39f418a8069052a0aec140807b1c8e39fc71084a10c96000a03dc0e927ca01c60368d34809301b4024806b9a6a38ca033c00b073e01b411293db0a76097c90f804880cb393c2338e470816392a02dc0651e063c54205805a80cb3bc478184071e29018601b80e9114a08b411882d880b7119c78840578206005a029c053035a38da029ca0f0261013e5da848d13d900d6802802d834a005a015c02b23361adc2e1839903f250a400b8001224e140c82c90cf03760b74059802d028a347a016c309086a24e2015c6b720b2009401591270002166c887884e80571adc7e883cb0a0606f480240258002449c0414023a24e136200bc023002e000401580568047005c01293a1004600040038035042a01f2012c007004a02fa011c007002e012401284a6802f00040328023009e014c05f801700c200d40d19435040602b40454017817e027c00b8023095e00b400082e10f66259a00bc023095e014c01681e71fb61d8c367804f00ca44c406d805b00c20b8401184af005a1ecc276801702624fa45ca8a0f02de2e7a030ce470272192c73e4053804612bc029802d000225cc05f809f17421ac441080bd176e068c078404f80460004098929100d5008e03085c1002a000441c804f0046014c3a5863710021dac03d8ba7096a037a011c04f00b6008c032800b073e018400a8071175d013e0118061002a013c170802b0cda018405f809f000225cc06d86cf0e3604c45d081e51fa6019c1c3402b805602fa027c0bf0056018403280bf00460054000866d053a2de45d0811f13f20c0c0588d66805700040d0402380c2005401180a1009e027408380bf006a0bec04f86a30b6204c48a5802b0982037a04ec061002a0274032813100d6042402d81391cfa192473c404f80c2000400a809d00fa041c3b5806500160e7c28680190272013c73e407d80fa02fa050c061002a0194005839f0b820004050805b00e201ea050c001219e25b40308015004602fc04f80db0d9e1c6c5e3869f224a2e6a04ec023048d01ee3b58c0d1751019603d8065219e2bca032c0651cae0004030895702622ba403586b1013e0c8c01e8f9f022e09cc576407b80ca395c03084af005a04c4574806b0f6600f408b406580c204c4035800112ae2ba404f80590d5601941cf81e5071e1c7436880db0ca6005400c8aea80cb0bbc08b4061802e0004098806b00c247ac7a84061802e3d5c11f80171eae00042578417082202841918e5680a70cac0988053002a000441c80610e963b6c40080c080c301ac00a83f3034e4b32029c06b002a00b427682e127d20424498402d800200b435981310fe601ac00a8053210202ca029c09f0d66000441c8b9b15e625b404e8ba90ad215ac4988bc7016e0cf418290dd00a6009a016c13100d60324016806500c22bcc1828bc680c3000403080b280cb00b45cd91270a1901860c98064805b01ac030802d17350186035809f0002033406c8af312da2f2404e86a5070e01ec38e80611fc227cc06fc119004d0366035809f000244e401381d9057a0e1a066c0cd15e644e412240cd81920334033c5f7067a0054035809f0002036489c8bc900ce03d41aa914a81b3009c1c982db06ba1c74a398972819b03242e08001019a25b44b9835d0699033606485c100c2033482c905100b9033619e80c90b820054035800110722f240a680cd27d2008c0ca81c0819301ac04f801700024b147a890b9008a1a745e38b9b15e625b404e8305071e1c7436880db25224f4c78180b304be453c066407b973625b49c4838880cf2e6c4b680df176100ae875807b01b22e5200bc0bf019238cc0888025002e0124015401780ce005a088c007019300041e780b2805700ac033c39f1cfa0004033402b8056395a033c4990e0e0522015c2e1073e156c033846b005615fc5e740bf826201ae0358ced073e002c00780011b1a) (ReplayFast.packedGroup 6 0x425a011c5a30232047466085a3003a003435b86b3004601ac08c80130cfe005c08f8039079a0f848e1849103a60132035c00d0d66047408c85a3003a008c660833080470464011803907c20f32009c00d0d6619fc2d1801d002604641bb83750216022c08d82ab011e01d41ce833a8027168c00e801305b201ac0034013801a168c00e80130d6601cc091837680d700342d1801d056201ac18882b10d660ddc0cc83710b46021405380a1013610c4239406b856200343598fd6801b168c2e1801d001a02ac08c804304b2001a021c2b1025604c40218580801b168c2e180150ad615a400e809300d6001c09f80771a4e00fc802946b001a02040de809d1036027c2818113010d01de2d185c3003a024c0358076815b005400c40938b46170c00e8155015a001c01b83cb02b604c40a98092815b168c2e1801502620a7c45340ab9a6a01ac0034055815601542078d74815701542048d4081531acc85c818c80670f3c01940a78852033a050c42901f50006000847a813f10a407e40438002010a044c001011102760008322812f10a4147409580020e02048c001055d023e21488d8811b000409e408b88523332040c42901010216214868e810710a447e407d8002182a03dc001046d01d6214844680e710a40f7407180020bc2037c001041501b60009154805300040144067800240e202ec001039101460008394809f10a4480404988522202020c0010ed500f6214863a8077000496f403988521b02019c001016500c60008276805f00040fb401f8002256200dc00112b5004600089688007257c000c031002201bc0368315062600bc075800326d604c401e80010ae602ec033803b00f60c9404881431f3e15da001c02f0006019400d4003803e000c00080c5002227bc26f925b003500be038806e8037019c1ec801a80230144008806e804f0b0430a84c8803f445c00f401b8002006c019401f97a201bc0388001003e00cc0138aa1098a119c033800107b250ec020402780de0144036831305024284340867f066e0cd40e1845b005d007e00f84af00de0b8400d804f004e014496b835d00721c7404f93aa803f006c013804f00a2019c0fa80bb003e012404a81ee8093162400184330d4200e404f80d7172a075c1b2818b098a3112013c003004e10cc0248aa8804f01b40138003086626ec024c051098a0122013c04f00a2000c0f08433098a01bc1708049157e1b14013404f80a200e40278ab115be01b44e2806f05c2000c2198ac701722b3409683a9098a19d2027c4c500ba013c626804900a10176028805d06b21314001804908662eda024d0a10d061a040338039285a10ac6b98169009101760378039013e076c25782e1057a4e4200dc05d095a006a02ec00300ba01d403e807300de0b840368433145a31940f086c5174501f62198c6c80eb0174000807d111601d203ec01b00ba01bc07686750752027c03986af05c201b447d8a3718fe322c0968c770776038c55e84850dc501d600d87c3003601bc07686752856027c063807300ba07d4170807500fa02ac10285bb026101f603689b9156a08e487a407583020d7440782e309d22cd433c884280e7017400d806f000601b40008a1d188610cc2c48c3901da027c03a8aa70986075c2b98c4100e608e41c1407380021314039407589a62f42039c3431ec101a615991a680bb445c00dc003034a006c028c0e500dd006e037801b00230ac4008401b8a86000c21e93cf0d5e006c01d80508037031c00180010036023404880a9285a143c1e183e30d16435a028c06f00064f3c170852b08da1c54387843d0002143c05a805d0282014202ec0c703da0ffc309817302da19d48a483c10b750146001843d18e202d40f680010a1e163403793cf05c214ac23687190e121c5406381c304ae30443028bed04f201748a58f9f00a20404142824306f901763578379013e14a45e9859904a2123c43b8c2880b704d46e3404f8006000411e404d9b66103c20684671e2500ce13b8033009e30fc02d8ab919021ac40268c7a80b7013c001806703da187c0ba80a9006606941008674809f013c02d404d890a0132027cc3f0c562ae40198c7b0976076c407829b06ba100c87a40338066013c02dd0d91911013e0398033022a31cc61f8a33190e122c34f808e806730fc0278033190210fc64388551466046414c404f8066320421f93bb009e322402d87d91571016e84f81dc809f00cc4398c808067265c61f804f1912445c019404f932e01b4519804f00b604945f5405b80da28cc027817306ae05ec0f6806d1466000c033861f190206940ba80f3087602ac05481328067000c64080af187e03fc019863c809f0784352864508923df438e86dd1572013c02d8c810982062202dcab9009e203c32284e703c21a942248f7d0e2a1c3c38c874d0dae04542628c73190e19c48b3848b088a025c8bd827d22e230aa027cab9014e013201cc06f002301a4027806718361ae4087800300da000407786f703ea0174008805b0926404401c84df12f1004603380ef03ea000c000881b0926404426f81910be6004406e8e4e80bb019c07781f500da306c027891f0d721bdc0878003000215cca1d805d1036124c808824109be006c03a83d1054e0f1203ad43b017614dc1278cc70f9a1354521816b014e2a7c2c68db480bb)) (q (ReplayFast.packedGroup 5 0x373a00fc00500462e1a00cc6b70fea00360068015003200848674019800a008c1a88dcc801b003400b85bf002a001400f80190112018c22e83908043119c056401f802a0a9c00b85bf000a047c1898019011220fc3a2806280330034233801e801b005c00a8079000a003429b83510ad2025c230804f0042049400c4021800a00341a885690a6e1184027801500f2025c00b8015000a0c5408c801989220082006c015000a003400f802d1a2a1d54065804900e60c52006c01500f2001400680190059008601180e6803f02b400ac01f0002005c00280231a3a0254893805d086a016a008c13b01f100160028001004250a400a8011002d00860028001002e00540089127000a005c0008025002a008c02081312296349c02a4011802210fc5d4400b8046002a009c0230635001e00793a4800b005400b8005002210d45d14005802a005c08186b7000e001489380130ad615a43ad8503037a0c4c2df839b05960232009c015002e4b140fc8103050604c2003c007002a004a00fc025000d005600b8023002a007c010809b000a40444608831000250a409d8aa30fae37f412585f30e92077c1b380708043007c00a80170046206c15182c1004e0004a148fd1027614cc11181310132452c1a58ff708e60acc185802100cd009e00f8015002e008c0138533018600a2013c01f0046206c3fa86b3004e0a940868017004604c4022800900d9009e00f8023103604c41608017008a01b43fa86b3004e0f9a00fc02f004600ac00f825b103500be01780230056007c40d81310b7e170403c8017043a00cc016856b0ad200f41ed82e5279a183c163826900fa071408c885a806740d40d782a4805f008c015801f103604c42c0834b059204c406883af008500ae00f80050ece40448e7842502fa0d4c22c8314803f001c00ac017004600940008005003e466c00a93cd099200bc9f8802b0c3201b2017c0190049007e01180250002001440d80170582007c07081610262056489387f50ea61acc03683eb004f01a4010401f804a000400b802327e200ac04a4003803e1ecc0014025806e01fc023803b004a00d2011c0610066001a010c4c90c2a4f3200ec2fd047e374402f40138056015a006c0010639002601393cc8003000402680390046004c00686b30d6e19fc2d1801d002e01cc8de802f004200fc23084670012020c2488f0901aa0142017c36300dd000600686b700460134017803900261acc33f8017019634548e183e1000212444138260809b00e4011800d0d6e005c02680cb1a2a026c092807b00460c540118013001a1adc10b8052809b168c00e80848073168c00e942d010a) (q (ReplayFast.packedGroup 3 0x146e6801708d60072001c01500120b8402c800b0002449c014800f000600340528006801b000c0068b3f05122ca2006c6a90f66208405e8b228017002400a811900b20034170801100362c8453094290d56028c04882731661002600a80e1003e0064000800d000a008c00b8dcd020600a4036800b08b611ac004401f801a030c00b801f001a001401693d9089e002a009c00d000a008c6e684670025008601083150029008600280231b9a005c89380210052000409d4021801a07e400a802102320c3c89380050016113c016804b015206c41df80648043057c00a401d803e00340028023003a185474c840f07ea) (ReplayFast.packedGroup 1 0x310032001400a802100120c2c000802d04fe00940098002800300248938001000e01b400b40078046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32446 : (runProg 6 (evenMask 217) (s32446,get4 s32446 0) p32446).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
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
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h38 h74 h82 h84 h86 h88 h96 h104 h106 h108 h118 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32446 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4118,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4968 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1933 38),(R Z5582 u124 124),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z3024 63),(R (R Z7187 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z191 u84 84),Z4366,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1262,(R Z5084 u86 86),Z1262,Z1262⟩,⟨(R Z2238 u108 108),(R Z5783 u36 36),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3249 127),(R (R (R Z7278 u18 18) u82 82) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4630,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1410,(R (R Z5224 u84 84) u96 96),Z1410,Z1410⟩,⟨(R Z2504 u104 104),Z6412,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3564,(R Z7714 u104 104),Z3564,Z3564⟩⟩,⟨⟨Z671,(R Z4836 u124 124),Z671,Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5349 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2744 113),(R (R Z6904 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4188,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z979,(R Z5006 u96 96),Z979,Z979⟩,⟨Z2002,(R Z5659 u96 96),Z2002,Z2002⟩,⟨Z3095,(R (R (R Z7220 u18 18) u82 82) u104 104),Z3095,Z3095⟩⟩,⟨⟨Z261,(R Z4430 u36 36),Z261,Z261⟩,⟨(R Z1311 u10 10),Z5135,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2330,Z5865,Z2330,Z2330⟩,⟨(R u63 Z3266 63),(R Z7351 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u74 Z502 74),Z4708,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1471,(R (R (R Z5258 u36 36) u84 84) u96 96),Z1471,Z1471⟩,⟨(R u113 Z2538 113),Z6616,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3620,(R Z7746 u118 118),Z3620,Z3620⟩⟩,⟨⟨(R u74 Z714 74),Z4880,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5372 u86 86) u96 96),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u127 Z2837 127),Z6972,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4250 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1074 u86 86),Z5042,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u38 Z2046 38),(R (R (R Z5715 u36 36) u96 96) u124 124),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3165 127),(R (R Z7238 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4502,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1366,Z5168,Z1366,Z1366⟩,⟨Z2364,Z6092,Z2364,Z2364⟩,⟨Z3324,(R Z7641 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z556 79),Z4745,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1502,(R Z5289 u84 84),Z1502,Z1502⟩,⟨(R u49 Z2597 49),(R Z6724 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3688,(R (R Z7810 u108 108) u118 118),Z3688,Z3688⟩⟩,⟨⟨(R u79 Z746 79),Z4917,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1814,(R Z5408 u86 86),Z1814,Z1814⟩,⟨(R u88 Z2903 88),(R Z6999 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,(R Z4008 u96 96)⟩⟩,⟨⟨⟨Z158,(R Z4300 u86 86),Z158,Z158⟩,⟨(R u88 Z1158 88),(R (R Z5063 u36 36) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 (R u74 Z2171 74) 106),(R (R Z5752 u96 96) u124 124),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨Z3219,(R (R (R Z7258 u18 18) u82 82) u104 104),Z3219,Z3219⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4548 u96 96) u124 124),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1394,(R (R Z5193 u84 84) u86 86),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6212 u18 18) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3460,(R Z7672 u104 104),Z3460,Z3460⟩⟩,⟨⟨Z608,(R (R Z4782 u84 84) u124 124),Z608,Z608⟩,⟨Z1518,(R (R Z5317 u36 36) u86 86),Z1518,Z1518⟩,⟨Z2665,Z6808,Z2665,Z2665⟩,⟨Z3760,(R Z7849 u118 118),Z3760,Z3760⟩⟩,⟨⟨(R u15 Z764 15),(R Z4937 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1912,(R Z5538 u96 96),Z1912,Z1912⟩,⟨Z2965,Z7031,Z2965,Z2965⟩,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4142,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z940,Z4976,Z940,Z940⟩,⟨(R u38 Z1937 38),(R (R Z5598 u36 36) u96 96),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 Z3057 127),(R (R Z7192 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4384 u36 36),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1273,Z5103,Z1273,Z1273⟩,⟨Z2249,(R Z5787 u36 36),Z2249,Z2249⟩,⟨(R u127 Z3253 127),(R (R (R Z7284 u18 18) u82 82) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u74 Z486 74),(R Z4642 u124 124),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1414,(R (R Z5233 u84 84) u124 124),Z1414,Z1414⟩,⟨(R u113 Z2526 113),Z6536,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3575,(R Z7723 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R Z696 u10 10),(R Z4851 u96 96),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R Z1628 u24 24),(R Z5355 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u38 Z2767 38),(R (R Z6908 u18 18) u82 82),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4210 u84 84) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z993 u18 18) u24 24),(R (R Z5010 u96 96) u124 124),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨(R Z2025 u104 104),(R Z5668 u36 36),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3125 63),(R (R Z7226 u18 18) u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z275,Z4454,Z275,Z275⟩,⟨Z1318,(R Z5140 u96 96),Z1318,Z1318⟩,⟨Z2344,Z5870,Z2344,Z2344⟩,⟨(R u63 Z3270 63),(R Z7442 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u74 Z506 74),Z4718,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1481,(R (R Z5264 u84 84) u96 96),Z1481,Z1481⟩,⟨(R u49 Z2542 49),(R Z6643 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3639,(R (R Z7752 u104 104) u118 118),Z3639,Z3639⟩⟩,⟨⟨Z721,(R Z4892 u124 124),Z721,Z721⟩,⟨Z1765,(R (R Z5378 u36 36) u86 86),Z1765,Z1765⟩,⟨(R u127 Z2847 127),Z6978,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4266 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1086,(R Z5049 u124 124),Z1086,Z1086⟩,⟨(R Z2107 u42 42),(R Z5729 u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3194,(R (R (R Z7243 u18 18) u82 82) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4516 u36 36) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1375,Z5179,Z1375,Z1375⟩,⟨Z2378,(R (R Z6184 u18 18) u82 82),Z2378,Z2378⟩,⟨Z3357,Z7648,Z3357,Z3357⟩⟩,⟨⟨Z583,(R Z4751 u84 84),Z583,Z583⟩,⟨Z1506,(R Z5302 u84 84),Z1506,Z1506⟩,⟨(R u113 Z2622 113),(R (R Z6752 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3704,(R (R Z7823 u104 104) u108 108),Z3704,Z3704⟩⟩,⟨⟨(R u79 Z750 79),(R Z4923 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1848,(R Z5414 u86 86),Z1848,Z1848⟩,⟨(R u49 Z2920 49),Z7012,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4034⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4310 u86 86),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1181,(R Z5070 u84 84),Z1181,Z1181⟩,⟨(R u106 (R u74 Z2181 74) 106),(R Z5765 u36 36),(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨Z3226,(R (R (R Z7263 u18 18) u82 82) u118 118),Z3226,Z3226⟩⟩,⟨⟨(R u88 Z391 88),(R Z4560 u36 36),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1398,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6220 u18 18) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3506,(R Z7687 u118 118),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4789 u36 36) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1533,(R Z5328 u86 86),Z1533,Z1533⟩,⟨Z2679,(R Z6827 u118 118),Z2679,Z2679⟩,Z3764⟩,⟨⟨(R u15 Z768 15),(R (R Z4941 u86 86) u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1919 u102 102),(R Z5547 u36 36),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2986 u42 42),(R (R Z7173 u18 18) u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩,(R Z4080 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4158,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z961,(R Z4981 u36 36),Z961,Z961⟩,⟨(R u38 Z1941 38),(R Z5613 u36 36),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z3068 u124 124),(R (R (R Z7197 u18 18) u82 82) u108 108),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z4408,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1286,Z5111,Z1286,Z1286⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5826 u124 124),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3257 127),(R (R (R Z7288 u18 18) u82 82) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u106 (R u74 Z492 74) 106),Z4678,(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5244 u84 84),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u113 Z2530 113),Z6548,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3591,Z7727,Z3591,Z3591⟩⟩,⟨⟨(R u74 Z704 74),(R Z4860 u36 36),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5362 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2775,(R (R Z6913 u18 18) u82 82),Z2775,Z2775⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4222 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1048,(R Z5017 u36 36),Z1048,Z1048⟩,⟨(R u38 Z2032 38),(R Z5700 u124 124),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u63 Z3140 63),(R (R Z7230 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4470 u96 96),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u74 Z1326 74),(R Z5147 u96 96),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R u38 Z2350 38),(R (R Z5962 u18 18) u82 82),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3274 63),Z7567,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4732 u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1492,(R (R Z5269 u36 36) u84 84),Z1492,Z1492⟩,⟨(R u49 Z2547 49),(R Z6680 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3647,(R Z7764 u118 118),Z3647,Z3647⟩⟩,⟨⟨(R u15 Z731 15),(R Z4904 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1796,(R Z5393 u86 86),Z1796,Z1796⟩,⟨Z2859,(R Z6987 u108 108),Z2859,Z2859⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4272 u86 86) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1100 u24 24),Z5053,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u106 Z2113 106),(R (R Z5741 u96 96) u124 124),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3199,(R (R Z7247 u18 18) u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z346 79),(R Z4532 u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1382,(R Z5185 u124 124),Z1382,Z1382⟩,⟨(R u106 Z2386 106),(R (R Z6192 u18 18) u82 82),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3397,(R Z7660 u104 104),Z3397,Z3397⟩⟩,⟨⟨Z590,(R Z4757 u96 96),Z590,Z590⟩,⟨Z1510,(R Z5306 u84 84),Z1510,Z1510⟩,⟨(R u113 Z2633 113),(R (R Z6756 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3726,(R Z7827 u104 104),Z3726,Z3726⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4927 u36 36) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5429 u124 124),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u113 Z2943 113),(R (R Z7017 u104 104) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4056 u84 84)⟩⟩,⟨⟨⟨Z176,(R Z4328 u96 96),Z176,Z176⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5074 u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2191,(R Z5775 u36 36),Z2191,Z2191⟩,⟨(R u63 Z3232 63),(R (R Z7269 u18 18) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4576 u36 36),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1402,(R (R Z5203 u84 84) u86 86),Z1402,Z1402⟩,⟨Z2471,(R (R (R Z6228 u18 18) u82 82) u118 118),Z2471,Z2471⟩,⟨Z3528,Z7694,Z3528,Z3528⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4797 u86 86) u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5334 u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z6837 u118 118),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,Z3773⟩,⟨⟨(R u79 Z789 79),(R Z4947 u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u38 Z1925 38),Z5560,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u106 Z2997 106),(R (R Z7178 u18 18) u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4174,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R Z5000 u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1948 38),Z5647,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z3087,(R (R Z7201 u18 18) u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z238 65),(R Z4416 u124 124),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1292,(R Z5127 u96 96),Z1292,Z1292⟩,⟨Z2314,(R Z5855 u124 124),Z2314,Z2314⟩,⟨(R u127 Z3261 127),(R (R (R Z7292 u18 18) u82 82) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u106 (R u74 Z498 74) 106),Z4692,(R u106 (R u74 Z498 74) 106),(R u106 (R u74 Z498 74) 106)⟩,⟨Z1452,(R Z5254 u84 84),Z1452,Z1452⟩,⟨(R u113 Z2534 113),(R Z6563 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3616,(R Z7741 u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u74 Z709 74),(R (R Z4866 u36 36) u124 124),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5368 u86 86) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2815 63),Z6934,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4240 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1069,Z5030,Z1069,Z1069⟩,⟨Z2039,(R (R Z5709 u36 36) u96 96),Z2039,Z2039⟩,⟨(R u127 Z3154 127),(R (R Z7234 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z300,Z4490,Z300,Z300⟩,⟨(R Z1336 u82 82),(R Z5154 u36 36),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u38 Z2357 38),Z6063,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z7636 u104 104),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u79 Z545 79),Z4738,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1497,(R (R Z5274 u36 36) u84 84),Z1497,Z1497⟩,⟨(R u113 Z2575 113),Z6708,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3680,(R (R Z7798 u104 104) u108 108),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z742 79),(R Z4911 u36 36),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1800,(R Z5404 u86 86),Z1800,Z1800⟩,⟨(R Z2883 u24 24),(R Z6994 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,(R Z3982 u84 84)⟩⟩,⟨⟨⟨Z139,(R Z4290 u86 86),Z139,Z139⟩,⟨Z1142,(R (R Z5057 u84 84) u86 86),Z1142,Z1142⟩,⟨(R u106 Z2167 106),(R (R Z5748 u96 96) u124 124),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3209,(R (R (R Z7252 u18 18) u82 82) u108 108),Z3209,Z3209⟩⟩,⟨⟨Z375,(R Z4540 u96 96),Z375,Z375⟩,⟨Z1389,Z5189,Z1389,Z1389⟩,⟨(R Z2398 u102 102),(R (R Z6204 u18 18) u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3437,(R (R Z7668 u104 104) u108 108),Z3437,Z3437⟩⟩,⟨⟨Z599,(R (R Z4773 u84 84) u96 96),Z599,Z599⟩,⟨Z1514,(R (R Z5310 u84 84) u124 124),Z1514,Z1514⟩,⟨Z2645,(R (R Z6761 u18 18) u82 82),Z2645,Z2645⟩,⟨Z3739,(R Z7831 u104 104),Z3739,Z3739⟩⟩,⟨⟨(R u15 Z760 15),(R Z4933 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5521 u96 96),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u113 Z2955 113),(R Z7021 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4064⟩⟩,⟨⟨⟨Z185,Z4350,Z185,Z185⟩,⟨Z1235,(R (R Z5078 u36 36) u86 86),Z1235,Z1235⟩,⟨Z2230,(R Z5779 u36 36),Z2230,Z2230⟩,⟨(R u63 Z3238 63),(R (R (R Z7274 u18 18) u82 82) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4584 u36 36) u124 124),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1406,(R (R Z5207 u84 84) u86 86),Z1406,Z1406⟩,⟨Z2479,(R Z6266 u104 104),Z2479,Z2479⟩,⟨Z3540,(R Z7707 u108 108),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z658 79),(R Z4824 u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5339 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2707 49),(R (R Z6867 u104 104) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3799⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4951 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1929 38),Z5576,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u106 Z3010 106),(R (R (R Z7183 u18 18) u82 82) u108 108),(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4122 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4969 u36 36),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1934 38),Z5583,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z3025 63),(R (R Z7189 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z192 u84 84),Z4370,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1264,(R Z5085 u86 86),Z1264,Z1264⟩,⟨(R Z2240 u108 108),(R (R Z5784 u36 36) u124 124),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3250 127),(R (R Z7280 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4634,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1411,(R (R Z5225 u36 36) u84 84),Z1411,Z1411⟩,⟨(R (R Z2505 u104 104) u108 108),Z6456,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3566,(R Z7715 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R Z692 u10 10),(R Z4838 u96 96),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5350 u86 86) u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2745 113),(R (R Z6905 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4190 u84 84) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z980,(R Z5007 u96 96),Z980,Z980⟩,⟨Z2015,(R Z5660 u96 96),Z2015,Z2015⟩,⟨Z3096,(R (R (R Z7222 u18 18) u82 82) u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u38 Z262 38),(R Z4432 u36 36),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R (R Z1314 u10 10) u18 18),(R Z5136 u124 124),(R (R Z1314 u10 10) u18 18),(R (R Z1314 u10 10) u18 18)⟩,⟨Z2339,(R Z5866 u124 124),Z2339,Z2339⟩,⟨(R u63 Z3267 63),Z7423,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u106 (R u74 Z503 74) 106),Z4710,(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,⟨Z1478,(R (R Z5260 u84 84) u96 96),Z1478,Z1478⟩,⟨(R u113 Z2539 113),Z6620,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3632,(R (R Z7749 u104 104) u108 108),Z3632,Z3632⟩⟩,⟨⟨(R u74 Z715 74),(R Z4881 u124 124),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u106 Z1752 106),(R (R Z5374 u36 36) u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u127 Z2840 127),Z6974,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4254 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1075,Z5044,Z1075,Z1075⟩,⟨Z2050,(R (R Z5716 u36 36) u96 96),Z2050,Z2050⟩,⟨(R u127 Z3166 127),(R (R Z7239 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4506 u124 124),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1369,Z5169,Z1369,Z1369⟩,⟨(R u38 Z2368 38),(R Z6096 u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3328,Z7642,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z557 79),Z4747,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1503,(R (R Z5290 u84 84) u124 124),Z1503,Z1503⟩,⟨(R u49 Z2598 49),(R Z6729 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3697,Z7812,Z3697,Z3697⟩⟩,⟨⟨(R u79 Z747 79),(R Z4919 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1815,(R Z5409 u86 86),Z1815,Z1815⟩,⟨(R (R Z2906 u104 104) u118 118),Z7000,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,(R Z4012 u36 36)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4302 u86 86),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u88 Z1159 88),(R Z5067 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 (R u74 Z2172 74) 106),(R Z5762 u36 36),(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨Z3222,(R (R (R Z7260 u18 18) u82 82) u108 108),Z3222,Z3222⟩⟩,⟨⟨(R u88 Z382 88),(R Z4550 u96 96),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1395,(R (R Z5194 u84 84) u86 86),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6214 u18 18) u82 82) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3465,(R (R Z7680 u108 108) u118 118),Z3465,Z3465⟩⟩,⟨⟨(R Z616 u108 108),(R Z4783 u84 84),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1519,(R Z5323 u86 86),Z1519,Z1519⟩,⟨(R Z2668 u36 36),Z6819,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3761,(R Z7852 u118 118),Z3761,Z3761⟩⟩,⟨⟨(R u15 Z765 15),(R Z4938 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1913,(R (R Z5540 u96 96) u124 124),Z1913,Z1913⟩,⟨Z2966,(R Z7032 u118 118),Z2966,Z2966⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4146 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z941,(R Z4977 u124 124),Z941,Z941⟩,⟨(R u38 Z1938 38),(R Z5600 u96 96),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u127 Z3061 127),(R (R Z7193 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4390,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1274,(R Z5104 u96 96),Z1274,Z1274⟩,⟨Z2252,(R (R Z5788 u36 36) u124 124),Z2252,Z2252⟩,⟨(R u127 Z3254 127),(R (R (R (R Z7285 u18 18) u82 82) u108 108) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u74 Z488 74),(R Z4644 u124 124),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1423,(R Z5234 u84 84),Z1423,Z1423⟩,⟨(R u113 Z2527 113),Z6539,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3577,(R Z7724 u108 108),Z3577,Z3577⟩⟩,⟨⟨(R Z697 u10 10),(R Z4855 u96 96),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1629,(R Z5359 u86 86),Z1629,Z1629⟩,⟨Z2768,(R (R Z6909 u18 18) u82 82),Z2768,Z2768⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4212 u84 84) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z5011 u96 96),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R Z2027 u104 104),(R Z5669 u36 36),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3126 63),(R (R Z7227 u18 18) u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z284,Z4456,Z284,Z284⟩,⟨(R u74 Z1320 74),(R Z5144 u96 96),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2345,(R Z5871 u124 124),Z2345,Z2345⟩,⟨(R u63 Z3271 63),(R Z7471 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z512,Z4720,Z512,Z512⟩,⟨Z1482,(R (R Z5265 u84 84) u96 96),Z1482,Z1482⟩,⟨(R u49 Z2543 49),(R Z6644 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3641,(R Z7753 u104 104),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z726 15),Z4898,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1787 u36 36),(R (R Z5379 u36 36) u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2849 127),(R Z6980 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4269 u86 86) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1096,Z5050,Z1096,Z1096⟩,⟨(R Z2108 u42 42),(R (R Z5730 u96 96) u124 124),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3195,(R (R Z7244 u18 18) u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z341 79),(R Z4522 u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1376,(R Z5181 u124 124),Z1376,Z1376⟩,⟨(R u106 Z2380 106),(R (R Z6186 u18 18) u82 82),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3359,(R Z7650 u118 118),Z3359,Z3359⟩⟩,⟨⟨Z585,(R Z4752 u86 86),Z585,Z585⟩,⟨Z1507,(R Z5303 u84 84),Z1507,Z1507⟩,⟨(R u113 Z2623 113),(R (R Z6753 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3716,(R (R Z7824 u104 104) u108 108),Z3716,Z3716⟩⟩,⟨⟨(R u79 Z751 79),(R Z4924 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1854,(R (R Z5415 u86 86) u124 124),Z1854,Z1854⟩,⟨(R u49 Z2921 49),Z7013,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4036⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4314,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u88 Z1218 88),(R (R Z5071 u84 84) u124 124),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 (R u74 Z2182 74) 106),(R (R Z5766 u36 36) u124 124),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R Z3227 u118 118),(R (R (R Z7265 u18 18) u82 82) u104 104),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4568 u36 36),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1399,(R (R (R Z5198 u36 36) u84 84) u86 86),Z1399,Z1399⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6222 u18 18) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3510,Z7689,Z3510,Z3510⟩⟩,⟨⟨(R u15 Z634 15),(R Z4791 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1536,(R (R Z5329 u86 86) u96 96),Z1536,Z1536⟩,⟨Z2685,Z6829,Z2685,Z2685⟩,Z3765⟩,⟨⟨(R u79 Z785 79),(R (R Z4942 u36 36) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1920 u102 102),(R Z5548 u36 36),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2987,(R (R Z7175 u18 18) u82 82),Z2987,Z2987⟩,(R Z4082 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4168,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z963,Z4983,Z963,Z963⟩,⟨(R u38 Z1942 38),(R (R Z5615 u36 36) u124 124),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z3083,(R (R Z7198 u18 18) u82 82),Z3083,Z3083⟩⟩,⟨⟨(R u65 Z232 65),(R Z4413 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1287,(R Z5113 u124 124),Z1287,Z1287⟩,⟨(R (R Z2268 u36 36) u42 42),Z5832,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u127 Z3258 127),(R (R Z7289 u18 18) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u106 (R u74 Z495 74) 106),Z4680,(R u106 (R u74 Z495 74) 106),(R u106 (R u74 Z495 74) 106)⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R Z5245 u84 84) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R u113 Z2531 113),(R Z6552 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3613,(R Z7728 u118 118),Z3613,Z3613⟩⟩,⟨⟨Z705,(R Z4863 u36 36),Z705,Z705⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5363 u36 36) u86 86) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2806,(R (R Z6914 u18 18) u82 82),Z2806,Z2806⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4230 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1063,(R Z5018 u36 36),Z1063,Z1063⟩,⟨(R u38 Z2033 38),Z5702,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z3151 127),(R (R (R Z7231 u18 18) u82 82) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4472 u96 96),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1327,(R Z5151 u36 36),Z1327,Z1327⟩,⟨Z2351,(R (R Z5964 u18 18) u82 82),Z2351,Z2351⟩,⟨(R u127 Z3292 127),(R Z7615 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4734 u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1494,(R (R Z5271 u36 36) u84 84),Z1494,Z1494⟩,⟨(R u49 Z2549 49),Z6692,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3649,(R Z7766 u118 118),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z732 15),(R Z4905 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1797,(R Z5394 u86 86),Z1797,Z1797⟩,⟨Z2871,Z6988,Z2871,Z2871⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4274 u36 36) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z5054 u124 124),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u106 Z2115 106),(R Z5742 u96 96),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3200,(R (R Z7248 u18 18) u82 82),Z3200,Z3200⟩⟩,⟨⟨Z353,(R Z4534 u96 96),Z353,Z353⟩,⟨Z1383,Z5186,Z1383,Z1383⟩,⟨(R u106 Z2387 106),(R (R Z6194 u18 18) u82 82),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3399,(R Z7662 u108 108),Z3399,Z3399⟩⟩,⟨⟨(R Z591 u10 10),(R Z4758 u36 36),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1511,(R Z5307 u84 84),Z1511,Z1511⟩,⟨(R u113 Z2634 113),(R (R (R Z6757 u18 18) u82 82) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3729,(R (R Z7828 u104 104) u118 118),Z3729,Z3729⟩⟩,⟨⟨(R u79 Z755 79),(R Z4929 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1867 u104 104),(R Z5469 u36 36),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2947 113),(R Z7018 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4058 u86 86)⟩⟩,⟨⟨⟨Z178,(R Z4330 u36 36),Z178,Z178⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5075 u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2212,(R Z5776 u36 36),Z2212,Z2212⟩,⟨(R u63 Z3233 63),(R (R (R Z7270 u18 18) u82 82) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4578 u36 36),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1403,(R (R Z5204 u84 84) u86 86),Z1403,Z1403⟩,⟨Z2475,(R (R Z6232 u18 18) u82 82),Z2475,Z2475⟩,⟨Z3531,(R Z7695 u118 118),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z648 79),(R Z4798 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1549 u96 96),(R Z5336 u86 86),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R (R Z2698 u84 84) u124 124),(R Z6841 u104 104),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,Z3793⟩,⟨⟨(R u79 Z791 79),(R Z4948 u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u38 Z1926 38),(R Z5564 u124 124),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2998,(R (R Z7179 u18 18) u82 82),Z2998,Z2998⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4176,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z967 u84 84),Z5001,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1977,(R Z5648 u124 124),Z1977,Z1977⟩,⟨Z3091,(R (R Z7215 u18 18) u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z239 65),Z4422,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1295,(R Z5128 u36 36),Z1295,Z1295⟩,⟨Z2318,Z5857,Z2318,Z2318⟩,⟨(R u127 Z3263 127),(R Z7338 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u74 Z499 74),Z4694,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1455,(R Z5255 u84 84),Z1455,Z1455⟩,⟨(R u113 Z2535 113),(R Z6564 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3617,(R Z7743 u108 108),Z3617,Z3617⟩⟩,⟨⟨(R u74 Z710 74),(R Z4867 u36 36),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5369 u86 86) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2821 63),Z6935,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3863⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4242 u84 84),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1070 u86 86),Z5032,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2040,(R (R Z5712 u36 36) u96 96),Z2040,Z2040⟩,⟨(R u127 Z3162 127),(R (R Z7235 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4494,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1341,(R (R Z5155 u36 36) u124 124),Z1341,Z1341⟩,⟨Z2358,Z6064,Z2358,Z2358⟩,⟨Z3317,(R Z7638 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z550 79),(R Z4740 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1499,(R (R (R Z5275 u36 36) u84 84) u124 124),Z1499,Z1499⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6714 u18 18) u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3682,(R Z7799 u104 104),Z3682,Z3682⟩⟩,⟨⟨(R u79 Z743 79),Z4913,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1809,(R Z5405 u86 86),Z1809,Z1809⟩,⟨(R Z2884 u24 24),(R Z6996 u108 108),(R Z2884 u24 24),(R Z2884 u24 24)⟩,(R Z3986 u86 86)⟩⟩,⟨⟨⟨Z141,(R Z4292 u86 86),Z141,Z141⟩,⟨(R Z1153 u24 24),(R Z5059 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2168 106),(R Z5749 u96 96),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3210,(R (R Z7253 u18 18) u82 82),Z3210,Z3210⟩⟩,⟨⟨(R Z376 u24 24),(R Z4542 u96 96),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1390,(R Z5190 u124 124),Z1390,Z1390⟩,⟨Z2401,(R (R (R Z6206 u18 18) u82 82) u104 104),Z2401,Z2401⟩,⟨Z3452,(R Z7669 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u74 Z602 74),(R (R Z4774 u36 36) u84 84),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1515,(R Z5311 u84 84),Z1515,Z1515⟩,⟨Z2647,(R (R (R Z6762 u18 18) u82 82) u118 118),Z2647,Z2647⟩,⟨Z3756,(R (R Z7832 u104 104) u118 118),Z3756,Z3756⟩⟩,⟨⟨(R u15 Z761 15),(R Z4934 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1871,(R Z5530 u124 124),Z1871,Z1871⟩,⟨(R u113 Z2956 113),(R Z7027 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4066⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4354,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1236,(R Z5080 u86 86),Z1236,Z1236⟩,⟨Z2235,(R Z5780 u36 36),Z2235,Z2235⟩,⟨(R u63 Z3241 63),(R (R (R Z7275 u18 18) u82 82) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z4586 u36 36),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1407,(R (R Z5212 u36 36) u84 84),Z1407,Z1407⟩,⟨(R (R Z2501 u104 104) u108 108),Z6278,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3542,(R Z7710 u118 118),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z659 79),Z4825,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5341 u86 86) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2738 113),(R Z6868 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3800⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4955 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1930 38),Z5577,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u106 Z3011 106),(R (R Z7184 u18 18) u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4126 u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,Z4973,Z917,Z917⟩,⟨(R u38 Z1935 38),(R Z5584 u124 124),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u63 Z3037 63),(R (R Z7190 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z193 u84 84),Z4374,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1265,(R (R Z5086 u86 86) u124 124),Z1265,Z1265⟩,⟨Z2241,(R Z5785 u36 36),Z2241,Z2241⟩,⟨(R u127 Z3251 127),(R (R (R Z7281 u18 18) u82 82) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4636,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1412,(R Z5231 u84 84),Z1412,Z1412⟩,⟨(R u49 Z2524 49),(R Z6467 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3572,(R (R Z7716 u104 104) u118 118),Z3572,Z3572⟩⟩,⟨⟨(R Z694 u10 10),Z4848,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5352 u86 86) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2750 u118 118),(R (R Z6906 u18 18) u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4202 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z990,(R Z5008 u96 96),Z990,Z990⟩,⟨Z2016,(R (R Z5661 u96 96) u124 124),Z2016,Z2016⟩,⟨Z3097,(R (R Z7223 u18 18) u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u38 Z263 38),Z4446,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1315,Z5137,Z1315,Z1315⟩,⟨Z2342,(R Z5868 u124 124),Z2342,Z2342⟩,⟨(R u63 Z3268 63),(R Z7432 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u106 (R u74 Z504 74) 106),(R Z4714 u124 124),(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,⟨Z1479,(R (R Z5262 u84 84) u96 96),Z1479,Z1479⟩,⟨(R u113 Z2540 113),(R Z6624 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3633,(R Z7750 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u74 Z716 74),Z4890,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u106 Z1753 106),(R (R Z5376 u36 36) u86 86),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u127 Z2841 127),(R Z6975 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4258 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1084,(R Z5045 u124 124),Z1084,Z1084⟩,⟨Z2083,(R Z5727 u96 96),Z2083,Z2083⟩,⟨Z3177,(R (R Z7240 u18 18) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z334 79),(R Z4508 u124 124),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1370,(R Z5170 u124 124),Z1370,Z1370⟩,⟨(R u106 Z2375 106),(R (R Z6172 u18 18) u82 82),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3351,(R Z7645 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z562,Z4748,Z562,Z562⟩,⟨Z1504,(R Z5299 u84 84),Z1504,Z1504⟩,⟨(R u49 Z2610 49),(R (R Z6748 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3699,(R Z7813 u118 118),Z3699,Z3699⟩⟩,⟨⟨(R u79 Z748 79),Z4920,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1817,(R Z5412 u86 86),Z1817,Z1817⟩,⟨Z2912,(R Z7009 u104 104),Z2912,Z2912⟩,Z4018⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4306 u86 86) u124 124),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u88 Z1161 88),(R Z5068 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2179 106),(R Z5763 u36 36),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z3224 u118 118),(R (R Z7261 u18 18) u82 82),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4552 u96 96),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1396,(R (R Z5195 u84 84) u86 86),Z1396,Z1396⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z6216 u18 18) u82 82) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3498,(R Z7683 u118 118),Z3498,Z3498⟩⟩,⟨⟨Z618,(R Z4785 u86 86),Z618,Z618⟩,⟨Z1520,(R (R Z5325 u86 86) u124 124),Z1520,Z1520⟩,⟨(R Z2670 u36 36),Z6821,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3762⟩,⟨⟨(R u15 Z766 15),(R Z4939 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1917,(R Z5541 u96 96),Z1917,Z1917⟩,⟨Z2976,(R Z7034 u118 118),Z2976,Z2976⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4148 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z943,Z4978,Z943,Z943⟩,⟨(R u38 Z1939 38),(R (R Z5606 u96 96) u124 124),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u127 Z3062 127),(R (R Z7194 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4400,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1282,Z5109,Z1282,Z1282⟩,⟨Z2261,Z5824,Z2261,Z2261⟩,⟨(R u127 Z3255 127),(R (R (R Z7286 u18 18) u82 82) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u106 (R u74 Z489 74) 106),Z4646,(R u106 (R u74 Z489 74) 106),(R u106 (R u74 Z489 74) 106)⟩,⟨(R (R Z1441 u84 84) u96 96),(R (R Z5236 u84 84) u96 96),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u113 Z2528 113),Z6540,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3578,(R (R Z7725 u108 108) u118 118),Z3578,Z3578⟩⟩,⟨⟨(R u74 Z702 74),(R (R Z4857 u96 96) u124 124),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R Z1630 u24 24),(R Z5360 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u38 Z2769 38),(R (R (R Z6910 u18 18) u82 82) u104 104),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3832⟩⟩,⟨⟨⟨Z35,(R (R Z4214 u36 36) u84 84),Z35,Z35⟩,⟨Z1023,(R Z5013 u36 36),Z1023,Z1023⟩,⟨(R Z2028 u104 104),(R (R Z5670 u36 36) u124 124),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3127 63),(R (R Z7228 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4464 u124 124),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1321,(R Z5145 u96 96),Z1321,Z1321⟩,⟨Z2347,(R Z5872 u124 124),Z2347,Z2347⟩,⟨(R u63 Z3272 63),(R (R Z7472 u104 104) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4726,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1483,(R (R (R Z5266 u84 84) u96 96) u124 124),Z1483,Z1483⟩,⟨(R u49 Z2544 49),(R (R Z6648 u104 104) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3642,(R Z7759 u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z727 15),(R Z4899 u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1788 u36 36),(R (R (R Z5380 u36 36) u86 86) u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2850 127),Z6982,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4270 u86 86) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1097 u18 18) u24 24),Z5051,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R u106 Z2110 106),(R Z5731 u96 96),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3196,(R (R Z7245 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z343 79),(R Z4524 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1377,Z5182,Z1377,Z1377⟩,⟨(R u106 Z2381 106),(R (R Z6188 u18 18) u82 82),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3392,(R Z7653 u104 104),Z3392,Z3392⟩⟩,⟨⟨(R Z588 u10 10),Z4754,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1508,(R Z5304 u84 84),Z1508,Z1508⟩,⟨(R u113 Z2624 113),(R (R Z6754 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3719,(R (R (R Z7825 u104 104) u108 108) u118 118),Z3719,Z3719⟩⟩,⟨⟨(R u79 Z752 79),(R Z4925 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1860,(R Z5416 u86 86),Z1860,Z1860⟩,⟨(R u49 Z2932 49),(R Z7014 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4038⟩⟩,⟨⟨⟨Z172,Z4322,Z172,Z172⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5072 u84 84),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z5767 u36 36),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R Z3228 u118 118),(R (R (R Z7267 u18 18) u82 82) u108 108),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4572 u36 36),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1400,(R (R Z5200 u84 84) u86 86),Z1400,Z1400⟩,⟨Z2454,(R (R (R Z6226 u18 18) u82 82) u118 118),Z2454,Z2454⟩,⟨Z3517,(R Z7690 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z645 79),(R Z4795 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1545,(R (R Z5330 u36 36) u86 86),Z1545,Z1545⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6832 u104 104),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3767⟩,⟨⟨(R u79 Z786 79),(R Z4944 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1922 u102 102),(R (R Z5549 u36 36) u124 124),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2989 u42 42),(R (R Z7176 u18 18) u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩,(R Z4084 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4170,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u84 84),(R Z4989 u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1943 38),(R Z5630 u124 124),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z3085,(R (R Z7199 u18 18) u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z233 65),(R Z4414 u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1288,Z5114,Z1288,Z1288⟩,⟨Z2295,(R Z5833 u124 124),Z2295,Z2295⟩,⟨(R u127 Z3259 127),(R (R (R Z7290 u18 18) u82 82) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u74 Z496 74),(R Z4686 u124 124),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R (R (R Z1446 u84 84) u96 96) u124 124),(R (R Z5247 u84 84) u96 96),(R (R (R Z1446 u84 84) u96 96) u124 124),(R (R (R Z1446 u84 84) u96 96) u124 124)⟩,⟨(R u113 Z2532 113),Z6555,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3614,(R Z7730 u118 118),Z3614,Z3614⟩⟩,⟨⟨Z706,(R Z4864 u36 36),Z706,Z706⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5365 u86 86) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2811 63),(R (R (R Z6915 u18 18) u82 82) u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4234 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1064,(R (R Z5019 u36 36) u124 124),Z1064,Z1064⟩,⟨(R u38 Z2034 38),Z5704,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z3152 127),(R (R Z7232 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4476 u36 36),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u74 Z1330 74),(R Z5152 u36 36),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2352,(R (R Z6036 u18 18) u82 82),Z2352,Z2352⟩,⟨(R u127 Z3293 127),Z7633,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4735 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1495,(R (R Z5272 u36 36) u84 84),Z1495,Z1495⟩,⟨(R u113 Z2569 113),(R Z6696 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3672,(R Z7768 u118 118),Z3672,Z3672⟩⟩,⟨⟨(R u15 Z735 15),Z4909,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1798,(R (R Z5395 u86 86) u124 124),Z1798,Z1798⟩,⟨(R Z2881 u24 24),(R Z6990 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4276 u36 36) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1129,Z5055,Z1129,Z1129⟩,⟨(R u106 Z2116 106),(R (R Z5745 u96 96) u124 124),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3201,(R (R Z7249 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨Z366,(R Z4536 u96 96),Z366,Z366⟩,⟨Z1387,Z5187,Z1387,Z1387⟩,⟨Z2390,(R (R Z6196 u18 18) u82 82),Z2390,Z2390⟩,⟨Z3432,(R Z7665 u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u74 Z593 74),Z4767,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1512,(R (R Z5308 u84 84) u124 124),Z1512,Z1512⟩,⟨(R u113 Z2635 113),(R (R (R Z6759 u18 18) u82 82) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3735,(R Z7829 u104 104),Z3735,Z3735⟩⟩,⟨⟨(R u79 Z757 79),(R Z4931 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1868 u108 108),(R Z5510 u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2952 113),(R Z7019 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4060 u86 86)⟩⟩,⟨⟨⟨Z180,Z4338,Z180,Z180⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5076 u86 86),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2214,(R (R Z5777 u36 36) u124 124),Z2214,Z2214⟩,⟨(R u63 Z3234 63),(R (R Z7271 u18 18) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4580 u36 36),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1404,(R (R Z5205 u84 84) u86 86),Z1404,Z1404⟩,⟨Z2477,Z6254,Z2477,Z2477⟩,⟨Z3536,(R Z7698 u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z656 79),(R Z4815 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5337 u86 86),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R (R Z2699 u84 84) u124 124),(R Z6846 u118 118),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,Z3794⟩,⟨⟨(R u79 Z793 79),(R Z4949 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1927 38),Z5573,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u106 Z3008 106),(R (R Z7180 u18 18) u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4184 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,(R (R Z5002 u36 36) u96 96),Z969,Z969⟩,⟨Z1978,(R (R Z5653 u36 36) u96 96),Z1978,Z1978⟩,⟨Z3093,(R (R Z7216 u18 18) u82 82),Z3093,Z3093⟩⟩,⟨⟨Z244,(R Z4426 u96 96),Z244,Z244⟩,⟨Z1301,Z5130,Z1301,Z1301⟩,⟨Z2319,(R Z5860 u124 124),Z2319,Z2319⟩,⟨Z3264,Z7343,Z3264,Z3264⟩⟩,⟨⟨(R u106 (R u74 Z500 74) 106),Z4696,(R u106 (R u74 Z500 74) 106),(R u106 (R u74 Z500 74) 106)⟩,⟨Z1465,(R (R Z5256 u84 84) u124 124),Z1465,Z1465⟩,⟨(R u113 Z2536 113),Z6568,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3618,Z7744,Z3618,Z3618⟩⟩,⟨⟨Z711,Z4877,Z711,Z711⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5370 u86 86) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2826 63),(R Z6939 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4246 u84 84) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1071 u86 86),Z5033,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u38 Z2044 38),(R (R Z5713 u36 36) u96 96),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z3163 127),(R (R (R Z7236 u18 18) u82 82) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4498,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1343,(R Z5156 u36 36),Z1343,Z1343⟩,⟨(R u38 Z2362 38),(R Z6076 u104 104),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3318,Z7639,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z551 79),(R Z4741 u36 36),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1500,(R (R Z5276 u36 36) u84 84),Z1500,Z1500⟩,⟨Z2594,Z6719,Z2594,Z2594⟩,⟨Z3684,(R Z7800 u104 104),Z3684,Z3684⟩⟩,⟨⟨(R u79 Z744 79),Z4915,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1812,(R (R Z5406 u86 86) u124 124),Z1812,Z1812⟩,⟨(R Z2885 u24 24),Z6997,(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3990⟩⟩,⟨⟨⟨Z149,(R Z4294 u86 86),Z149,Z149⟩,⟨(R Z1154 u24 24),(R Z5061 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 (R u74 Z2169 74) 106),(R (R Z5750 u96 96) u124 124),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨Z3213,(R (R Z7254 u18 18) u82 82),Z3213,Z3213⟩⟩,⟨⟨(R Z377 u24 24),(R Z4544 u96 96),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1392,Z5191,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z6207 u18 18) u82 82) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3456,(R Z7670 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u74 Z603 74),(R Z4776 u84 84),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1516,(R (R Z5312 u84 84) u124 124),Z1516,Z1516⟩,⟨Z2654,Z6767,Z2654,Z2654⟩,⟨Z3758,(R (R Z7844 u108 108) u118 118),Z3758,Z3758⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4935 u84 84) u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1873 38),(R (R Z5532 u36 36) u96 96),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2958 113),(R Z7028 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4068⟩⟩,⟨⟨⟨Z189,Z4358,Z189,Z189⟩,⟨Z1259,(R Z5082 u86 86),Z1259,Z1259⟩,⟨(R Z2236 u108 108),(R (R Z5781 u36 36) u124 124),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3247 63),(R (R (R (R Z7276 u18 18) u82 82) u104 104) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4588 u36 36),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1408,(R (R Z5220 u84 84) u124 124),Z1408,Z1408⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6286 u118 118),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3553,(R Z7712 u104 104),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z660 79),(R Z4827 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5342 u36 36) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2739 113),(R (R Z6901 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3810⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4964 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1931 38),(R Z5579 u124 124),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z3013 u124 124),(R (R Z7185 u18 18) u82 82),(R Z3013 u124 124),(R Z3013 u124 124)⟩,(R Z4114 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4138,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z922,Z4975,Z922,Z922⟩,⟨(R u38 Z1936 38),(R Z5586 u124 124),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u127 Z3056 127),(R (R Z7191 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z194,(R Z4378 u96 96),Z194,Z194⟩,⟨Z1268,(R Z5087 u86 86),Z1268,Z1268⟩,⟨Z2248,(R (R Z5786 u36 36) u124 124),Z2248,Z2248⟩,⟨(R u127 Z3252 127),(R (R (R Z7283 u18 18) u82 82) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4638,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1413,(R Z5232 u84 84),Z1413,Z1413⟩,⟨(R u113 Z2525 113),(R Z6508 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3574,(R Z7717 u104 104),Z3574,Z3574⟩⟩,⟨⟨Z695,(R (R Z4849 u36 36) u96 96),Z695,Z695⟩,⟨(R Z1627 u24 24),(R (R Z5353 u36 36) u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2755,(R (R Z6907 u18 18) u82 82),Z2755,Z2755⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4206 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z5009 u96 96),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R Z2024 u104 104),(R Z5662 u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3124,(R (R (R Z7225 u18 18) u82 82) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u38 Z267 38),Z4450,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u74 Z1317 74),(R (R Z5138 u36 36) u96 96),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2343,(R Z5869 u124 124),Z2343,Z2343⟩,⟨(R u63 Z3269 63),(R Z7437 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u106 (R u74 Z505 74) 106),(R Z4716 u124 124),(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,⟨Z1480,(R (R Z5263 u84 84) u96 96),Z1480,Z1480⟩,⟨Z2541,(R Z6640 u104 104),Z2541,Z2541⟩,⟨Z3637,(R Z7751 u104 104),Z3637,Z3637⟩⟩,⟨⟨Z717,Z4891,Z717,Z717⟩,⟨(R Z1761 u102 102),(R (R Z5377 u36 36) u86 86),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u127 Z2846 127),(R Z6977 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4262 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1085,Z5047,Z1085,Z1085⟩,⟨(R Z2104 u42 42),(R Z5728 u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3184,(R (R (R Z7241 u18 18) u82 82) u104 104),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z335 79),Z4510,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1371,Z5171,Z1371,Z1371⟩,⟨Z2377,(R (R Z6176 u18 18) u82 82),Z2377,Z2377⟩,⟨Z3352,(R Z7647 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z565,(R Z4749 u124 124),Z565,Z565⟩,⟨Z1505,(R (R Z5301 u84 84) u124 124),Z1505,Z1505⟩,⟨(R u113 Z2621 113),(R (R Z6749 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3703,(R Z7815 u118 118),Z3703,Z3703⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4921 u84 84) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1847,(R (R Z5413 u86 86) u124 124),Z1847,Z1847⟩,⟨(R u49 Z2914 49),(R Z7011 u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z4028⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4308 u86 86) u124 124),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u88 Z1162 88),(R Z5069 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 (R u74 Z2180 74) 106),(R Z5764 u36 36),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R Z3225 u118 118),(R (R Z7262 u18 18) u82 82),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z390,(R Z4558 u36 36),Z390,Z390⟩,⟨Z1397,(R (R Z5196 u84 84) u86 86),Z1397,Z1397⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6219 u18 18) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3505,(R Z7685 u118 118),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4788 u86 86) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1532,(R Z5327 u86 86),Z1532,Z1532⟩,⟨(R Z2671 u36 36),(R Z6822 u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3763⟩,⟨⟨(R u15 Z767 15),(R Z4940 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1918 u102 102),(R Z5545 u36 36),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2978,(R Z7036 u118 118),Z2978,Z2978⟩,(R Z4078 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4152 u36 36),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z960,(R Z4980 u96 96),Z960,Z960⟩,⟨(R u38 Z1940 38),(R Z5609 u36 36),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u127 Z3063 127),(R (R (R Z7195 u18 18) u82 82) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4406,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1285,Z5110,Z1285,Z1285⟩,⟨(R (R Z2264 u36 36) u42 42),Z5825,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3256 127),(R (R Z7287 u18 18) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u74 Z491 74),Z4676,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R Z5237 u36 36) u84 84),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R u113 Z2529 113),(R Z6544 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3589,(R Z7726 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u74 Z703 74),(R Z4858 u96 96),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R Z1631 u24 24),(R (R Z5361 u86 86) u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u38 Z2773 38),(R (R (R Z6912 u18 18) u82 82) u108 108),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4216 u36 36) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,(R Z5015 u36 36),Z1025,Z1025⟩,⟨Z2029,(R Z5671 u36 36),Z2029,Z2029⟩,⟨(R u63 Z3128 63),(R (R Z7229 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z295 u102 102),Z4466,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u74 Z1324 74),(R (R Z5146 u96 96) u124 124),(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨Z2348,(R (R Z5886 u18 18) u82 82),Z2348,Z2348⟩,⟨(R u63 Z3273 63),(R Z7480 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4730 u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1490,(R (R Z5267 u84 84) u96 96),Z1490,Z1490⟩,⟨(R u49 Z2546 49),Z6664,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3644,(R (R Z7761 u108 108) u118 118),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z728 15),(R Z4901 u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1789 u36 36),(R (R Z5381 u36 36) u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2852 127),(R Z6985 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4271 u86 86) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z5052 u124 124),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R u106 Z2112 106),(R Z5739 u96 96),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3197,(R (R (R Z7246 u18 18) u82 82) u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z344 79),(R Z4530 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1381,Z5183,Z1381,Z1381⟩,⟨Z2384,(R (R Z6190 u18 18) u82 82),Z2384,Z2384⟩,⟨Z3395,(R Z7655 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R Z589 u10 10),Z4756,(R Z589 u10 10),(R Z589 u10 10)⟩,⟨Z1509,(R (R Z5305 u84 84) u124 124),Z1509,Z1509⟩,⟨(R u113 Z2632 113),(R (R Z6755 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3722,(R (R Z7826 u104 104) u108 108),Z3722,Z3722⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4926 u84 84) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z5417 u86 86) u124 124),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u113 Z2940 113),Z7015,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4054 u84 84)⟩⟩,⟨⟨⟨Z174,(R Z4326 u96 96),Z174,Z174⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5073 u86 86),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2189,(R Z5774 u36 36),Z2189,Z2189⟩,⟨(R Z3229 u118 118),(R (R Z7268 u18 18) u82 82),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4574 u36 36),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1401,(R (R Z5202 u84 84) u86 86),Z1401,Z1401⟩,⟨Z2465,(R (R (R Z6227 u18 18) u82 82) u118 118),Z2465,Z2465⟩,⟨Z3527,(R Z7692 u108 108),Z3527,Z3527⟩⟩,⟨⟨(R u79 Z646 79),(R Z4796 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5332 u86 86),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R Z2696 u84 84),Z6835,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3771⟩,⟨⟨(R u79 Z788 79),(R Z4946 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1923,(R Z5550 u36 36),Z1923,Z1923⟩,⟨(R Z2990 u42 42),(R (R Z7177 u18 18) u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4172,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z965 u84 84),(R Z4991 u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u38 Z1944 38),Z5640,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z3086,(R (R (R Z7200 u18 18) u82 82) u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z237 65),(R Z4415 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1289,(R Z5125 u124 124),Z1289,Z1289⟩,⟨Z2300,(R Z5835 u124 124),Z2300,Z2300⟩,⟨(R u127 Z3260 127),(R (R Z7291 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u74 Z497 74),(R Z4688 u124 124),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1447,(R (R Z5248 u36 36) u84 84),Z1447,Z1447⟩,⟨(R u113 Z2533 113),Z6560,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3615,Z7731,Z3615,Z3615⟩⟩,⟨⟨(R u74 Z708 74),(R Z4865 u36 36),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5367 u86 86) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2814 63),(R (R Z6916 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3860⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4238 u84 84),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1065,(R Z5020 u36 36),Z1065,Z1065⟩,⟨Z2038,Z5706,Z2038,Z2038⟩,⟨(R u127 Z3153 127),(R (R (R Z7233 u18 18) u82 82) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4482,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u74 Z1333 74),(R Z5153 u36 36),(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨(R u38 Z2356 38),Z6038,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3298 127),Z7635,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4737,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1496,(R (R Z5273 u36 36) u84 84),Z1496,Z1496⟩,⟨(R u113 Z2570 113),(R Z6704 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3677,(R Z7792 u118 118),Z3677,Z3677⟩⟩,⟨⟨(R u15 Z741 15),(R Z4910 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1799,(R Z5396 u86 86),Z1799,Z1799⟩,⟨(R Z2882 u24 24),Z6993,(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3978⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4282 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1141,(R Z5056 u124 124),Z1141,Z1141⟩,⟨Z2135,(R Z5747 u96 96),Z2135,Z2135⟩,⟨Z3203,(R (R (R Z7250 u18 18) u82 82) u104 104),Z3203,Z3203⟩⟩,⟨⟨(R Z374 u24 24),(R Z4538 u96 96),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1388,(R Z5188 u124 124),Z1388,Z1388⟩,⟨(R u106 Z2393 106),(R (R Z6200 u18 18) u82 82),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3434,(R Z7667 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u74 Z594 74),(R (R Z4768 u84 84) u86 86),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1513,(R Z5309 u84 84),Z1513,Z1513⟩,⟨(R u113 Z2636 113),(R (R Z6760 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3738,(R (R Z7830 u104 104) u118 118),Z3738,Z3738⟩⟩,⟨⟨(R u15 Z759 15),(R Z4932 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5519 u124 124),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u113 Z2953 113),(R (R Z7020 u104 104) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4062⟩⟩,⟨⟨⟨Z182,Z4346,Z182,Z182⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z5077 u86 86) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2215,(R Z5778 u36 36),Z2215,Z2215⟩,⟨(R u63 Z3237 63),(R (R (R (R Z7273 u18 18) u82 82) u104 104) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4582 u36 36) u124 124),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1405,(R (R (R Z5206 u84 84) u86 86) u124 124),Z1405,Z1405⟩,⟨Z2478,Z6262,Z2478,Z2478⟩,⟨Z3538,(R Z7705 u104 104),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z657 79),Z4822,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5338 u86 86) u124 124),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2706 49),(R Z6865 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3797⟩,⟨⟨(R Z810 u96 96),(R (R Z4950 u86 86) u124 124),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u38 Z1928 38),(R Z5575 u124 124),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z3009,(R (R (R Z7181 u18 18) u82 82) u104 104),Z3009,Z3009⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4186,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z978,(R Z5004 u96 96),Z978,Z978⟩,⟨Z2001,(R Z5655 u96 96),Z2001,Z2001⟩,⟨Z3094,(R (R Z7219 u18 18) u82 82),Z3094,Z3094⟩⟩,⟨⟨Z247,(R Z4428 u96 96),Z247,Z247⟩,⟨(R (R Z1309 u10 10) u18 18),Z5134,(R (R Z1309 u10 10) u18 18),(R (R Z1309 u10 10) u18 18)⟩,⟨Z2329,(R Z5864 u124 124),Z2329,Z2329⟩,⟨(R u63 Z3265 63),(R Z7346 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u106 (R u74 Z501 74) 106),(R Z4704 u124 124),(R u106 (R u74 Z501 74) 106),(R u106 (R u74 Z501 74) 106)⟩,⟨Z1470,(R Z5257 u84 84),Z1470,Z1470⟩,⟨(R u113 Z2537 113),(R Z6604 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3619,Z7745,Z3619,Z3619⟩⟩,⟨⟨Z712,Z4879,Z712,Z712⟩,⟨Z1712,(R (R (R Z5371 u86 86) u96 96) u124 124),Z1712,Z1712⟩,⟨(R u127 Z2834 127),Z6971,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3866⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4248 u84 84) u124 124),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1072 u86 86),(R Z5034 u124 124),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u38 Z2045 38),(R (R Z5714 u36 36) u96 96),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z3164 127),(R (R Z7237 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4500,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1364,Z5167,Z1364,Z1364⟩,⟨(R u38 Z2363 38),Z6088,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3320,Z7640,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z555 79),Z4743,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1501,(R Z5288 u84 84),Z1501,Z1501⟩,⟨(R u49 Z2596 49),Z6721,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3686,(R (R Z7801 u104 104) u118 118),Z3686,Z3686⟩⟩,⟨⟨(R u79 Z745 79),Z4916,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1813,(R Z5407 u86 86),Z1813,Z1813⟩,⟨(R u88 Z2892 88),Z6998,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z4002⟩⟩,⟨⟨⟨Z155,(R Z4298 u86 86),Z155,Z155⟩,⟨(R u88 Z1156 88),(R (R Z5062 u84 84) u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2170 106),(R Z5751 u96 96),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3216,(R (R (R Z7255 u18 18) u82 82) u118 118),Z3216,Z3216⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4546 u96 96) u124 124),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1393,(R Z5192 u124 124),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6208 u18 18) u82 82) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3458,(R (R Z7671 u104 104) u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u74 Z605 74),(R Z4780 u84 84),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1517,(R (R Z5316 u86 86) u96 96),Z1517,Z1517⟩,⟨Z2656,Z6783,Z2656,Z2656⟩,⟨Z3759,(R (R Z7846 u108 108) u118 118),Z3759,Z3759⟩⟩,⟨⟨(R u15 Z763 15),(R Z4936 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1911,(R Z5536 u96 96),Z1911,Z1911⟩,⟨Z2961,(R (R Z7029 u108 108) u118 118),Z2961,Z2961⟩,Z4070⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4364 u124 124),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1260,(R Z5083 u86 86),Z1260,Z1260⟩,⟨(R Z2237 u108 108),(R Z5782 u36 36),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3248 127),(R (R (R Z7277 u18 18) u82 82) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4628,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1409,(R Z5222 u84 84),Z1409,Z1409⟩,⟨(R Z2503 u108 108),Z6312,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3560,(R (R Z7713 u104 104) u108 108),Z3560,Z3560⟩⟩,⟨⟨Z669,(R Z4828 u36 36),Z669,Z669⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5348 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2743 113),(R (R Z6902 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3823⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4966,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1932 38),Z5581,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z3018,(R (R (R Z7186 u18 18) u82 82) u118 118),Z3018,Z3018⟩,(R Z4116 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32446 ok32446)
