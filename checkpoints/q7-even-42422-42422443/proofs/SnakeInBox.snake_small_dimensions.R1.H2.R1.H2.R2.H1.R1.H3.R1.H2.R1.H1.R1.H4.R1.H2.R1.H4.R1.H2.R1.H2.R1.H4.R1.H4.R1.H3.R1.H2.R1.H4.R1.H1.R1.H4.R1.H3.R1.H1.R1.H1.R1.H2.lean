import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s15782 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080873500) (lf 57349) (lf 57349)) (node (lf 102816619602099) (lf 846753699786424332) (lf 102816619602099) (lf 102816619602099)) (lf 7315726437) (lf 3457327)) (node (node (lf 13624270987) (lf 15034024032) (lf 13624270987) (lf 13624270987)) (node (lf 12685107381) (lf 8560172037099036901396) (lf 12685107381) (lf 12685107381)) (lf 16913375460) (lf 3482023)) (node (node (lf 14429905047) (lf 1004410478438940684) (lf 14429905047) (lf 14429905047)) (node (lf 1053962173196812426) (lf 8707809056576439468082) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 66528306077753) (lf 107212853608476)) (node (node (lf 999887088542466190) (lf 1004423676336767044) (lf 999887088542466190) (lf 999887088542466190)) (lf 15101141145) (lf 2105567) (lf 981902379597906006))) (node (node (node (lf 1204363) (lf 138546786975788) (lf 1204363) (lf 1204363)) (node (lf 1499191) (lf 8707628891700623392780) (lf 1499191) (lf 1499191)) (lf 7449944167) (lf 3547567)) (node (node (lf 10470137988) (lf 123159932829786) (lf 10470137988) (lf 10470137988)) (node (lf 2105533) (lf 891806189405683748) (lf 2105533) (lf 2105533)) (lf 13577380161132323242088) (lf 3359103)) (node (node (lf 6107144219) (lf 1044957719029415956) (lf 6107144219) (lf 6107144219)) (node (lf 7584096335) (lf 9002893916859104002108) (lf 7584096335) (lf 7584096335)) (lf 8389615675) (lf 136352529055788)) (node (node (lf 1368227) (lf 1044957723190165586) (lf 1368227) (lf 1368227)) (lf 68725718605853) (lf 2105597) (lf 10469212176))) (node (node (node (lf 13221601413) (lf 1135026961187029036) (lf 13221601413) (lf 13221601413)) (node (lf 12416639157) (lf 8560172032700990390284) (lf 12416639157) (lf 12416639157)) (lf 16712016103) (lf 3211601)) (node (node (lf 1812111379) (lf 1008923971792142422) (lf 1812111379) (lf 1812111379)) (node (lf 1459221259480481796) (lf 1098986069003108388) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16309182643) (lf 102265520603152)) (node (node (lf 51131384569877) (lf 1004396186532397094) (lf 51131384569877) (lf 51131384569877)) (node (lf 1810643) (lf 9003074085033454960744) (lf 1810643) (lf 1810643)) (lf 70926889558109) (lf 12080930928)) (node (node (lf 15570763942) (lf 846758097832804360) (lf 15570763942) (lf 15570763942)) (lf 778319) (lf 3293453) (lf 12482723856))) (node (node (node (lf 1188959098322862084) (lf 14631207002) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 103916399648939) (lf 8560054943508725055508) (lf 103916399648939) (lf 103916399648939)) (lf 15906726059) (lf 3490145)) (node (node (lf 1243008891927830546) (lf 122604941836296) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 8486466154191170060422) (lf 9002839863767970807850) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8121147479) (lf 981891931351760920)) (node (node (lf 8117414157133615890572) (lf 1004411580500721714) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12618104422856248672326) (lf 141304224653501) (lf 1008913531397734458)) (node (node (lf 33538124849165) (lf 891820483057057800) (lf 33538124849165) (lf 33538124849165)) (lf 106994141370981130044981282) (lf 3522847) (lf 1135030259721961488)))) (node (node (node (node (lf 155655) (lf 981894680399265820) (lf 155655) (lf 155655)) (node (lf 103916265447603) (lf 1044912086343516172) (lf 103916265447603) (lf 103916265447603)) (lf 7852630117) (lf 3424567)) (node (node (lf 24740957888523) (lf 963883583377424462) (lf 24740957888523) (lf 24740957888523)) (node (lf 139100906021045) (lf 9002902902068126203924) (lf 139100906021045) (lf 139100906021045)) (lf 7449960527) (lf 3342709)) (node (node (lf 31337759301653) (lf 1098955282677489676) (lf 31337759301653) (lf 31337759301653)) (node (lf 7449731147) (lf 7231970454783723536440) (lf 7449731147) (lf 7449731147)) (lf 13872496543863466164280) (lf 12080930860)) (node (node (lf 2214797329) (lf 1004413780866187334) (lf 2214797329) (lf 2214797329)) (lf 51133398278171) (lf 2023663) (lf 1135026965952036954))) (node (node (node (lf 7158066364012550996100) (lf 109963645501484) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101717107957911) (lf 6936804511016068513804) (lf 101717107957911) (lf 101717107957911)) (lf 7449927751) (lf 3260741)) (node (node (lf 5301723143) (lf 136354475212896) (lf 5301723143) (lf 5301723143)) (node (lf 1597507) (lf 1062942977795899428) (lf 1597507) (lf 1597507)) (lf 7986896979) (lf 3473791)) (node (node (lf 10537361547) (lf 122606955348004) (lf 10537361547) (lf 10537361547)) (node (lf 184725470445646) (lf 8707854098070271393852) (lf 184725470445646) (lf 184725470445646)) (lf 16980599027) (lf 1335342)) (node (node (lf 1315106069726666786) (lf 1062972122370768988) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 15101305051) (lf 3187075) (lf 1134992876326060048))) (node (node (node (lf 1543577607) (lf 100063074762798) (lf 1543577607) (lf 1543577607)) (node (lf 12416639129) (lf 9002902897670079692812) (lf 12416639129) (lf 12416639129)) (lf 1117020816129425608) (lf 3293523)) (node (node (lf 3422773267) (lf 1135026961187209306) (lf 3422773267) (lf 3422773267)) (node (lf 1630279) (lf 1062977062656868388) (lf 1630279) (lf 1630279)) (lf 13724936103172250681444) (lf 123158389325840)) (node (node (lf 85837127663781805736280076) (lf 1004411579695415334) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 16443400389) (lf 68727329235005) (lf 13087719478)) (node (node (lf 90068884532266470469812234) (lf 101158828146696) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 1827023) (lf 3277077) (lf 119860189937680))) (node (node (node (lf 1138699) (lf 16912908412) (lf 1138699) (lf 1138699)) (node (lf 138001260109995) (lf 9002812830075578630164) (lf 138001260109995) (lf 138001260109995)) (lf 1941613) (lf 3228003)) (node (node (lf 10537345173) (lf 122607894986760) (lf 10537345173) (lf 10537345173)) (node (lf 15638012103) (lf 9002893906963499352106) (lf 15638012103) (lf 15638012103)) (lf 7986667575) (lf 107212853051420)) (node (node (lf 778267) (lf 1004410481391730744) (lf 778267) (lf 778267)) (lf 16577650887) (lf 9445872513900345131228) (lf 1135009371618508858)) (node (node (lf 11068532865973856059404) (lf 1062977062656868360) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 1876163) (lf 3260709) (lf 83570400280600)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10469900316) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 134702859493557) (lf 7231871351402665394188) (lf 134702859493557) (lf 134702859493557)) (lf 7852564517) (lf 3211577)) (node (node (lf 9887652997286160605194) (lf 119860190117978) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 16980091037) (lf 8707854076080038838292) (lf 16980091037) (lf 16980091037)) (lf 16040943823) (lf 3449251)) (node (node (lf 31338296188937) (lf 1004400583371014164) (lf 31338296188937) (lf 31338296188937)) (node (lf 43435743043599) (lf 8560172056890246201400) (lf 43435743043599) (lf 43435743043599)) (lf 16712130793) (lf 1335340)) (node (node (lf 1319069) (lf 1062972120894373958) (lf 1319069) (lf 1319069)) (lf 9224371956933029675210) (lf 8658067577) (lf 1135043456478969976))) (node (node (node (lf 4630585349) (lf 13422690348) (lf 4630585349) (lf 4630585349)) (node (lf 1107986675685277862) (lf 8707691942095406694412) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 15638257863) (lf 3260743)) (node (node (lf 113259295359110) (lf 138555109113976) (lf 113259295359110) (lf 113259295359110)) (node (lf 680003) (lf 1044936275599491108) (lf 680003) (lf 680003)) (lf 7718199347) (lf 107212852977692)) (node (node (lf 14698373275) (lf 122608834625572) (lf 14698373275) (lf 14698373275)) (node (lf 50033618214931) (lf 8560235113882099269700) (lf 50033618214931) (lf 50033618214931)) (lf 16846315739) (lf 7516569635)) (node (node (lf 1368103) (lf 1099008066416705644) (lf 1368103) (lf 1368103)) (lf 16980386013) (lf 3318163) (lf 360464))) (node (node (node (lf 4764852231) (lf 138551887888430) (lf 4764852231) (lf 4764852231)) (node (lf 1515673) (lf 765693303332306964) (lf 1515673) (lf 1515673)) (lf 7449960523) (lf 3490135)) (node (node (lf 10403094675) (lf 122605479125012) (lf 10403094675) (lf 10403094675)) (node (lf 12027736550504854511682) (lf 9002776811174164250662) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16980549875) (lf 89620398571544)) (node (node (lf 103914386137229) (lf 1044957720237375526) (lf 103914386137229) (lf 103914386137229)) (lf 2007237) (lf 114852675792889672658288700) (lf 107214598438966)) (node (node (lf 1053944578863022218) (lf 846770192460890120) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 12987084341976450695200) (lf 3424537) (lf 15033171984))) (node (node (node (lf 2885902347) (lf 9298140897932261146678) (lf 2885902347) (lf 2885902347)) (node (lf 1126003273486385306) (lf 7305757411287486660628) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 13429788193594314407980) (lf 3309929)) (node (node (lf 3691192343) (lf 122609640030216) (lf 3691192343) (lf 3691192343)) (node (lf 50033081278475) (lf 8707908131370195288106) (lf 50033081278475) (lf 50033081278475)) (lf 16577781975) (lf 878301993364799516)) (node (node (lf 1319063) (lf 1004411581171810364) (lf 1319063) (lf 1319063)) (lf 1843415) (lf 9335178535360133824700) (lf 13826023502)) (node (node (lf 11142328850567594852366) (lf 6789068428839538032652) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1892547) (lf 3309863) (lf 119856968712216)))) (node (node (node (node (lf 1335429) (lf 1116978477548830748) (lf 1335429) (lf 1335429)) (node (lf 9002857885867424759956) (lf 6936741460621285212172) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 15638241477) (lf 3506491)) (node (node (lf 85771370446980) (lf 13825343566) (lf 85771370446980) (lf 85771370446980)) (node (lf 516151) (lf 1062940778772611108) (lf 516151) (lf 516151)) (lf 7584211049) (lf 3219847)) (node (node (lf 12416393365) (lf 1004411578487455764) (lf 12416393365) (lf 12416393365)) (node (lf 999912930287337614) (lf 9003002001051137835064) (lf 999912930287337614) (lf 999912930287337614)) (lf 9445854497302812360888) (lf 119859854393388)) (node (node (lf 303139) (lf 1044957722653294666) (lf 303139) (lf 303139)) (lf 9224371956382669815962) (lf 8658034785) (lf 1008889885857349648))) (node (node (node (lf 2483200005) (lf 917548) (lf 2483200005) (lf 2483200005)) (node (lf 66524279136281) (lf 9002857861673805905932) (lf 66524279136281) (lf 66524279136281)) (lf 15503777959) (lf 3244363)) (node (node (lf 1140957193) (lf 981897975981359182) (lf 1140957193) (lf 1140957193)) (node (lf 1728707) (lf 1062952873400696868) (lf 1728707) (lf 1728707)) (lf 16577880275) (lf 13086588944)) (node (node (lf 51129237069837) (lf 127558314950692) (lf 51129237069837) (lf 51129237069837)) (node (lf 12470512453668770955282) (lf 9003074065242245660740) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 16846119099) (lf 1474723)) (node (node (lf 1035927981061849222) (lf 882782497342062600) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1826911) (lf 3227913) (lf 1474576))) (node (node (node (lf 11208417415) (lf 123152819290158) (lf 11208417415) (lf 11208417415)) (node (lf 67623924949035) (lf 1098959680723779604) (lf 67623924949035) (lf 67623924949035)) (lf 109412288176133265261412394) (lf 3318163)) (node (node (lf 14161436819) (lf 122608834625599) (lf 14161436819) (lf 14161436819)) (node (lf 113812943986823) (lf 6936777505910978658346) (lf 113812943986823) (lf 113812943986823)) (lf 16712114357) (lf 878301993096364056)) (node (node (lf 8117288054694580748428) (lf 1004411579963850794) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 14832672917) (lf 139105067180253) (lf 927848738104918074)) (node (node (lf 59926403964965) (lf 882806686598234120) (lf 59926403964965) (lf 59926403964965)) (lf 876647) (lf 3359007) (lf 981897974504865808))) (node (node (node (lf 10403029131) (lf 1008908578629353530) (lf 10403029131) (lf 10403029131)) (node (lf 68723570860077) (lf 8560136008302017871892) (lf 68723570860077) (lf 68723570860077)) (lf 138554371817700) (lf 3342701)) (node (node (lf 5838921751) (lf 1004384090159480844) (lf 5838921751) (lf 5838921751)) (node (lf 12175328519691862294538) (lf 8707746006181656166450) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 2039929) (lf 927848736091652124)) (node (node (lf 1269903) (lf 1004411581708681284) (lf 1269903) (lf 1269903)) (lf 2040033) (lf 115457138689183988937637950) (lf 1335408)) (node (node (lf 11289668611578869858322) (lf 8707529812508821061644) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 1925283) (lf 3522861) (lf 10469343260))))) (node (node (node (node (node (lf 90117) (lf 819740901605031964) (lf 90117) (lf 90117)) (node (lf 8929043885775664726162) (lf 882782497342259212) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 7852597349) (lf 3162419)) (node (node (lf 11476885643) (lf 1638512) (lf 11476885643) (lf 11476885643)) (node (lf 12685107357) (lf 8707745989688981749780) (lf 12685107357) (lf 12685107357)) (lf 1957999) (lf 3195253)) (node (node (lf 7896026202252887867526) (lf 1004411577950584844) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8634058124478159274122) (lf 9003001997752602951730) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 70926621024313) (lf 1116999920441557020)) (node (node (lf 2214830105) (lf 1044957722250641476) (lf 2214830105) (lf 2214830105)) (lf 1117015867253129368) (lf 2056439) (lf 1008926176385433690))) (node (node (node (lf 1335435) (lf 1474604) (lf 1335435) (lf 1335435)) (node (lf 31339772796967) (lf 9002776796880513089548) (lf 31339772796967) (lf 31339772796967)) (lf 7986815079) (lf 3178821)) (node (node (lf 1171471) (lf 14630649946) (lf 1171471) (lf 1171471)) (node (lf 1515681) (lf 945849385739436068) (lf 1515681) (lf 1515681)) (lf 1990771) (lf 3383707)) (node (node (lf 3959644171) (lf 1062972117538930708) (lf 3959644171) (lf 3959644171)) (node (lf 6510206993) (lf 8117477222917199183932) (lf 6510206993) (lf 6510206993)) (lf 8255266907) (lf 138549404860460)) (node (node (lf 1400995) (lf 1062972121699680338) (lf 1400995) (lf 1400995)) (lf 68725987057693) (lf 2105593) (lf 981870486713761808))) (node (node (node (lf 13221666949) (lf 1117015860944044076) (lf 13221666949) (lf 13221666949)) (node (lf 1515703) (lf 8707745985290935238668) (lf 1515703) (lf 1515703)) (lf 15638257865) (lf 3162451)) (node (node (lf 3422724115) (lf 9150593984532266614870) (lf 3422724115) (lf 3422724115)) (node (lf 1459221259480481796) (lf 1062958370958917668) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 2007157) (lf 13423370256)) (node (node (lf 51131384569869) (lf 1004400584578973734) (lf 51131384569869) (lf 51131384569869)) (lf 1728709) (lf 70926889492573) (lf 138550546030716)) (node (node (lf 1400875) (lf 1062930883167813640) (lf 1400875) (lf 1400875)) (lf 1843423) (lf 3326221) (lf 102262098051088))) (node (node (node (lf 1188963496369373188) (lf 15033860192) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 103916399583387) (lf 8707628896098669903892) (lf 103916399583387) (lf 103916399583387)) (lf 16040943787) (lf 3514795)) (node (node (lf 1243006692703223812) (lf 122605478772744) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 8486466157489704943750) (lf 8707709972986590625834) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8121147447) (lf 107212585173016)) (node (node (lf 221207) (lf 1004423675128807474) (lf 221207) (lf 221207)) (lf 12618104422856248672278) (lf 139104664527037) (lf 102265521045562)) (node (node (lf 59927477723173) (lf 1044942872669356040) (lf 59927477723173) (lf 59927477723173)) (lf 1892581) (lf 3178789) (lf 1135043453861691408)))) (node (node (node (node (lf 548871) (lf 113260167282716) (lf 548871) (lf 548871)) (node (lf 134702591025331) (lf 1062926485121433612) (lf 134702591025331) (lf 134702591025331)) (lf 7315693637) (lf 3473719)) (node (node (lf 24740957921293) (lf 981897981886939214) (lf 24740957921293) (lf 24740957921293)) (node (lf 139100906021021) (lf 9002920916466635718676) (lf 139100906021021) (lf 139100906021021)) (lf 7449960495) (lf 3252619)) (node (node (lf 31337759301641) (lf 122605478903828) (lf 31337759301641) (lf 31337759301641)) (node (lf 7449731143) (lf 8117414170323392626744) (lf 7449731143) (lf 7449731143)) (lf 13872528070710259417144) (lf 100066497314860)) (node (node (lf 6509830169) (lf 1004418178912763974) (lf 6509830169) (lf 6509830169)) (lf 67626206978123) (lf 2023647) (lf 123158389456992))) (node (node (node (lf 872488965) (lf 1008908577555300396) (lf 872488965) (lf 872488965)) (node (lf 135801968418983) (lf 7231952416195958210572) (lf 135801968418983) (lf 135801968418983)) (lf 6912794663) (lf 3293509)) (node (node (lf 5301985295) (lf 138553498501216) (lf 5301985295) (lf 5301985295)) (node (lf 565315) (lf 1098971775351734308) (lf 565315) (lf 565315)) (lf 7986896947) (lf 3506559)) (node (node (lf 12550643867) (lf 122607492284452) (lf 12550643867) (lf 12550643867)) (node (lf 184724396556304) (lf 9003074060844199149628) (lf 184724396556304) (lf 184724396556304)) (lf 16980599019) (lf 1597486)) (node (node (lf 10773348923200854310916) (lf 1099000919389798492) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 16980353243) (lf 3219847) (lf 3087368208))) (node (node (node (lf 2617319431) (lf 102262098051118) (lf 2617319431) (lf 2617319431)) (node (lf 1515701) (lf 8707854071681992327180) (lf 1515701) (lf 1515701)) (lf 1925227) (lf 3342675)) (node (node (lf 5570256915) (lf 9298276025712291807322) (lf 5570256915) (lf 5570256915)) (node (lf 56630687948871) (lf 1099005860212703268) (lf 56630687948871) (lf 56630687948871)) (lf 1675405039932162148) (lf 13087146000)) (node (node (lf 86322065875085) (lf 1004413778718703654) (lf 86322065875085) (lf 86322065875085)) (lf 1810629) (lf 68726792364093) (lf 927848737836482614)) (node (node (lf 102266058326154) (lf 103358119837704) (lf 102266058326154) (lf 102266058326154)) (lf 1843297) (lf 3293461) (lf 13825064976))) (node (node (node (lf 2885787659) (lf 123157516910646) (lf 2885787659) (lf 2885787659)) (node (lf 846779546229620890) (lf 6936804515414115024916) (lf 846779546229620890) (lf 846779546229620890)) (lf 68727060930605) (lf 3309923)) (node (node (lf 12147957909) (lf 122608700391432) (lf 12147957909) (lf 12147957909)) (node (lf 15638012101) (lf 8707755008982864412714) (lf 15638012101) (lf 15638012101)) (lf 16712130743) (lf 107212853067804)) (node (node (lf 516119) (lf 1004411580903374904) (lf 516119) (lf 516119)) (lf 14430036119) (lf 9445872513900345131196) (lf 1638595)) (node (node (lf 11068532865973856010252) (lf 1099008059235991560) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 1876131) (lf 3309861) (lf 13423018008)))) (node (node (node (node (lf 1106053) (lf 138548935098396) (lf 1106053) (lf 1106053)) (node (lf 134702859460757) (lf 8707610877302113878028) (lf 134702859460757) (lf 134702859460757)) (lf 6778560549) (lf 3277113)) (node (node (lf 9887652997285959254020) (lf 1135026966287581274) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 139100905971869) (lf 8707908119275567382548) (lf 139100905971869) (lf 139100905971869)) (lf 16040911055) (lf 3506553)) (node (node (lf 10330320810210796666888) (lf 846758098034458644) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 100949364644899552838074382) (lf 8707746009480191049784) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 141303956283625) (lf 1597484)) (node (node (lf 15100813469) (lf 1099000917913403462) (lf 15100813469) (lf 15100813469)) (lf 8191345281055680184474) (lf 8658067569) (lf 702645106632753168))) (node (node (node (lf 1409392645) (lf 13825065004) (lf 1409392645) (lf 1409392645)) (node (lf 1107986675685277846) (lf 9002839847275296391180) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 16040911015) (lf 3293511)) (node (node (lf 9346855575561) (lf 8043744299713359953998) (lf 9346855575561) (lf 9346855575561)) (node (lf 1614019) (lf 1062950674377408548) (lf 1614019) (lf 1614019)) (lf 16577896691) (lf 1597475)) (node (node (lf 1286173) (lf 122609103093796) (lf 1286173) (lf 1286173)) (node (lf 12470512453668972421186) (lf 8707809066472044118084) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 16846315707) (lf 7516741678)) (node (node (lf 10847144907794593103878) (lf 666609712007053320) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 139103322218653) (lf 3326211) (lf 138546786959376))) (node (node (node (lf 4764917767) (lf 15033172014) (lf 4764917767) (lf 4764917767)) (node (lf 2039993) (lf 846758097832935444) (lf 2039993) (lf 2039993)) (lf 7449960491) (lf 3539287)) (node (node (lf 12013707411) (lf 14965792804) (lf 12013707411) (lf 12013707411)) (node (lf 12027736546106338197510) (lf 9002812839971183280166) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16443662517) (lf 107212584615960)) (node (node (lf 121506572181645) (lf 1062972118746890278) (lf 121506572181645) (lf 121506572181645)) (lf 1613973) (lf 114852675792889672121417788) (lf 1135007172595253302)) (node (node (lf 1053944578863022218) (lf 1062942977795899400) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1153045214564941984) (lf 3490073) (lf 917520))) (node (node (node (lf 5033385995) (lf 119859250413626) (lf 5033385995) (lf 5033385995)) (node (lf 1126002723126591642) (lf 7453331363877431509012) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 13429788191944845590572) (lf 3391851)) (node (node (lf 5838675991) (lf 120952453586952) (lf 5838675991) (lf 5838675991)) (node (lf 12175328519692063694914) (lf 9003074050948594499626) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16577781943) (lf 878304192388087836)) (node (node (lf 1319055) (lf 1004413780195098684) (lf 1319055) (lf 1319055)) (lf 1761481) (lf 9445872510601273245884) (lf 14362894422)) (node (node (lf 11142328850567594819598) (lf 6936642381429482881036) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1892515) (lf 3162411) (lf 123155503644696)))) (node (node (node (node (lf 1597573) (lf 1134992876326748188) (lf 1597573) (lf 1597573)) (node (lf 1098979476296319124) (lf 7231889365801174908940) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 16443613413) (lf 3522875)) (node (node (lf 9463480452) (lf 138552290541646) (lf 9463480452) (lf 9463480452)) (node (lf 516143) (lf 828755793682972708) (lf 516143) (lf 516143)) (lf 7584194665) (lf 3375485)) (node (node (lf 828750302635278484) (lf 1004413777510744084) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1071978770998050958) (lf 9003074058645175894072) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 2056315) (lf 123156241842220)) (node (node (lf 319523) (lf 1062972121162809418) (lf 319523) (lf 319523)) (lf 1810525) (lf 8657969249) (lf 85764859985936))) (node (node (node (lf 4630683653) (lf 16643981356) (lf 4630683653) (lf 4630683653)) (node (lf 171527639580696) (lf 7305793435686459179020) (lf 171527639580696) (lf 171527639580696)) (lf 1908841) (lf 3260747)) (node (node (lf 2214731789) (lf 9150566958536455831630) (lf 2214731789) (lf 2214731789)) (node (lf 1613893) (lf 1098981670956531748) (lf 1613893) (lf 1613893)) (lf 16577880243) (lf 12080930832)) (node (node (lf 51129505521677) (lf 129749620351012) (lf 51129505521677) (lf 51129505521677)) (node (lf 14698602707) (lf 8707809067571555745862) (lf 14698602707) (lf 14698602707)) (lf 9298289549712696230074) (lf 1597620)) (node (node (lf 1515687) (lf 990868890009567240) (lf 1515687) (lf 1515687)) (lf 794719) (lf 3293449) (lf 12214255632))) (node (node (node (lf 13355901063) (lf 136347495825454) (lf 13355901063) (lf 13355901063)) (node (lf 94902964506261946789871642) (lf 6936723450620822208532) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 16040960235) (lf 3375457)) (node (node (lf 1220629) (lf 122609103093823) (lf 1220629) (lf 1220629)) (node (lf 8486466157489772093634) (lf 9002812842170206535722) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16980549861) (lf 878304192119652376)) (node (node (lf 8117414157133615939732) (lf 1004423674591936554) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1098999269451923604) (lf 139105067180221) (lf 963877535123947578)) (node (node (lf 33538124898317) (lf 882808885621522440) (lf 33538124898317) (lf 33538124898317)) (lf 942183) (lf 3440927) (lf 1008926169741606928))) (node (node (node (lf 11476770955) (lf 13826064462) (lf 11476770955) (lf 11476770955)) (node (lf 68723570860061) (lf 8707709960891962720276) (lf 68723570860061) (lf 68723570860061)) (lf 15906717924) (lf 3285391)) (node (node (lf 12282175639) (lf 122604942032908) (lf 12282175639) (lf 12282175639)) (node (lf 129207314800843) (lf 9002893911361545863218) (lf 129207314800843) (lf 129207314800843)) (lf 66528440393833) (lf 963877533110681628)) (node (node (lf 1826971) (lf 909834881834975295) (lf 1826971) (lf 1826971)) (lf 1843353) (lf 2105595) (lf 16644595832)) (node (node (lf 11289920815357227327522) (lf 9002677717688710758412) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 1990851) (lf 3359023) (lf 981870486713892892))))) (node (node (node (node (node (lf 155653) (lf 900822190524940316) (lf 155653) (lf 155653)) (node (lf 8929061900174174208146) (lf 891789696731217932) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 7047258181) (lf 3309875)) (node (node (lf 13624500363) (lf 16644636792) (lf 13624500363) (lf 13624500363)) (node (lf 16980091067) (lf 9002893894868871446548) (lf 16980091067) (lf 16980091067)) (lf 7584211023) (lf 3277173)) (node (node (lf 1253401) (lf 1004423672578670604) (lf 1253401) (lf 1253401)) (node (lf 1695823) (lf 9003056040948131495986) (lf 1695823) (lf 1695823)) (lf 13872528070710259515496) (lf 1135014318951071772)) (node (node (lf 2214830097) (lf 1062972120760156228) (lf 2214830097) (lf 2214830097)) (lf 51133398278219) (lf 2056431) (lf 1117012567442522202))) (node (node (node (lf 1597579) (lf 963870381587218476) (lf 1597579) (lf 1597579)) (node (lf 93696104730989123407855638) (lf 7231925394598193938444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7047274567) (lf 3195205)) (node (node (lf 3154255887) (lf 138553095848026) (lf 3154255887) (lf 3154255887)) (node (lf 2105529) (lf 990885382684229668) (lf 2105529) (lf 2105529)) (lf 7852679251) (lf 3408255)) (node (node (lf 6107389979) (lf 1099000914557960212) (lf 6107389979) (lf 6107389979)) (node (lf 7583948817) (lf 8117513251714218213436) (lf 7583948817) (lf 7583948817)) (lf 8255266875) (lf 107214597963822)) (node (node (lf 1466531) (lf 1099000918718709842) (lf 1466531) (lf 1466531)) (lf 1567320846489067610) (lf 2105569) (lf 1008892084880637968))) (node (node (node (lf 1105927) (lf 1135030259721961516) (lf 1105927) (lf 1105927)) (node (lf 12416639129) (lf 9002893890470824935436) (lf 12416639129) (lf 12416639129)) (lf 15638241481) (lf 3227987)) (node (node (lf 5570207763) (lf 1008926170815397978) (lf 5570207763) (lf 5570207763)) (node (lf 1459221259480481796) (lf 1062964968028782628) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 68727597867123) (lf 1335312)) (node (node (lf 85837127537679366701088780) (lf 1004403883113906214) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 2007251) (lf 68727329366109) (lf 837769597188259894)) (node (node (lf 32438747504683) (lf 1098959680723648520) (lf 32438747504683) (lf 32438747504683)) (lf 1827035) (lf 3178773) (lf 1638416))) (node (node (node (lf 1188963496839159814) (lf 1474672) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 138001394393259) (lf 9002776801278559600660) (lf 138001394393259) (lf 138001394393259)) (lf 16846250155) (lf 3539297)) (node (node (lf 1243008891726479364) (lf 14965571592) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 13490512069) (lf 9002857878166480322602) (lf 13490512069) (lf 13490512069)) (lf 7986798679) (lf 1116999920173121560)) (node (node (lf 221199) (lf 1044957721042681906) (lf 221199) (lf 221199)) (lf 12618104422856248573974) (lf 139104664395965) (lf 107214866874426)) (node (node (lf 59926403915789) (lf 1062957271447273480) (lf 59926403915789) (lf 59926403915789)) (lf 1925349) (lf 3195173) (lf 1008889885857513496)))) (node (node (node (node (lf 155659) (lf 119857237147676) (lf 155659) (lf 155659)) (node (lf 134702859460787) (lf 1098955282677268492) (lf 134702859460787) (lf 134702859460787)) (lf 7315693605) (lf 3506487)) (node (node (lf 9887580933094851559428) (lf 1008923977697722454) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12685058205) (lf 8117513229723985657876) (lf 12685058205) (lf 12685058205)) (lf 7449927727) (lf 3375481)) (node (node (lf 18143619751945) (lf 1004393986301149204) (lf 18143619751945) (lf 18143619751945)) (node (lf 5302181903) (lf 8707709980683172020280) (lf 5302181903) (lf 5302181903)) (lf 13872528070710125199416) (lf 107214597963820)) (node (node (lf 6509830161) (lf 1004423676470984774) (lf 6509830161) (lf 6509830161)) (lf 51133398212635) (lf 1958111) (lf 1135030264486920288))) (node (node (node (lf 1409359877) (lf 1638444) (lf 1409359877) (lf 1409359877)) (node (lf 135801968320663) (lf 7748461250260765179916) (lf 135801968320663) (lf 135801968320663)) (lf 16040927463) (lf 3342661)) (node (node (lf 13892706443) (lf 16643981424) (lf 13892706443) (lf 13892706443)) (node (lf 581699) (lf 1098976173398310948) (lf 581699) (lf 581699)) (lf 8255332435) (lf 3539327)) (node (node (lf 14698127515) (lf 122607894986788) (lf 14698127515) (lf 14698127515)) (node (lf 184725470445584) (lf 8560181070686570725444) (lf 184725470445584) (lf 184725470445584)) (lf 16980599003) (lf 119859854393390)) (node (node (lf 1315106069256880132) (lf 1062977070374420584) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 14832853149) (lf 3285391) (lf 102258474057744))) (node (node (node (lf 4764803079) (lf 1638446) (lf 4764803079) (lf 4764803079)) (node (lf 12416622745) (lf 8707908114877520871436) (lf 12416622745) (lf 12416622745)) (lf 7315742795) (lf 3359063)) (node (node (lf 5570453523) (lf 1135030259722092640) (lf 5570453523) (lf 5570453523)) (node (lf 47834057990151) (lf 1099008059235991588) (lf 47834057990151) (lf 47834057990151)) (lf 1675407238955417700) (lf 138549404860432)) (node (node (lf 88521223348365) (lf 1004418176765280294) (lf 88521223348365) (lf 88521223348365)) (lf 2007261) (lf 114852675792889672658419804) (lf 963877534855512118)) (node (node (lf 128655344099490) (lf 129749620129800) (lf 128655344099490) (lf 128655344099490)) (lf 8657838173) (lf 3326229) (lf 14362001424))) (node (node (node (lf 5033271307) (lf 12214730806) (lf 5033271307) (lf 5033271307)) (node (lf 1126003273486450858) (lf 8117396136133673811988) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 13429788193594314408036) (lf 3178857)) (node (node (lf 12147990677) (lf 122608834625544) (lf 12147990677) (lf 12147990677)) (node (lf 127556839325892) (lf 9002902914162754109482) (lf 127556839325892) (lf 127556839325892)) (lf 16577880279) (lf 98966986522652)) (node (node (lf 86441664369572614215221262) (lf 1044957721445335096) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 135804116066455) (lf 9445872513900345000124) (lf 119860190797914)) (node (node (lf 61026049777679) (lf 666609713080860684) (lf 61026049777679) (lf 61026049777679)) (lf 1925351) (lf 3326245) (lf 113259898847256)))) (node (node (node (node (lf 1138821) (lf 7896134290838605381660) (lf 1138821) (lf 1138821)) (node (lf 846777897163571348) (lf 9002758782482003574796) (lf 846777897163571348) (lf 846777897163571348)) (lf 15906709733) (lf 3359035)) (node (node (lf 9887652997286160605188) (lf 119860592590926) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1135011022429913244) (lf 9003056024455457079316) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 131407344877774) (lf 3539321)) (node (node (lf 10330428900450345598996) (lf 1004406080929234964) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 131405532717255) (lf 8707809059874974351416) (lf 131405532717255) (lf 131405532717255)) (lf 16712114409) (lf 113262784528428)) (node (node (lf 1319065) (lf 1004418179181199434) (lf 1319065) (lf 1319065)) (lf 9224371956933029675162) (lf 8658067553) (lf 83565836697616))) (node (node (node (lf 2483134469) (lf 14630469676) (lf 2483134469) (lf 2483134469)) (node (lf 1107986675685179542) (lf 8117414146134136815628) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 16577781959) (lf 3342663)) (node (node (lf 1140973577) (lf 8265105228598277226574) (lf 1140973577) (lf 1140973577)) (node (lf 1630403) (lf 1098979471933243428) (lf 1630403) (lf 1630403)) (lf 16846332147) (lf 107212584452112)) (node (node (lf 33537051025429) (lf 122609640030244) (lf 33537051025429) (lf 33537051025429)) (node (lf 12470404365078690807826) (lf 8707908145663846449220) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 16846250203) (lf 100067639058486)) (node (node (lf 10847144912192639614982) (lf 76968229961736) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 16980353181) (lf 3178761) (lf 376848))) (node (node (node (lf 4765048839) (lf 917550) (lf 4765048839) (lf 4765048839)) (node (lf 1531963) (lf 990873288056274964) (lf 1531963) (lf 1531963)) (lf 8255266891) (lf 3359067)) (node (node (lf 12013723795) (lf 122606687084582) (lf 12013723795) (lf 12013723795)) (node (lf 12027736550504384708614) (lf 8560172046994641551398) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 139104933028069) (lf 107212584632344)) (node (node (lf 121508719730829) (lf 1099000915765919782) (lf 121508719730829) (lf 121508719730829)) (lf 2007189) (lf 114852675792886373586534460) (lf 12483584058)) (node (node (lf 33538124898341) (lf 882803388063301640) (lf 33538124898341) (lf 33538124898341)) (lf 843877) (lf 3522841) (lf 16643981328))) (node (node (node (lf 5033517067) (lf 123157785346106) (lf 5033517067) (lf 5033517067)) (node (lf 1548349) (lf 7748479269057321205780) (lf 1548349) (lf 1548349)) (lf 13429788193594314358828) (lf 3178861)) (node (node (lf 3691175955) (lf 122610311200776) (lf 3691175955) (lf 3691175955)) (node (lf 12175256455500754599946) (lf 9002839868166017318962) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16577650871) (lf 10940022812)) (node (node (lf 1826977) (lf 1004423675799896124) (lf 1826977) (lf 1826977)) (lf 2040023) (lf 1056887) (lf 14631329882)) (node (node (lf 1466419) (lf 8117234002149041668108) (lf 1466419) (lf 1466419)) (lf 1990891) (lf 3375405) (lf 10201464856)))) (node (node (node (node (lf 1138823) (lf 9298275991627431346204) (lf 1138823) (lf 1138823)) (node (lf 1098981675319574676) (lf 7305676342096147333132) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 15906676933) (lf 3277117)) (node (node (lf 10470137994) (lf 123159664394326) (lf 10470137994) (lf 10470137994)) (node (lf 1548473) (lf 846770192460890148) (lf 1548473) (lf 1548473)) (lf 8657969261) (lf 3391869)) (node (node (lf 1269787) (lf 1004418175557320724) (lf 1269787) (lf 1269787)) (node (lf 1071978770998018190) (lf 8117450201319434911804) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 8389615731) (lf 123158389325868)) (node (node (lf 352291) (lf 1099000918181838922) (lf 352291) (lf 352291)) (lf 68725987057755) (lf 17249050873) (lf 819740897712504848))) (node (node (node (lf 4630814725) (lf 16912449580) (lf 4630814725) (lf 4630814725)) (node (lf 171531867463734) (lf 7748515293456293724172) (lf 171531867463734) (lf 171531867463734)) (lf 1621357445551800420) (lf 3293515)) (node (node (lf 2214731785) (lf 8265123247394833252438) (lf 2214731785) (lf 2214731785)) (node (lf 178127595151426) (lf 1044942872669356068) (lf 178127595151426) (lf 178127595151426)) (lf 16846315731) (lf 100066497314832)) (node (node (lf 33537050976269) (lf 129757338239012) (lf 33537050976269) (lf 33537050976269)) (node (lf 16309248211) (lf 8707908153360427843666) (lf 16309248211) (lf 16309248211)) (lf 2072701) (lf 119858848358490)) (node (node (lf 1908903) (lf 1062926485121237000) (lf 1908903) (lf 1908903)) (lf 778331) (lf 3326217) (lf 1135007169977434128))) (node (node (node (lf 13356032135) (lf 1638580) (lf 13356032135) (lf 13356032135)) (node (lf 94905178124558541550665754) (lf 6936741465019331723284) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16846266603) (lf 3408225)) (node (node (lf 15944596496403) (lf 122609640030271) (lf 15944596496403) (lf 15944596496403)) (node (lf 7896134315035445444742) (lf 6936804527508742930474) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16980549813) (lf 10939990040)) (node (node (lf 8117414157133615939724) (lf 1044957720505810986) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 65426781003847) (lf 141304224719085) (lf 981891933633462330)) (node (node (lf 59927477723179) (lf 1062952873400696840) (lf 59927477723179) (lf 59927477723179)) (lf 942187) (lf 3473695) (lf 1135026961187029008))) (node (node (node (lf 13624254603) (lf 14362935382) (lf 13624254603) (lf 13624254603)) (node (lf 68723570745373) (lf 9002857866071852417044) (lf 68723570745373) (lf 68723570745373)) (lf 16913375466) (lf 3375473)) (node (node (lf 12282159251) (lf 1004393985764278284) (lf 12282159251) (lf 12282159251)) (node (lf 1053962173398212802) (lf 9002902918560800620594) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 66528440295481) (lf 981891931620196380)) (node (node (lf 1237135) (lf 1004413780731969604) (lf 1237135) (lf 1237135)) (lf 2040009) (lf 2105591) (lf 16912769148)) (node (node (lf 11289920813158002606098) (lf 765688905285795852) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 8929278100447367282850) (lf 3408175) (lf 1008892084880769052))))) (node (node (node (node (node (lf 90119) (lf 13423050780) (lf 90119) (lf 90119)) (node (lf 8929061901273685835922) (lf 945832893064970252) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 7047258149) (lf 3359031)) (node (node (lf 1155085) (lf 16913072252) (lf 1155085) (lf 1155085)) (node (lf 103916399665309) (lf 8707754996888236507156) (lf 103916399665309) (lf 103916399665309)) (lf 7584210991) (lf 3309941)) (node (node (lf 13745439023113) (lf 1044957718492545036) (lf 13745439023113) (lf 13745439023113)) (node (lf 5302214727) (lf 9003074055346641010738) (lf 5302214727) (lf 5302214727)) (lf 13872528070710259515448) (lf 13086605356)) (node (node (lf 6509830173) (lf 1099000917779185732) (lf 6509830173) (lf 6509830173)) (lf 67626206978131) (lf 2056415) (lf 1135026963804553306))) (node (node (node (lf 1597587) (lf 1008906378532012076) (lf 1597587) (lf 1597587)) (node (lf 93696104730989123407757334) (lf 9002812825677532119052) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7047274535) (lf 3227973)) (node (node (lf 5301723147) (lf 15033303136) (lf 5301723147) (lf 5301723147)) (node (lf 140750106329248) (lf 1044928579017981988) (lf 140750106329248) (lf 140750106329248)) (lf 7852679219) (lf 3441023)) (node (node (lf 10537361555) (lf 122606686879780) (lf 10537361555) (lf 10537361555)) (node (lf 7584096273) (lf 8707809062073997606972) (lf 7584096273) (lf 7584096273)) (lf 8255135803) (lf 107214866432046)) (node (node (lf 1315075282931302404) (lf 1044957723861254236) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 1567305453124927516) (lf 3162371) (lf 1116978477548142608))) (node (node (node (lf 1006706695) (lf 1135043453861691436) (lf 1006706695) (lf 1006706695)) (node (lf 16711622839) (lf 8707754992490189996044) (lf 16711622839) (lf 16711622839)) (lf 16712016073) (lf 3277139)) (node (node (lf 5570224147) (lf 1117012562409291866) (lf 5570224147) (lf 5570224147)) (node (lf 1026930679425286276) (lf 1062970465587003428) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 68727597867109) (lf 113254932439056)) (node (node (lf 85837127663781805736280084) (lf 1004410480183771174) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1728661) (lf 68727329366077) (lf 109964250497078)) (node (node (lf 90068884478223274941366282) (lf 93461307228168) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1827031) (lf 3195157) (lf 117661166649360))) (node (node (node (lf 1188963496839159812) (lf 16644472952) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 102816351084699) (lf 8117369114535909539860) (lf 102816351084699) (lf 102816351084699)) (lf 15772246187) (lf 3162467)) (node (node (lf 1243008891927830532) (lf 122606686879752) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 128106595147973) (lf 8707746001783609655338) (lf 128106595147973) (lf 128106595147973)) (lf 7986798647) (lf 1134996726496591896)) (node (node (lf 516123) (lf 1062972119552196658) (lf 516123) (lf 516123)) (lf 14430134471) (lf 139104127525053) (lf 1116999922454822970)) (node (node (lf 59927477723149) (lf 1062964968028782600) (lf 59927477723149) (lf 59927477723149)) (lf 1990885) (lf 3227941) (lf 83570400264216)))) (node (node (node (node (lf 286739) (lf 123155772080156) (lf 286739) (lf 286739)) (node (lf 134702322573461) (lf 6936723446222775697420) (lf 134702322573461) (lf 134702322573461)) (lf 7852564549) (lf 3522871)) (node (node (lf 9887652990688889487364) (lf 117661166862422) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16980091061) (lf 8707809040083765051412) (lf 16980091061) (lf 16980091061)) (lf 7449731119) (lf 3424633)) (node (node (lf 31337759285257) (lf 1004396185324437524) (lf 31337759285257) (lf 31337759285257)) (node (lf 61028197556295) (lf 9002857885863061717048) (lf 61028197556295) (lf 61028197556295)) (lf 136905775554793) (lf 107214866432044)) (node (node (lf 10805813401) (lf 1044957722384859206) (lf 10805813401) (lf 10805813401)) (lf 104576584825608357357961242) (lf 1153058960071049438) (lf 138549404860528))) (node (node (node (lf 2483101701) (lf 123158724870188) (lf 2483101701) (lf 2483101701)) (node (lf 828762948696850582) (lf 8117396131735627300876) (lf 828762948696850582) (lf 828762948696850582)) (lf 16577798375) (lf 3162439)) (node (node (lf 13892706439) (lf 16912449648) (lf 13892706439) (lf 13892706439)) (node (lf 614467) (lf 846777889042399268) (lf 614467) (lf 614467)) (lf 8255332403) (lf 13086515216)) (node (node (lf 12550627467) (lf 122608700391460) (lf 12550627467) (lf 12550627467)) (node (lf 63228026216531) (lf 8707755023276515573828) (lf 63228026216531) (lf 63228026216531)) (lf 16980598971) (lf 123158389325870)) (node (node (lf 10773348923200854310916) (lf 1099005867393450088) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 139103053766813) (lf 3293443) (lf 13422133264))) (node (node (node (lf 2617368583) (lf 123158724870190) (lf 2617368583) (lf 2617368583)) (node (lf 16711622837) (lf 9003074034455920082956) (lf 16711622837) (lf 16711622837)) (lf 7315742763) (lf 3424599)) (node (node (lf 10134659219) (lf 1135043453861691504) (lf 10134659219) (lf 10134659219)) (node (lf 56630687883271) (lf 6936741474914936373286) (lf 56630687883271) (lf 56630687883271)) (lf 139104933028083) (lf 878287699444989976)) (node (node (lf 103914654638221) (lf 1004423674323501094) (lf 103914654638221) (lf 103914654638221)) (lf 1810581) (lf 114852675792889672658419772) (lf 100066497790006)) (node (node (lf 128654337392778) (lf 882796790993436680) (lf 128654337392778) (lf 128654337392778)) (lf 6510321697) (lf 3375385) (lf 14630469648))) (node (node (node (lf 2885804043) (lf 8265105215404137693238) (lf 2885804043) (lf 2885804043)) (node (lf 1126003273486450842) (lf 7231970434992514236436) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 13429734148749317144620) (lf 3211625)) (node (node (lf 1237015) (lf 122609103093768) (lf 1237015) (lf 1237015)) (node (lf 58829979639883) (lf 8707854088174666743850) (lf 58829979639883) (lf 58829979639883)) (lf 16577880247) (lf 819744752848519196)) (node (node (lf 1319067) (lf 1004410481660166204) (lf 1319067) (lf 1319067)) (lf 9076798001593970114710) (lf 9445872513899808129212) (lf 13423370352)) (node (node (lf 11142328850567594852390) (lf 6272559594774731063308) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1990887) (lf 3162407) (lf 117657945423896)))) (node (node (node (node (lf 1204357) (lf 981870488190664732) (lf 1204357) (lf 1204357)) (node (lf 1098981675520925874) (lf 6789167508031340363788) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 16443580645) (lf 3391803)) (node (node (lf 85771370446980) (lf 123159127523406) (lf 85771370446980) (lf 85771370446980)) (node (lf 516155) (lf 9003074038853966594068) (lf 516155) (lf 516155)) (lf 7584211053) (lf 3187075)) (node (node (lf 10330428900450345598984) (lf 1004410478975811604) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1071978770998051014) (lf 8707854095871248138296) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 17249018089) (lf 117660831105068)) (node (node (lf 1843361) (lf 1004423676739420234) (lf 1843361) (lf 1843361)) (lf 9224371956933029609626) (lf 8658034801) (lf 10200743952))) (node (node (node (lf 4630618117) (lf 15033172012) (lf 4630618117) (lf 4630618117)) (node (lf 1515577) (lf 8707709956493916209164) (lf 1515577) (lf 1515577)) (lf 16577781927) (lf 3162443)) (node (node (lf 18143082815497) (lf 8265123242996786741326) (lf 18143082815497) (lf 18143082815497)) (node (lf 1663171) (lf 1044938474622779428) (lf 1663171) (lf 1663171)) (lf 16443662515) (lf 107212852920336)) (node (node (lf 51129237069845) (lf 122610311200804) (lf 51129237069845) (lf 51129237069845)) (node (lf 12470512451469747699730) (lf 9003056050843736145988) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 16846250171) (lf 102266662314042)) (node (node (lf 15503646887) (lf 765688905285599240) (lf 15503646887) (lf 15503646887)) (lf 1135030266232520860) (lf 3211529) (lf 7516569616))) (node (node (node (lf 11208351879) (lf 981902372551442478) (lf 11208351879) (lf 11208351879)) (node (lf 32439015923739) (lf 1062930883167944724) (lf 32439015923739) (lf 32439015923739)) (lf 7181262891) (lf 3277149)) (node (node (lf 12013756563) (lf 122608700391487) (lf 12013756563) (lf 12013756563)) (node (lf 127007486189767) (lf 8707745999584586399782) (lf 127007486189767) (lf 127007486189767)) (lf 16980582645) (lf 98966986489880)) (node (node (lf 6936696433977169445004) (lf 1004410480452206634) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 16443482309) (lf 139105067245805) (lf 13087752250)) (node (node (lf 24741897609229) (lf 1098976173398310920) (lf 24741897609229) (lf 24741897609229)) (lf 876645) (lf 3391773) (lf 16912449552))) (node (node (node (lf 9597722763) (lf 12483166266) (lf 9597722763) (lf 9597722763)) (node (lf 33539064438813) (lf 8117414150532183326740) (lf 33539064438813) (lf 33539064438813)) (lf 138554371817700) (lf 3244397)) (node (node (lf 5838659603) (lf 127558314950664) (lf 5838659603) (lf 5838659603)) (node (lf 12175328513094792527882) (lf 8560172053591711318066) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 9150697582724241866934) (lf 13087506460)) (node (node (lf 1269911) (lf 1044957721713770556) (lf 1269911) (lf 1269911)) (lf 1843401) (lf 1007727) (lf 15033983072)) (node (node (lf 63225878470707) (lf 8559955859918876213260) (lf 63225878470707) (lf 63225878470707)) (lf 1925315) (lf 3391789) (lf 9298140881439586730008)))) (node (node (node (node (lf 1597575) (lf 123151745138732) (lf 1597575) (lf 1597575)) (node (lf 1098981675520925844) (lf 8560054939110678544396) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 1892455) (lf 3350935)) (node (node (lf 85771370446980) (lf 14362214486) (lf 85771370446980) (lf 85771370446980)) (node (lf 1548449) (lf 882798990016725028) (lf 1548449) (lf 1548449)) (lf 8657969257) (lf 3416479)) (node (node (lf 3959660571) (lf 1004423673115541524) (lf 3959660571) (lf 3959660571)) (node (lf 8781650092016033906830) (lf 8560172059089269456956) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8389615707) (lf 136350381572140)) (node (node (lf 417827) (lf 1004423677276291154) (lf 417827) (lf 417827)) (lf 53332555816989) (lf 17249050849) (lf 837755296490422288))) (node (node (node (lf 10000375941) (lf 1008926169741606956) (lf 10000375941) (lf 10000375941)) (node (lf 171531867463704) (lf 8117450174931155845132) (lf 171531867463704) (lf 171531867463704)) (lf 1621361843598311524) (lf 3490127)) (node (node (lf 1204243) (lf 981902374027870294) (lf 1204243) (lf 1204243)) (node (lf 178125514752004) (lf 1062957271447273508) (lf 178125514752004) (lf 178125514752004)) (lf 16846315699) (lf 107214597963792)) (node (node (lf 51129237020685) (lf 134155384815652) (lf 51129237020685) (lf 51129237020685)) (node (lf 8929206034056095482002) (lf 8707908158857985982556) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 68727732084829) (lf 123157383241824)) (node (node (lf 1908921) (lf 81366276538376) (lf 1908921) (lf 1908921)) (lf 778327) (lf 3244301) (lf 109963645501456))) (node (node (node (lf 13745036271623) (lf 13825900622) (lf 13745036271623) (lf 13745036271623)) (node (lf 94905178124558541550600218) (lf 8117333085738890510356) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 15906726091) (lf 3440993)) (node (node (lf 10182728842672787832836) (lf 127558314950719) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8486430125394151096454) (lf 8707691958588081111082) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9298276040563618513076) (lf 13087473688)) (node (node (lf 8117414155484147122316) (lf 1062972119015325738) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 47834326425623) (lf 141304224653533) (lf 1008908582051905594)) (node (node (lf 59926403964941) (lf 1098981670956531720) (lf 59926403964941) (lf 59926403964941)) (lf 876579) (lf 3490079) (lf 123152819290128))) (node (node (node (lf 11476787339) (lf 14631370842) (lf 11476787339) (lf 11476787339)) (node (lf 1423205656064114732) (lf 8117450179329202356244) (lf 1423205656064114732) (lf 1423205656064114732)) (lf 138554371817700) (lf 3408241)) (node (node (lf 12282159239) (lf 1004406080392364044) (lf 12282159239) (lf 12282159239)) (node (lf 981897982089117834) (lf 9002920932959310135346) (lf 981897982089117834) (lf 981897982089117834)) (lf 70926621122665) (lf 1008913529384468508)) (node (node (lf 1826967) (lf 1004418178778546244) (lf 1826967) (lf 1826967)) (lf 1646745) (lf 2105583) (lf 16913031292)) (node (node (lf 11289920815357025861650) (lf 828739301008506892) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1876069) (lf 3440943) (lf 85769423536156))))))
set_option maxRecDepth 524288 in
private def p15782 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x71a5b7c11f0a42097a34ec461177d19d60e2825e89cf19a432783648327167c0c9448d8bda18b21ccc17d0235097629c8398838f148408f8297074616540c383bb0cb6197430a85d70d0a097c12e81470292154c2a8869d00d6113c25380c308de19d432386030bc2071c0fe84e7091a199a04cc03f01312d7e092852704bd2d7607d8234969b04b41cb43b388720b820c7c18f01d205620b2c67d0bf618540b281f083270ecc0c946ad823e05220c9c19307a505960b2825e871f147c1c746ab87a2154c354c6850cb91a9e0b6866a8d4b103c5da46a38b2a1a7e1d183d08d3b154420485528d330eec5ae4697805e2dca348c40916dd1a2e0188b9c839b06840e6468187862e42331c19916bd19661558b7e8c7f077c5c442ad855a2d32310c19916e905862ce816081a3068c06841f9833e07e20d3c199034d07c614d81f0838f06740e342d1855a0b4216ac2ad05a9089e14c8226836b066c0da41b3833606ca0f9c29b03e50bde15782f683df0a6c0f741ad833206b20d4c199035107fe0cf81fe83f7067c0fd433785620cda169c2ad05a50cce1588332866b0ac419a45db8c42176a30dc6210c35183e310860e8bf318842fc45d58c4217520b6c66302d9187e331863e8ba7198c2e940118c3e00422f6c61f0bd9170e30f85c28b7b187c2de45af8cb216ba2e0c6590b81192632c86488c031a04300464f8d22193a22cc69f08b11a1634f869c8c2f1a7c30b45f78d3e17da333c6a30ccd16ce35185b28cab1a8c32a464d8d46193230ac6a30c29181e35186068cf719ec34246578cf6195a30ec67b0c39184e33d86128c731a2c31c45bf8d1616fa320c6990c81184634c86108bc31a5c2f045a78d2e169a321c6970c8515e635485788d431ab42bc46738d4a15e2335c6ab0af119a635385788ccf1a842bc44598ce611621f0c66907c1178633383e08bbf19ac1f0416d8bbe05b22eec5dd02d9176e2f0816c8bb3176c0b645b38bb205b2008c5b3002116be2d780108b4f169c008425b852e096a12ec29704b9097e14b825e871f0ef41c74361877e0d821b1c3bf06c50d961df836486270f0418942f5855e0bd217cc2af05f10bce15782f286730ac419c43d187760f425bec2b716f9036626080d896f30adc5bc4b6385562d8a0d7c40d035d2d561598b54867b0f1419e4b4b875e2d2a18fc3c9063d072e0d181ca839f068c0e74bbf83460732163c2b3058d0e461e2839086070adc18142ff856e0bfa17ec2b705f90c661e48318862f0f2418b431d87920c720dcc1a103712d2603f8b4884070694101433f85720cfa170c2b505c10dbe1e3836e840f06941034205834a08120e9c1a303a50b8e15a82e285bf0ad416f42db856a0b6a16ec2b505b90c0615b830087330f141cc4395878a0e521c9c3c507250e5e1e2839687a70f0c1e94bb1856a2ec20e8c1a303a12ef620b84de9777045432f85d18d2217425dcc03b05892ede06282c28ca3198c32846098d2218225dac4cb0d0f0b1431586869767172c3434bb180ba10e41714baf8a5e09b25d6c65f0d1f1a4434742c3855600ec0718b9505852eae0b7817702352ea65d4818f02ee056a21bc4370866163a0fec19f03f92ea60c7811a974f14bc1374ba58b420a9a5d1c425009a10fc03186718ce216ee32c85ba974304ac0ae41d188ce02140e84b9f880a10fa0e4c19d00d607222d4c1df0b512e7620282c29737228c457839d114d0b0601b82c08b53102c22782ab033a01ac01b85a88c5719643154b5f818a00e45af8b9996ae038a2e5c6590b952e5e20d856309bd2e5631685cd8c3e173229dc3ed07de14ea5c9c5a5032e0a9a5c8c5a507a515be2d0856e971f121c14d80a503e12e3615582c188160b025c5c0b90fa12e260358b6c970f0ad41e483c705c5180e34b8602970b20dc23588aa97072e0c208840d16712e0e55f84091581036606c833e844b0a641124b818b6e18925bfc03105812df603e82fe8f970c9c19087ca8bf71a8c2fd4b7b8cba175e34f85d6814314ac29483fc813b027400a80a096f301f4180433d8a620cf41ca4b77882a117c23d46618cc619820b0c4d70ad9057e0af816f02c12dd620381ac96e706ac5a8c0610cdf17942dbc6990b6d16ae31285ab0cde2d425b8c6770bcd2dbe2a2847296db00ac05c808e96d718bc3114b698ace03fa15ec2ab057906be0cc803503ca06ba162c2ab05892d9e31386778d1619da2d8c62b0b6217ce2f581aa8b5307242f985a90c460b125b2c4f5020208ca31bc6370d2e188a5b1c40f00760b125b0c0c501c92d7e20881ae96bb061c0b683d10bb21a8c32d4b5b85621294062833896b303945abc5e90b9319ec2e44b5580820b1a23ac5d30cc61a4a238c5110a2e163a1ebc47507ae11c25a9c44d08e52d461ed843e954b0f6421e40d180f6073a067c0d1019e06022b9c1dd154915c62b8857b0ae50c6e1e4831a8c6717c432c8632969f1a5c31b462f8b5218ba323c6970be516b62d68646969b1094169463d887e17be2d5866e890316c431e447d8d2e17ba07fc48107ca11f207ec0ff01fa00a25a5c52d025a0e525a4c1a103952d1e0b8817702b92d162c0857f056a0adc18f41ab833206aa5a1c881064e1f124dfc05700b2060215fc2ab057d26ce5a189b3005600bc4f649b3968626fc01a89b2968700b401980391369) (q (ReplayFast.packedGroup 6 0x31f44cc8033089a063c4c187c7134e1f644d083850c8a13d44d784a50672003400282f90c6e2e32322c44d0c8a16b431c862905f2000c5c644f59112063c4c187d9134200cc01d80c509e91f66019818f13060f1c1e282b901b225941a389210076030c27ac4f517191f1e64087c7001a000c27a87d88f8f1f643118b4f006631f44cc844d05f20d3c49087ed0f8e26823f6c18f130600ec3ec862d0b9a0f1c1e282b901b205fc4b247d98066063c4c18b8d007632023e3c7c7066223dc019818f1306102c63e8999089a0abc1e383c9006219643118b4f05ee0c1c4c78bb112a2066c2c5c04b0b4d063e1a189a106a226bc63e8999006611a43f685870b020f141a5837f134e15a41c28545112500ce019818f06a2260a0c7c03306aa248401d818f058a104c49c418f80660d144d08355124200ec06284f4806700cc4d3834f0066269c1a08921134203140c743b787c630ca0c7c033134e0d2c4c1803b135e13d45b140338066241c4d687ed031e260c20e837f16a9063e1cd87ed07860f1415d818f01d603a411ac86310020e7c430418f930626bc1e383c512420d6c01d8b630572036431689650b9a05fe06180e2806700cc0bf8345134105fe1a68355134e31f44cc83850fda021c0bd818f078a248409f837f1011037e05c83070fb100ce4d68033134e0d3c49080df07860f14099813d076e159c4bb403382fe00cc01b8b95124105fe4d78bfb06a605fc1a389a082ff26bc4c1840f058a18b42de86230c8631f44cc87ed094a0e1419c8c53017e2594075811906fe23dc0bf8c2f131d05fe0bf83c70b160f245d882db046a0fbc1014bfb924204fc49c841117f6039a348c1df0d210bfe1e383c507920bfc17e802107ea0cfa27ac4f50c5931f61e283c918fa2df44834c81869e248263ec93918f226b463f895d18fa17042f581ae98ff0f141e4808508ce0c0a63ec03518f226b40f28c29017223da63dc53d076d0c461af835d06220c3c35340df869e0d2c1a0834d1242260c4d089af00762d8c06280de8fdb0f0c3f687f306421fd23f6c3c90fd902a605380a90b4d2ece1e383c512050b761e383c507920b6c16e83ed003a0c0a5cac353130522fe26e856c917b2ecc266488986aa24823f7c03d1271037e5ca80de8f8f1f1c1bf87ee8f8f0f0c1e483c70f8e223419188888b7f0f0c1e3889c8b7316fc2dc48b387860f1c1e283c9117a22fc19088b28fdf0f1c3f749038572036247ec903176223f263cc3c5079231de22f82fc8aab16542aa4c75895e14840ff43b380ba0eca639c289174d31c602a81b2988f01b46234c6583ae274a2f9c5c10be519260f08c648c0b314c324860498df0cdc00482d498db14b41c84c6b88c211fa634c46108f5319e20381aa98cb04f45ac81aa98c701b4047446f893611ba630c425009a0b4a62fc52f0ad531762138bcc98b7109421f44f58b9a038a080c4f50201316601a802f1371315e209803d035904a6209812898a703346294c55882600f40d545b1882616c2629c4b10671305660a866a809f066c037804f002131462d385c4802f005c010809a989f007404d4c0b802e008404f468998161a22626c3f508fd312e0258062989307940d54691889e1a42623c38505f131162f185eb0bca18bc2dd85ef055b109402682ac988706a45b8cb7108dd309e61386789883126c21e4b5381260e845a94c3f860e0bda5b6c5c116d930f6212843c987714542244c3980620b145c08060986f00c431686250b7a17bc0318239173d303e5df8c0f039530d62dd8c2e8bb318242ec4c3387da11da618c3e307da11ea23ac47502290af631582bc985f01340314c2d8072043c5f544df87ea137a615c04d021e018a614c06b011d309e2f681aa984b18b4611c5ed0c410ab6156806118430c9421e4c1f8ca219aa60ec02f0c41306e22b82f69833178c0d64c17870a2032318c3370b5a18c25c4c4071712188260ac3c1015605b22d7c5af0bd5304e21c805d03712d5e01c810f16ad304617e82ff181f0fb400e81b8981b117c5bc4c0b8bda06b2604c45f08ed301e20c82eb16a930160718bb30995300e0358092825300f4094862096af038c5ab86209803013416a4bff80722ff60718bfb96ae06b25fcc41317ef00f40d685eb0c562f7e01e8bde97eb129c2654bf3852e148433345b1807a16c415e44bb897e12ea2a9c5210aa52fc601c81a697df1384079836497db00bc2088beb80c619bc0d64be9809600c40318b81057d174e27080f30b32062c08a85cf0ba6193434983650a160b245f3c43b05d92f96098853907291aa62ca86a88d03065c3404b6f84fa07145b74be381e613841b14be183ea130c10e4bdf88260b125eec60f0cc9089e11c80f109c6089a5c2cb85114d2f6e1ce83a30ff50406080836e97b3062c08b4bd789c2141a412c0f101e620925eac12b03012f4e2cd846b0a3e0e742a94bd18322092c5d24bcf80f6183623081ce89d31f544548327115903e607c84e902da18341124bcd809606d2354c3d10d5215425e5c60f0d412f2619f835a87270ae415b8392978f07145c7825f0c2e17f25e2c179072d2f0e2e1862c97831aa41e84bb5886a0b8216cc2d9063104a624682c4824f049c0948028973b13b42c74b918a6609bc25dc4bb0b1d2e2621f8b7f8bde17925bac5a716e7178c0d541c784f6) (ReplayFast.packedGroup 6 0x461c4852311b600dc20282c50c4a1904311862d07be0aac1e183b9014e031c2df8331002202a403580ba80230f1c1e48331041600444c4804b1762252a05dc48911b60f0c1dc888106fa22a427d84ff0cd619cc0b684590176126c19640c78c860f74063833701e622041bf87f2814f12241c48523006e101416286290cf618b42e186230c8618bc1ee839d099213ec27f866b0c3e029c18982cf06be0b2a053c0a702310b3e1e7816c859b175435042cb87ba0f64637420b86620b342d34119806e0e7c191808c81ef01cc027800f006e00cc20282c501ee24fc31685ed006e188207bc3dd009e01cc00780370066101416286230c860e1419c8333001218a433d84cb080a0b1431685bd0a0203dc082811900c623a207bc50109f20f0c1e3838307860f1445085d30fe1003e1a3803307860f1c4be898712fe100c252820b09f214044b4811907060b2400780f7125d003e1c282af188e18ec24085ad0bbe003c19c42c9878e0f242138425057f251c5d8897881ef235c01984fb09fe00d425280f71846192a07bc451077211543358651070a0ccc19c80f706ca0b241764295827602dc2dc808c8417261c1a3897f094a00cc20188d7077224bc0cc820b07b2132c31e868284170e142528403055e311c31d84810cf616b42ef84c906660ce42108423084a14fc2a080f709cd08161c6838b0d4d066e05c8c38831f0f1c1e489551762264a039c3c3009e00cc4d5818f06a6260420182c50c4a17bc03983c911ea10f43e58b8a831f00dc1a9898080e70f1c1e48427084a253c5d8898c809f021c019817502f60d5448f891b02b201b402789230336063c1028349122e101401b82c50c4618b42e18093028601cc48a4205923e021c0ba817b02b224741c283c3078a1fec41f814317b624542b18840831f01b410586431216101c01a82050bd617043158093058a050c48b89150692083448e818f1221083e1a2891c8417178c4858205880e06ae01a81aa83370d5448f891b009e248c0cd891503c2242a0cdc41b0ac6242c0eb8c6b121d063e1c28c5280e7158c3218b4f052a0d1448e8385188e314c22b891104c2243a027c06d006610042268073123a0d2448b8037058a188c3168627169e170c33b82f9009e04de0f2890a80e711341578c47169e188c1608351122d014625b80d3041e0812027c06d16a500ce0c78033120e013c49c81e103ae07944bb895d135a158c20d8c6a809f063c1a6805100e6013c019817502f60f140ac87fa80e70d540c74051831e22240198907031e04fc1a689a6809f20244c18033120e00dc0c78345069a0d544d089a712420e1409f899918fe31e44ae89ad03be300c5e18b8c806720244c1818f06aa248401d834d134e0afc3118643169e0d144d080c5009e00cc4cc8385060e0ce41ee82f2806720244c1818f06aa248401d834d134e0afc02786250c82188c321862d0066014407983451342031415588df077231fc4ae819d00e604dc1ed82cf05960ce4008838900de176c0c58189065504de039880913060f1460689ad081631fc4ae844f033a063c1a289a100a20d54490803b069a269c15f804f06ba18a432b8623006603cc06282ab0986237c1e183b90792082c2f084ad03360b441d388b7030604dc05485da85a30ee41e283c9079a199c346850505a20c84445837d11750b46463837d1121066e1e283c906160b42039c80913060f1460689ad081631fc4ae844f033a063c1a289a100a20d54490803b069a269c15f804f06ba189432086290cae188c32180c50556237c1dc83c900e6082c2f084ad03360f3440086a105a3125c45c419b87860ee41e283a5118a150c24b86a080e70d741ed842905960ce41c386a1079a1274194404f8c5a188c019805101e6063c1a689a7068a26841e383c9131e2ec44a8819b00e60e14105899909ca013c329836480e70f241e3898f176225440cd86290cae188c3218b4f0c5a00cc02880f31012260c0c78355124200ec1a689a7068a268406282ab11be0ee419c83dd095a12a41b286530ca2013c4cc82f305f202a418480730cd6176c1e68183074d013e1e483c7176225440cd803300a203cc4048983031e0d54490803b068a268406282ab11be0ee463f895d009e23dc086804b0bb601c4008420b80a2063c1a689a7068a2684404898305560f141c2832f133231fc606895d135a113c20585e080a320244c1818f06aa248401d834d134e0d144d080c50556130c01988df078e0ee41e283c9066a266463f8c0d12ba26b45c688b30c4618b41c483870c5e190c19b83db095212c44b28051131e2ec416e895106fa013c47b810f021a041c4b685db04161a54284886680a30f0c1e383b905aa0b440298051061621841be887f1186230424e85050d1e19a243fc18b0bb62002430c3c3078e2234190888e866b20244c1818f06aa248401d834d134e0d144d080c5070a0cd42d68629057d20261a8818e8b7316e4030480186160f3435047ef80aa10ac16947ed894a22f45b0418f831e260c3f6834b134e0d0c4d083c507922df44cc8385078a0f2444a8307131e0b9443f47ed831e260c47b834b134e241c0ba817b06a624840ac813f01721e820c7c7ef031d1f660c5859907a22eb428547c7826631ea27ac0f3031616545dd83d0831f26bc20782c50c5a17b40d689388067))) (q (q (ReplayFast.packedGroup 6 0x30aa027c069078e0f240274069887602ec0088069068e032a034c43b0176003405b80c7005e101c0cc8053056201a40c784a501f202cc2f08c188167112c05980f7131103e6034818f094a0ac405d843b0022003405b803f080e066406380530b0e16041e383c507922ec407c8c0d1296066c2f0844b08ae250403d81d3039217ac315868b01b20d6420e847f013e0a2c2b641c9983a031a0cdc0c7005e101c60c40f980d2063c25282b1087602ec00680b7080e066402989530336178433680f88337112c22680b3129501a605d806881f3101c0298c4112a503661e383c9057d02ee06c80c716ae066c0dd80ba81b3031406180f90196130406c419b9292031c0178407035a17942f785eb0c562ff4082805307860f1c162843f128e13e417283828277101c5ab8009185904e601c864881f30f1c1e280bf018a0cfc065409982a2026207bc45701a2256207ac039035903661e383c901b1014e2128427087603d416480c700a60d4c0084053884a109c07c818f01ea0b2407b842308420f541ed83b9005a014c0d685e30bd617a432185cb0cf604e41a180ca8273031419b80e30672132c26680f309fe147c2734119828215243f640f981ea0d4416440f7878e0f2446c8bb111a903d61ea8bf700a5037e2db85c681b325845d8894281970f1c1e4894d1762262a034c43b00d1031e1e383c911da2ec447340bb878e0f244b58bb1128902de1e383c911f902a6266803d0d0d014e1e383c900a5024e2de8634811b00bc0258bea80d30d54008c03312160044203835117ee245a028c41d16a900464928051078a003447c80691246303448d82af0066242c2038199002204a448b841d00820b1c04683e10c7231a4487807512360b9461f8918811b0f1400688f900d2248c606891b0896115c068890e80d3003447c83c50792024c4858199011a00cc20380a90022249402882af07c219dc24d846d00d2151448b834b123d02ce1e283c900fa0c0a054c44d089e246c63f890e811b083c485800d11f200cc1e283c9011a245c1ab891f014e246c1c2849b1172224418382e51231029e1e283c916f9024e5be891a811b101c008803d058a18942f78c4080d30af42ef4051878e0f1425284a7123a240c488400f8166206a006c00d18f20144007890a80a301a4007800d006631fc494834f126e01441a9892e80a3113c0ef806b08020aac01b808d127e0d1c49a82c10b52188c316862704aa190c2e1867700a2024c239892b0742314a046c2ab0d222d9c1604069927a003e0068033011a01a40548923001e029c17f89a2801f0f1c1e48427084a003a053c3c5079206642038c7f014e02ec05b844b05f902ee63f80a7006a101c5b940b78562191c2f081c90962129412a896700a226c2054c00d011a02a403440b391920e7c46640a98066113c63f80a7080e11bc01a8407016501a60068c7f011a243c63f8035014e257c019834f12b601a4203849b01520f5c059c6790bda3122054c3c3078a0e841d188c480d300d420383c5079202a42f585e70b8219dc04980690606112c23740a9806a101c62440a783ca075c4af408d98f20032039c3070fdd003e4c88bb112a50036006834f001d014e2138425009f249c5d88930801f0034019891b001e0d2c48b8405006e0b14311862f060e3184471400f801a00cc1e483c712322ec448688e30696245c007834d1249003e201804b033500360438033078e05d40bd83b90792013c006891f123623440ac8925055e01b4201800f122e00dc16286230c5a189423e8b4f0b7a170c2f7801100a60be41ef845108aa01cc48c8bb1121a238c02580b70b4e2e7c03181b501ea13ec28084ff059a0452039c925123e245c2018037058a188c5a7806d010e05d40bd815900a60c1c17a40538022100c01b82c50c5219ec311862f055e23441e383b9078a0e141c5891d05720364488819f094e2fd427d84ff0bc21144177866b0ca201cc1b0836300a60b4a039c3c3078e0f2445a839f102900461e383c9084e10944868bb11231003e1a1891d070a0f14008800f11c500461e283c905ca246406f88e2801b0d4c006400f81721f22006c073009e00cc1a3800f0556101401b800d002226544ce84a5058a188c04685e1033224ca046c3c70792109c212894b17622622008c037006610141558347078e0ee41e4806d015223744d2808d0d160044311862d0c4a18bc23e8b4f0b7a170c2f782f905ee02dc1c580a713162ec44a68427009631740d98be9087e10f4271848701e213fc10240a7884a013418780a705a902a601b8c470c6e0b12046c34711e10036039804f001e00cc1a383d9001a26544d2806d08a21154478834701720232053c43f00c613ec27f8c1f17c502360088037080a0b1431685c3016e18942f788dd0772023409c8b9f187213ec27f80490d4d00462028047016500361ee83d900e6013c0078037006610141e383b907920b14311864301ee236c4ce88ef0022314c1998339001a002406580a70152252c5d880ba816702cc61c40b7806e04ec05b808c817702e417687c48153188c23e803718ba06cc14a8c37015603e2053c3c507922252008c8db006e101416286250bde188c23e862f07b20f1c1dc83c90a460e240088c6113122ec44a5804b18ba06cc5f4843f187210f4271848701e213fc05980b70d4d) (ReplayFast.packedGroup 6 0xadc15c8c6c8c9319241d083a30f05192637f839d0df9191e076835a8c8305dc0b8815a8ae719042b98ac68c8307540f18aee825b04b41c9463d83220a340ad463b831610fc5ee820a8c73106c23d44df88b611742c744d581e208e45ec44c187ca137a22ac4c108aa2afc2008abc899f133c26a83fc8c6f168462f461f894e07fa0cac19501f5119e21c81bb16ca06e2042c08508ce073a303c3ef07ce11222eccc350bd5074607885d90415052608f827b0291072e0e580ad03a117ce1e38b9c8b5312ec103425b823e096a2b7c4a5018a3012297c413006d148e14c80f10bb50ebe297856e86672cac0ef8ae4848f168c123415d825a0ccc1d7815b0b5205721ebc1cb00fe0f5a286c6df0dba00a2258c0cd096106a620381a8819f033c0c044cb94160754510447783ce27fa205c40b080a103c5a04473880a132a22bc3f907d611da227c52315ce2afc0eb8a4285b710345b881ae839b113c239400d801a24da035c19d00d6169a0b1c327064a225a04cc3c707920b9c2ea400d801a0f0c1e4850c80eb02e40b1400d801a2fe44c0400d86a200344ad81d903aa075c4d48975120a256c1e28c0d132e01d44d583c7079202644a78bb1131a23d402683c5181a265c1578411005e06640d685e30b4e02742f98151123d02664ad83c5181a265c22b82af1356181c208819917f2260447a802f035a178c2f0841f013100364d58c7f132e187c00682db120a079403689a908c200e42f986070822066460c8c7f132e0abc30185a70c6e07344a7804b11e918de12a826103fe258a16dc9ab001a17cc30f860700f60b6c4b186370c0607fc12a81ca8c6f00e42088c1885b701ec13081ca81330f1c1e48053085600cc4c682e705b5003630f8099001a00cc2308627882a11ea310c4110d12127204cc61f123e26a40f28098801b247c21d800d0133241403d80988c3f25d40f081e3120a2f3c4d4460b882a11e22f9c0c5018617ca303c4a7094a17ce4b18bb3133d17b625283388bcf107460445df8746061c35445d588620b6a2dfc5bf0639091e12380ca872f14c41fe82fb072d174e5f8803901862e622e3c2411725170e11b82a68b7f05f41b74535862e0c642c28bc484bb04c412e45318a6214d41fe458d8b1a0dc41b983bb110113b621784ed07f916e605c846c8b5b00e431045a980fa00fc04d458d877e0eec43e8377113915d605c855280ef01dc03e831a8aab0dd422444b1896207f22a9c02b00c112f63e28881064621ea0e8c3b903a20c6a25cc9bf037112d625e84b90b1d12ce0c181850f2d019e25a84b30b1d01960c2827d01160522000c0670002019208dc225089103ee07d811a8993121c33340e784962e4a070c4dd0ae10016073800501c110ce231843288ab104c26443c188d21152144c52f0511082e11c820a866714b4199431187820c422a5c1e51535150e2cc83d0889b13fc22645238a4607940ef8a9e8a47286c0ec8a028a1b20cc41b8321107113fe28684fe89032b242408a4c8a1b079c0ee81e313f913fe27f8a0103b2286227fc1e509fd139e27381d503c2286a24ac0f101e621ba219c433092914265598a3103ae2b7a27fc1df03ce2a7224bc49703be07944e344fb80ea306a273ca9f03b6280a272c41d070d0b0e062840f0585132e2078aca8993102c2028ac88983101c2068413166912b614788be893b12942664497936e07644da448183ae2bc223ac9bd18ca2732237c04b08db00bc5a881ac85df196401882ee807700ec3524459881a06b222ac40b170511460188c2505150a261448270889b28dc57181d71571112e26e856d069e087a0b1c1d702c504be5d7812f174d06d61d5856880ab01540da443f8b221a7a214c6010c150f86342854c879f08041e7826e86930e8c1a443df805e2d440d343d58b0a16342bf83d480f301e403b818087bb118c0e743d7810606021eac43703710f3e0bb8232813f004c00e809e879b0e7c09086988773118c5df43a78d7e08e435a412f825e073a1d2c8250d310e3622d8478871706840d282308713118c068414783060f4432f865d0ba2175c0a38114870f116c23d418f8926063a1b5c2b9056a1c5c080870c86cb1b4436983fc86c71c7c39083fc86c31c6c38e83fc86bf14342ba850886af01fc0e743499782154a19ac33507050cee06280ba866b0cec0804333875e2d32197c4750a0d0cb61308bbe8657060c2c883a317821552194c8430472209a189c2470a31024e0498060861f0804639420b81e2082a184c2770d59024602680911879033e06781028607138c11c850a85ff152c2a38b1885f3031419b42f7805e00d44de42f5885631c20b1c0350be630a2001c0350be6000a0a3c163028d0bce235888685df2e0403342dd80b60dac17042d589c603c435342d38a3e199a04ac3b501390246338806080070254001809085a301ec04d42cd8c0e0b32167cc5101c90b36346850685971e6c3d6827b0f650b262068c4285831004620419b830e066a01bc03705890afe0178c66807b00f462c42bd851a2f4214ac3c516950a2e2028658844b10b4217858e841f10645aa420b89c60892102c12d0729072621381b283370e7c1e8418f89220ff207cc07b03a503de2bf85850ad1032e0c882a6818f16645eb40bb80722d640d640b788362e5c2b18c4c816701ec0e54069805a)) (q (ReplayFast.packedGroup 6 0xed415982b909ba191a084c18303121ada066c2830ce1030614e844c803f007c39d40658af6080c12180ca803f007c1bd801f06fe1ddc36183270edd007e00f80650eed02ae052872e80cb0ddc3b5401f80361dfc05583a30b2a061c1e8865b0c2a0adc15c801f0e561dd412e875716de1c4a013c2810482080410c401f82420e8c2ca818707a2197434285d7003e09f45e980650d95007e1d1859502421ae40c383d10cca0eec383829b014a1a6429180f306d5006e013801f004a006c28640ab804e007c012801b0a1a1dec0c5877f0b2a02ac1e583bb05660ad415b82b90182173c2e8864d0cbe0f441cd835b01da0cbc324825d07260e4429a86f302ee160c37c8bf306de0c2c5f786fa81831dfc05582b3056a0ae40608101019a0424076835b07360eb408b84e10ee5045e15a82b902021acc2ca818b07a2197c3478507098e1314285864f0552045c0918bd9022a04b45f18772825b00b421080c516c2171431786430bc20cdc2448c6117dd048e0798772822f16540c583d10cbe1a3c28585070cb619543278661077604b40b38123022e05ac079813482cf062c2ca83d10cb60eec08a84f502d604d61698780825b2f8c3c0851f071e059c3354123805a131432f864f0cc20aa415982b7018a2d842e285c90c5e190c31485ed066e0a2c28f8bef0cd60134630897b05e2169a084c18b0b2a0f2c15982b505720cbc37d80f3022a036c1ad838307360f4432f868f17ce142a066c0ab046e033406ec6b7064e1c02066c0ed018f0a3410f40c1818208e43a88327074d03060c5859505660ae4063835b07360f4432f868f018213543a440c781b603b408a80f10de103060c5859507760aa415982b90c120304063874901e2138c1058303044e0454283819f0186100c213804b01b600b45b0835b0b8a0e6c23e86030bc20f440e481090cb6122c5f940c78952131428340c18c12193c0c58be30182045407883e08183062c2ca83bb05660ae406d802d06b60e6c1e8865b0cca033406080e50b8a180c06e80c7024a0f84084c4e30416187c28340dd85520adc15c825d075a1bcc35886f10246162c11340cd8caa0e6c01682b705720e3c063825d075a1bcc19786f117e6142c1058523044e07b421080c3008e06cc07285cb0be1031e3c083730ed902ae3bf80cd025a0d3410883cb056e0ae419583910ca20ae415b83910422165426183bb01ba09d41b2857d01561b9437086cf0daa1b8c28f819b04f60a6c243865b0cce138427181090db102ae13a82b9056e0e442ca83bb07f60fa41fb83f103160f4432d83a504f604d41b1818b07a2197c347857d0156031c28384e302120f863a683730e8d042615a82b9020209041e7875a815715f411b8239021202ac39383cf0e4902ae2be829b0d32028c0558b450eb20f3c3a543a58e061bac37e8701065e0a6c28f84c886cb084437482110986037413a802507ee09ec12582a7039e1c3c0b7827086570f2c19583930ca21b4c261851b0bbe09d42c2857b07f60fa41fb83f10dd204d41b185950986062c1e8865f0d1e0e942838365021e23ca1d2c4e109c60daa1b2c18b07a2197c34782b5056e141c11b8109054e1a640b9831f0cb10cbe15a82b909c2138c329432b8b0a146c2c1859507760ad415b82b9023a05dc0bc836f063e0cbc1d186cf0e061bac37d86f903160a6c07984e106550cbe15a8585056e05e418f8583057205dc1b7816f023a15ec28d84c30bbe09d42ca82a70482192c1fd83e907ee0fc437483650cb20e92108c4c3042216541e583bb056a0adc15c83a30c921b3c381825d07260e440c586f3023a05dc0bc85830a36161414b831f06de1be437d80f309c21bac195c48f182908462ca802507ee0adc15c81cf01ba09f42b986790d9e11a412e818b0dfa0f4428f83e081bb0acc15b82b90bbe146c290851f0a3a0e443ae87850dfa1b84140832b01ba2c745918b250c8a0ce2096c0cd09860d34096832f01b61654389821107a206340c586b4842304b42ca865d0d0a18f4095854d08d619dc2a882790ec903361a680cd025a03b42e18211025a00941fb8605073a1cb4146863d02561d740e281cf14b918161468a768b8704b42ca84c3004a0fdc2e18279039e18f4095875d0db6147c1ce818b14be0f440ee83e187c219722e1c12d04210cbe1ce877484230acc38c839d0d0d033626183cb05720d542e18275041a08441978651151a299c06685df0a3e181463a45df8bbe1aa40c586ce865f165415a82b705720e4c1c881770b06146c1b782330bbe1bec37886cf0e0603cc270823903160cba2e1c59507960ad415b82b90b8629cc538891314ea29dc1d186490d9e0e4c1c8818b023a05dc0bc85830a3616141b7831f0df60c4437c45c389860f2c2e186510dee0acc53f827d0d051a1e53f86838b6229522e1c595056a0adc15c825d07260e440b781770b0615ec1b7868304f61b3c38185c30df51a0e2ca87670db61d6c2e1c4e101e6062c2e1832e8cf309f413c86f28907120c18b454d8a9a19de290851f0eb9093614d872e81d703ac12682148ce72ad457081d7146519c6095826a8857066401a806d16e9015621580548cb31c5405587068c970a6414d872487570eac32546518c921944382465782de0a9a148c19105222e92328c6510f19194e37881010df519461cf87888c97) (ReplayFast.packedGroup 6 0x17942f7816308790aa6475892f009e11b2137c1bf04dd0a9e202804f18710a4e2f285ef18790a465fc88ea851300bc5c4426f925a09b45fc896884db00441a5800c84d70d2c497425d805e312a129c02103a50946008834f0019093e008834d001907360ec81cc849b088c258405584460152122c443025909061e383c905d2175211ac02f0c41084625284a7042224d210cc48d18ad08465d9892a832b1ea43d1839d0f4905ee230860a82eb03b431e409f8fae0e743e74011802204cc11a839b0b0e0652008c011013e03b4122409f87860f141088219101d00461cd817502f60f1404f8159042208641cd817b02ea027c0ac823500220f0c4078141027e23fc1478862846b0f0c1e28231826e22ac45083a1101d04de1268813073a2032008c39b02f605d404f815904220f1410c809f11f200441e18837026e105423d8461121e075c4854137826e248a04fc09f078a0e6c1e1817b046208d412088ab11420e84407863d10c509061e183c50736027c118823517360f141e4824f073a0902127c3c9049d09361cf83a3114908d62c38581068a15a2118c09f078a0f245be839b0b0e16041e18235133609342b484dd10c608d41e283c916fa161c04f85810736266c126856909ba08c211ac09f046a0f0c1e283c9070a228c45082418642225211ac39b0b0e16041e183c9134609342b484dd048106560ca83c3078a08d2126c3c3078a0f245c28b9b049a11ac127c3211135093641a839d1079027e1cd85870b0203fc04f856d013a0a4c122c3c307920906431823190ca0c8442f4219864220441cf88a283db0fd41f3847a813f03fc1e2839b078e05d40bd841b0ac611ec0ad83ed07ea302c04f833f170e0e6c0ba817b02b60f141e48b7d03da086448c89711316050460b4219873605d40bd815b060e08461e183c50792225444b839f101507b60bd839b02ea056c1e183c9123625cc0a0880f10160c8440841c9883a11ea027c04b009a013a098c013189d04561208115079e08cc2bd8130836b293c0eb8af28367043c2b740a9882602a20d0c73900460a3c0d0877c834707c42bb867483431b1401182750e521ce43888281051a1de43aa86f50a42047c5e3419b83be2b320cac5a1095905760578028802b117c20e843105ce0b1c009801505be0b84180831502ba05942c784490b3a179a0c7c07d0082026a0b5c5890afe14620b4c63305e9006e00d84ce82cf006c1cb4165803614c20aec01b09d9049e00d8126826b006c0c740a18036028207ec01b01f900a600d8028825b006c1fe40cd830e0332092c05d08cd048e29681b481e3104c23940eb848a0652066c5950691025e0c1843e804706940d180cd175e1d540668023057a008c066819102ba0a44394829b0d761d0439e80a5090e0ef4092852704a6094412188670dae04b439a40238dea03c401180191726048c04b80eb04961c22075c0eb0e51048e0788b93034a068c0668baf04961cda075c1c501d503c638880f10e5207140d281a3019a2ebc3aa40f18e2206940d180cd175e03c43af81a5034603345d786c1064e1d8a078c0230032025c37a80eb834a06840d18277159e2b6450c808b02ce1af411181230d7503762d78c1c819b1ca40d283eb07f2068c0b380eb01ba1d3c07880cd0e8a11e4385846b04f2071457140f181d603740b386ef07d6008c1fc81a3003211e404b870b04fa113206ec0dd034a03c410b8355042903c606e874117261aec193873e81bb03ac394829b04a2092c1298741090e164c35d88670dae0294271818901e2037439b8521026a05a42bc86a10c02183c5c78257041504d63948487014a062406e8737178e1c2206ec729053606940d180dd04da09ac0b2873c81e303ac07886ed04fa1c22078c1a50346033409a40eb8d9a059c3a9878f01e203ac3a14167834a06841218231045e15f4098c171054d03c6373818902621e4439480a502ce1da4078872282cf165c3948487053606940d180dd04da09ac3c381658a3604741de82d481e31b9c0988791047206242cb8729038a2e3c2ff80f10e8504c6098874281d706940754131834a093c09841358e121cdc13c87428263136410b412d8312165c16a4123834a0fac1fc81a30496085c5578add09ba076423c8b0c81bb04c406e4117838a121c0b284a0822b160c2be82810cae09ba078c4e301e21744304868f022a082c28380db17c1044e1b383b2821309bc135846501a1019609580cd04e212fc03240dd834a068c29c82728157103c162401b80361daa044c49708e9009e30885e480370df400d40258b2a0f4200fc2830195006e3bd801b06e61daa00dc77300360dfc3b5401b8036007c01283ab0ee90096013873b022e007c07983bf051e039c147810907f60fa401283f707e21bfc12686c90e5e048405585dd0c02092c5d281cf06c205bc3c58289171e07143b040278e76045c00f802701b603740c5859901e60aa4090819b073e197c32e85d10c9e175c0898be317de05140268331017200ac2a986af0b6a169c04486b8804f062c2cc84dd01e60efc15982b906b60e6c2a1865f0cca193c5f781230242009c15a82b701460c3418c87708247197c304865b0d6e048c09685b3014a1baa096c11d024a1bcc639830f03ea082c378412385361baa013c3cd0a460a5c14d8727004e1c9208bc01f0e76)))) (q (q (ReplayFast.packedGroup 6 0x1f5a019c03303710b66290851f10e5027e04f87d081030204181407594f2294c52e89c113e6101c03a40af815e0b62178c3cb05fd0b5e1428636834b118c1ab4029834a00a2112c1a5044909061208a38814f0f74053424195ca075c55d4229831a150a103c0d3028605044f840d394d62c2c09f8a2880a70ddc19f8c3101fe06842d0824b00a61054197405381fe0cfc1258359013a0d241a9853d05ae0d1c08a869d05ea13a4069805305e2078410340d381a62fe42738241163d034e069822903b60cc455d422984522a9a097c461025e1a721acc34901da0cfa053c0a700610d2619f824b043e0cfe1bb831086730c9c3d0418d8316063219bc3ed09ed094e2be82528663140455b405393fe28cc515805314590b5e1768c130381057616b8493062d04a60948a38826b0c340ae81350635098e18b831900ae0f52078c26301e22b042018abc800b173400240998aae157404c40df81be018a0abc17902e6055a007c327001d0bfe13785950b36233a0aec0ad02b909a65a18882814302842b6426381e210442038b3684a7160c2c482628237053403c40a788ca09a412980a68207040c5ae407f80fe046a0d9c501080606ca162c2ff1636152458b42b9858a0ae20b4c1690fdd0cbe050844a85ab06143cc418d831a061c3c942b7869e0d3410f42b385660adc16a423f89a2136c0964027847e009c0d6405b80b60c7a195c2a104ca00c218ecaa3140e077c56241c7838e0b6a15ec1510139066e506819b15550ade0ee81e315350a9e15382bd14610ace15b8ab2855f0abc18e82b315650c8e150829f04ca303c1dc8b49006208b4127420783b62a6a06ac0d5040d0abe18e82af08ed037e06f800486430e843ed431d94522abc0f28b0c85bf04d418b42c384f20b7a0b8c4ff0585035e0bb817081ab035406b42f985f203fa18ac59d0a310c2e1858bde861b0c343e587d306462262189c7970fea0c9c3f9431190ca1ee4187c32710c50c363e88897064a229a185cb6b0fdd0c0e09a831c85f3106c2ae80dd08f50bd641c87b1064e20da0b8c17102ad003e1e5800e839b10340e6426f8b2e09ba16dc1870d45074614c81d080cb0a0c032423383ca0b6a07ec233071603f206bc0d70021098e1318030819b09ec06642f393b62c240878a6e85e328a455781d715b90b7e2ca86aa8573273415c89d285ab2b7455781d916190b4e0ec81e5143d0b1616289c703ba272a162c1d903c62742161c44d0996076c0f08aa8857b285c0ee8a28836700b40d942b983aa277215bcadf03aa2c3215ac465177d0ace0f08a30855f078c0f28a28855728240ef8aa68553079c0ee8a1e854f0a9c0f381db15bd0a9e58681df15b90a46284829103be152a148c9ff03b2285a145c1890f4909ce20a826a84df16642c888cc84db103c20983c115990946139853304a1003e00783a3073a205a127c24f015109ae06e847884cb119413242298a022aaa101c41b098211e2010c2290405007600e802084cb09945df40e58b460392131c5f309e204b20b5c01b02d5094629b812c820713cc277812c80430084081424f84c600420b1c55b0ac200c202dc05b02c502c603f80b084831404590422b88fe14a4096422580be08ac06e812c84330dd41d9421186e62f2208cc02d023101e603c809a81a728242808a0c8053034c01440f5882203d20ccc03518c5060602f820282f705ec0c08a4703ae2baa0c0c1d903ca28720bdca051586077c550416386da2ed209cc173073104a605c89de822b0804140811480b3016402b80108237020c00840e589d60c4a071c82d002b0bcc441400d801a005206ec00d09bd033e00680ce81b3003423840a9801a0f5a053c00d0b510266006811a80f3003403c407b801a12d2033c00d00cd01b600684b880d70034112405f801a12ea027c00d17a900ee0068b908067003421b4031801a163a008c181001b003401d826d05210036127803100760044006834f06962fe448b8987021e00ec5fc8011001a10445f6808d0012013c0268bff0066036404c83591231014e25280a880770044006803b069e242a01dc8e500620044006810f049e24fc1a58341125e0b0c49a40318022003402f826b00be239401888fb00a600cc1208931009a094448582ab0056234c008800d07920d341a0893f126a103c10880ab018a2edc01d86230c5a18a4035810d0c86173433d892905f20ce45b0849d18fe048428f8591126601b418880b90d8e169a029c25112160aec015805280bf2fe402f826d04a2245a02fc07b005e06640188011001a0f141e4805f18ee09b4480897d055e01b41a68341130e25fc20880c5027225bc0538033009e0372053c011001a159c1e483c518ee25f4157824112f2013421581d702f6255a02fc05f04da240202fc05f04da261202fc011001a0d2c0d785eb0b82172c20681e5005e0044006834112fe0ac406280a712fa10ac631805f01c5029e63f863f12ad01ee008800d00f60d2c475407b8062238410c852e80a7004400683c3078a24bc202834d06820a2c49f89350c5a18a410880c50b9a19ec26687c701c900c60538011001a0d2c018897d17f224ca018c011001a0d2c137803300a604a4472892f00620a9c20282c50c4618945a785ef1842014c27d892900f60b04306893c825304a4203805307860f2447582a9183a) (q (ReplayFast.packedGroup 6 0x92c3dc885d06ee0c3a00dc4150a26143c22080dd003609aa043c7e50fce0c9c3ca4063810a018a006c9c1001a29ec529811114de0d2c1a8834314ee000c53a8545046901d60678b7f035d00364e0807513e6046c011841d00a2021c61880ff001a05841a88052810f02741da80fe80eb294c08b808700ea0b5408b8a7908a229ba08bc11702370444537411785d60d445298003082227040de8a5b009601442dc89f282232fe452940d781ae2bcc0ed8a4e821b18c4600410b8a02316a083c10703c60754531410794ae077452840d381a629ec4fc81431521040e1a680bc81af07740f38a2280df043408386a6808f011c03785a681a7034c0a0813d1495034e51b813f1651016e2a48a90809f055c0274031810a02a415a83b900b600c2068c085055501160bc804480b7162402d40bd850a0eba058c1870305015e02b80b081030c0404082fc812311141224061840e034c517813d14d9004e1a58680800729640018bf91509000e00182eb002500ae19e81668027000c4e28419058e004c015804d151210c42aa82e08057000c4e2820f13f602e420c8a59136601842db85e5035e2a5c1ef81d718d22992001c9c500562a5c00180371515000e54a8a5900060afc2f585c1017a035c4fd4003952a29640158a97017a27ec0eb81e114ca29f4230832d000500ae54a8401017a27ec01580b90936024454482e50206296205eca9501a202f424d841d152d02f6020849b017a2a5a068ca9502162964203804101a20b945448c3d0cda026c317807d18c20c1c54540d180a22a5c5aa83e514b203440ec8a64821720c408582e51511042e54a829314b1040e24d81e51061035e0cc80b91389033e203849b154a08ca05ec051031e07b423d837707f2005c09a4077813a01dc05e815100ee046c0be8131069e0534074814b019e091c340838280ef03a41b98377026205340a5811b02fa033c01f809b02a2090c065857f00ee0c32064c3a30641023604687f6817b0dc413440b5869e0f4a04cc2c5161e2c2c2a28b0c811b232c11c8870810706dc081407388360262024c415076e01242244063862e069418c40498a2e1444139404582ee093a01bc45f039100762c6846b0b2e121c13c8521003a13f408b401d8a42165c5f9867d0d361284280854e8033007403f400d88ba08aa005c125076500062d6810f0001002620b8c3a800319bc0004003983a178c31785eb0b76101c01785e50bde0ab42f486130c0610ec2c6800301060064039800b083e0f6c21084230012018403180b9017a02d400681bb121229245198c130216088411e81fb03fa140c12a80c90d3a1a9c12c8a228013002402281fd03fe088412a81b90d3a2b440eb8a148017020c00c8073183a178c31785eb0b76101c01785e50bde0ab431586030b1a11a40018289087a023424f849903861ca4236800100160024023804901ae0a5c12a869d025207f425184ab095e19a4350864f0c362fbc08881d7006e2bb45688b5f04be2ba421c812510ae04745b4841d02ce2ec2088c5f9052e28540f481bb04ae19cc08885da82530a5c0cf81f7044e138c2f0860f0a4a1a8206bc1f903fe0a6411384e3095e2f2a041c27503c20754511869d0c1a04bc04180d717f20e2a046c01900e60234203802f0006307414485e30bd6179431785bb0c5617bc156843d0932070c09481c514462bb45688037024a06c457441c3983a178c31785eb0b76101c01785e50bde0ab421d80b9001a29245fc8125148a06c617283b2825330742f585bb0bc6180c203846d0002002402381f903e610a4113408d8032101c00181c30d3a095460e82890bc617ac2f286030b7617bc21e849903de17fc2fe86090bee07a405c85530002002411381f880e709041ac841d17f22c8200cc407003204a42374019836210ec006c29d0381000e0018b0513ae0e3c5568003160a08ec56989d70096101c6168427183a023414485e30bca11f42f78bcd087a082c271849f0599000e556800317f22bea001c35314d22ab4039800315fe275c1c88afb08320b9c5aa8a27017209740f281d7160e31a456d400380e629a455689d707222bec20c82e716aa0b1c513801901720034583840d03ca000c09f836e872308ec569804b155a29a42098c2d072109760cc85c10bd62fc2039cafd155a29a411d8ad3037e2bd44eb810f04ba02342da840d0c5e2c1c0398b7715fd0e460df8af4871f0e3c5344293880e0a4c15f423b83762bd40de8b05155a275c1c78a690b5a043c2f585e90b76184c0348afd1826088411d438f955a11441a98afa871707540f081e315d229145e78b3880b705f402d438588be18e21bac9ef13f207644f6432986521f921b7c34b16050db644187c5064a21ea1b5c327105d0d9e5a38ba101510d961a982ec84a30ddc42e40d7876e107422b8c6b04a1013e06b80a901ae013a1b1c8b108d622b2136c57f0b0a15aa02ec05d05d2070207dc26d170501b607d8bab00d9094e129836e86c3102c1b08b3708122cd21b0c40108062ce21acc12f18d50d5e26e80fe86932efc1f682dc85a7101c20184011599028607f8c3101410aae24082d305550b5620e8c6885a70b4c240418383060b5219fc1d914450b8e21a82e2866312cc0c6880e84f71ff4422827b1055046e04e803f02350cbe045881c8587148416142ff8746) (ReplayFast.packedGroup 6 0x166423832f0fc5015e12883108067208c13e88688023015c02c801100650476169829101ea02240bd850117450446088804113b1044615d89c917f2276206ec29702ad028613b80a0805b00b43eb40c982221efa026c04d185902fe13d83270595003e00780c880bb167c07f40538b2e128201bc26900a60ba45bb80370619014e08e835101fe04742b180cf00a605cc5d2405384d203fc08e80dd070a014c06782ed0636017405f411d84d20df407f812704d1014e067812f05f2058c02940dd84d203742c482f91862033c22d80ff023a049e029828f062104960a1883b01161f52012c1a1004902460d08090823b06840b5411b83b2309c0e6411985ee06b2000c0b9000104364e5804117f2276a083c50101eb066c07a81b482032ac45fc8b1081fb27d4517810f137503a600481c081af0df410c40bf86d20b8a05bc0e9175102d60208b1f17f22ada054ca6113ee077c549406b853601aa01acc55034e06a401a8a408147043c2e9409f86f2221204bc571069e0872049c4190891023e1a480a8810705540a982148103121c0b4407382be049201cc327103d001e003808e8057041c006402582fa04e412983828037020c19a400980360db428a801b037e00241aa8417068a10b41f9805b07de0d3421781510b7e0b7c181808102f205cc09c839500720e0a00dc37f0a2a01cc00d837705d2043420b8443087603040498191061a043414d84c309d20d7c34986610d1a09bc1a281a1069a0dcc1aa8119004a04a407984e1005a0624052812d023a00ac0ba815905b213045bc848301f9024e060829b09860ddc274835f0d26198418683450342050c1a6833106e6046401280f3005a029404b812d023a048401588a080370ddc0df830d00e6006c1748311051e02fc17a8063052101ce11b80730126137418840938d0215945c9407386ee0dfc06084170a2a0d140d082e9098610ec274830d047209bc18880b5021a040414d834d0232134c07984e101220c0c16f850505f6028c0bc869302ea19840a18073046204b41148121114100963e687d1004a13840a087d8804b1f5c3e8809f03160092039c0b1031a0a2a038c41905ce01c2011c02301ae28e2033c3270651008e06b833280370d5c033801b0a2a024a00dc0730ac6008c00d4067837e111c05b80670405046644f87cd064e2272086c8530217215419387b481c7061416d8b7b01c503e60d48c5517e22a0207ac19b03ca0cfa01bc317092200dc31382ec8007000c28089e9021e2a4a001c003021e27aa071c3a3038e022c0a440df896e035206cc403021501160b780448107092404140cb81161f4c23587d6818b0d8c41d40c385022e4a060c7eb06ee0c4a05fc5a10196027205dc0890522043c02340b58f7621ac193886c815716940cb80b4814317ec30a814a8127181c5de406f886201ba03cc501015501c6218844880d704d430081f080cf01c40358ba502e616840d084470886014c033845b047d019e18d845f00cd01ae2d081a100d601e400d807280f310540d080a080e32e4c186406b8abe1564035841508920e1c06c406f85d20b7202dc3ed07ca1122028c53b00d5011e08d837514ae075c531404182ca004c134830d006e00841a982eb060a0bd403189b302e205ec04482ab04ea318404980c10c6a02e414885bd00d20dd201bc03709ca0c5a01cc57b07a500860108041013a016c0be815502ca1a040c783190619008604e804102ca301c010834b06ca008c09881270322056a016c8af064e22aa010c16506a20d2c1a1809d005a038c010402d96aa0f94028804101ee15c414a819300b62de40be802c8043008404e402d863e12f2010c34b06a600e4320813316aa0f9c1ff834300a2301c010802d13860cec4e6402d980e0d441a9805106862d541ff83e7007204cc1a58641004200b456480f5167d00b6603835300a20d0c5aa83ff07ce00e4099834b0c820084158834b06a619040998b5507ca0ffc028835102ca217414380f900f2295c563893b159a2b0c55480c5005a1fb42528b61084a01340ce85410a7e04342e280df059e0d7402385e100e2114c0374079805e30742f185eb0bca18bc2dd85ef06760ab45434021958a2a3c59e89e702762c5405d80bf01862c04104802080732d541ff834300a20d2c1a98351180e01040b2809d026600e402dc14f00f100e602d8b3b158a2a3c59e89e70072311460e405b82ce058408c8a571386016c11a411986762b1c08c89cc82cf2b3419d800282c32ca40b0800c82cb0b94009826881eb2d0407a8a9282c32ae407a8b2680b700342a3805a82af047c096861904bd05360f2814c82a310c4004408383420f8c1f6808282530644094414d817210340d586970bd6001c5b6406180c2050a0a5c11f038a068a0a1c14306ee201a0a1c80f0672204206ec57f0b12037431340f5807203d2064c19501921f741cf87e0828305940a040f581ea17ac2e585e30c8618845ad83a116c1050604f8205027f1e8417f87d0802308b4008406f8b1a01ba09ec58d03a104d62c685dc825b16340b640fd8b1a199a014c02901f9019e20b8067025902ae20780ab0b561a92097c0ff05f20c52094c12b0506056a049cc61009a024a092c2af00c21fe208dc37503be07945284117983a00bc2ec41119052022c402407f80fe074a067c24b10ca))) (q (q (ReplayFast.packedGroup 6 0x5c009810b1042002c4284017821604bc40f810b025e213c085800a8027006c009801710a5006e00b803910b220e4009c01309f2000c00a401786ee2132009c7b500260c9c01488388027004c19387fe8027004c193837f1105004e02b8013064e1cc439980e31095004e1258281022a005c009832710b5004e0098005064e022c13e8a0f0fd2212451482230c75004e1e5812c80230bac0df800906a610640998079002201c4049860700b6004c02b829f05420a04147834300a2009400d80d4801b003400cc003001f0ddc17a400d815609a2001c37f0006005c005802902520df40108019046e003c1aa834d068a02f45f2803301a600ec02b8115011a0e7c060800d03ce03f2007c0190042002c1e5837d0006005c014812905ae00b41a7834717ca00cc01d800f02520b5c06d803301820bc40c683d10cba175c011808d02420514045805904721ef201dc12904fa0e8c59480cb146900ce06080330472015c08a803a805b0064010802c8077200c193879c806704c43d3402d846e04ca006c10d001a043c06040198042000c014801906aa0d3400b80cf00c10066010800b0796000c09482d700320d3c0198099005900ce001800b06fa00641a7834717ca036c09482d705e200a406081370286092c01981468033008400c821d00ad0066001837d00420dcc00b804304ce005c02682a50546090c00c83dd039e029c01d8336809b04a415740438252033c15340218086000e1be804f009a168401481290246000c0108077181602541ad821101ee01ea001c00b0796013c02685a10252015c14780e1012e09b42b5834f06960d0402f852b019e0ad404882a7000613a2027c04d09ba015a026c00b00520dfc0c6804d009e050c16d83a30cb6197430a85d700d6022c184887680d71f0c5b787b6809f002c193800b00520dfc0c6804d08d60f2c027879f027e0b0a027c46b019a1f02026c7d700160c9c457400b86ee214c1b9800b009a0dfc05880c1009e02943e8404f838a09dc0278577090e037407988c0809f071408f8277000a07c403585fd01de125430b8243045e07d412d400b90ea002c09488ab02060b5a005c00b009b00a40a1400b86ee14f45c2804d0fbe2164052808b04fa04a40058879002e010c51b404d8fa2013c235827d025200140458325009a07ac2fb867f00fa011421d82e900a62a640408ac280fb04a414e8ab8809b001402680cf03810136094800505d20bac00481bf009a01dc5098a470616290a026c0fb17f20134589404f86fa22a2014c07d018a04a40b881910052013a03ec0cf00ee001407480c700ad01761a98078808f00140744045800a0702015c21700ad00a61a78366804f030c02b4015813e09a2008c37904d1002e0e281e9014217d2002c011025e03fc00284c30376002c02e807d00f1002e041807d000a00ac09581bd0556140426182d3011206ec05d8047136606cc08e802702260c72002c011025e03fc00881bb17260014014802b01ea0d5405d8057041a0ddc014802b011206f41558011025e002c0bd8117002a282a014c1bb008900160158005010a00a4022c011008a2e4a042c0d10021020e1bb801080fb02ac008402986aa03d2002c083000a00a402ec01100fa2e4a014c4b7002204bc1bc837106f600a420d83b700ba0e34135822509ed00a6015802881070014008812f005604cc07f80f500fb0984191400580fa015c041806d00f20024008812f01fe0012041c2810645001622a802b008e022405d8005089d01b61a88078805302ec060401180520044022c32300870a0402b4011805206ec008843900560a7c0368037025606f415580d7006e13a41aa8106805300dc0158171061a004460981cb0047045402b40118022018c1864011802200dc0158170802300ac0118011061a09a41318319062e057405781bb037a0a7c056858900da0bb402180288023018c1328045053e10cc1508011065500ae06c81bb002e02cc015407d842a015a015c07d013a06445c9803700ee00ac15980170572043c0608139016e03ac02b80df010501f60dd80d900ee04ca03cc21b00ad00fe1bf80c0804701e41aa8023007e02740dd8129010a02ec060830d07020db2011c085007e02740948079004604ac182807d02f610e40dd829f06aa01b609480bb00da030203ec009025202241558c610c6a16f403480470426015a01fc0c5004706ec03c8129010a0ae40b882b300fa026c04e803f0056043c060834d016d000e01183610a0202a405a82a9167a2cd40018bb680f306ec03c807d013600fc09980d9813a0316146805680f3015c04281bd025203d409582ab0a020b4c0b8828d051e01e411080e5047a04940628613141617a408c4079810a01e40de812905560224609817b01ea04ac06c866d0c5e31841828c1106a6042203cc1bd02520214155812b046e26cc05d807902ca0472095c1bb052104a601b80d1825e03fa03cc9b3010a034407a8079089d0426176826907521a02032cbf91625005e00b82830139005e04e812b003e090c12582a50212005c0c0838900c9007e04e812b003e15ec138813502520d340994135807e0b42099c21f00ad04c61938818809b2cbc541804d13c904be1d88680800b2ee431682ef01160012096c839007300e43d54081890a020203ac07513c5049e05281890279) (ReplayFast.packedGroup 4 0xa040a6802100460ba40474023942228ec51580551449003600c8077019e0704002801f029a06f45fc802f08b217942f7800d1481008606784590bc6180c0008021081a291450d8a3f0a8a046a010ca111456289412683411479007e1a9801997f2033c000807901d2001400f801915f22a0c0518b12803f2fe400c80cf000201e4004802f01d200140d385e50bde17ac2e5800d02022bdc540810f02fd0066067800100d9003624d82c107b20b22000c04100ae092c02b800d01da0004099804700022e4c17a400d801a00040998009008e015c07387f9107203e42f4861d0046002c0fa801f010e0064010853d09ae09fc3d8811f064e209c0938842803f20e4082803f06d61eba00cc00100ae039c04380210032007c01b88390266136415b87b100ce01ca011c201000204cc00485c701d604cc0748005010e008426e80188043043405a845105e5006605f883880030034000820d00ad000602b80190001006e007882c80330a3404e40018002082402b40018032000200bc9b900ea2792000c001002e00dc0978048802f2fe402b882d089e0a0414f82a100620db2000c129008a16c402280350bd616ec0788001166e278c5888a81185a043c034804b0cc62cb456a811316610006441849b16262a0c521800113c9004e00182688017)) (q (ReplayFast.packedGroup 3 0x1e2003c129001a004401e81bd001203ec0d685e308fa001c5fc82e9002d001e067800d00ae007c003826900de0de402d80c3032e20b403f8088803f001c1b6882d00c6022200bc0cf000e044400089cf13aa01544f0400d8252033c0e08005001a00d42f5862b000e2f7c00b4019800a20b2006c351019e000402e40078252001c03b8018800f007c00381bd005e002407d81ad0bc6180c006801900020d1c0108bf915f22b5c1268b328043033c0324007803e003401780cf0382115400281ad17f217ac52185bb0b8202e40038574801b0064006801f00ae2fe400080cf001200ac03b81bd005e11642f1847d053e) (ReplayFast.packedGroup 2 0x33c00d8003000e04bc443801b0016001c5c980c5004e000c4418003008a10ec00a8129172609d4243846b0002014c00e867f0bee0324002400780260bd2000c001156500160f580018002033c00380e9000a003a003c001019e00640744001800e033c000802b057a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15782 : (runProg 6 (evenMask 217) (s15782,get4 s15782 0) p15782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 57] [30] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h38 h40 h68 h82 h84 h86 h88 h96 h102 h104 h106 h108
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s15782 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5106 u26 26) u38 38) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1262,(R Z6906 u82 82),Z1262,Z1262⟩,(R u49 Z2542 49),Z3540⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5757 u36 36) u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1527 96),Z7134,(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R (R (R Z2805 u86 86) u102 102) u120 120),Z3830⟩,⟨⟨(R u79 Z557 79),Z6064,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1922 u102 102),Z7621,(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3086,(R Z4180 u120 120)⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z6556,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,(R u108 Z2286 108),(R u127 Z3251 127),Z4676⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5326 u86 86) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1341,Z6944,Z1341,Z1341⟩,(R u49 Z2595 49),Z3620⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R (R Z5807 u38 38) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z7193 u82 82),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,(R Z2881 u24 24),Z3880⟩,⟨⟨(R u15 Z622 15),Z6160,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u40 Z2038 40),Z7696,(R u40 Z2038 40),(R u40 Z2038 40)⟩,(R u63 Z3128 63),(R Z4308 u86 86)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6664,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2358,(R u127 (R u96 Z3294 96) 127),(R (R (R Z4759 u38 38) u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5411 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1421 96),Z6998,(R u96 Z1421 96),(R u96 Z1421 96)⟩,(R u84 Z2682 84),Z3690⟩,⟨⟨(R u1 Z411 1),(R Z5857 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z7256 u82 82),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u113 Z2958 113),(R Z4002 u72 72)⟩,⟨⟨Z690,Z6236,Z690,Z690⟩,⟨(R u108 (R u106 Z2163 106) 108),Z7852,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,Z3189,(R (R Z4410 u26 26) u120 120)⟩,⟨⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R Z6737 u68 68),(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,(R u63 (R u15 Z2421 15) 63),Z3378,(R (R (R Z4840 u38 38) u72 72) u102 102)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R (R Z5554 u26 26) u38 38) u102 102),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1478,Z7079,Z1478,Z1478⟩,(R u113 Z2733 113),Z3762⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z5956 u68 68),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1815,Z7433,Z1815,Z1815⟩,(R u63 Z3024 63),Z4104⟩,⟨⟨Z723,Z6416,Z723,Z723⟩,(R Z2210 u44 44),Z3218,Z4500⟩,⟨⟨Z1093,(R Z6839 u68 68),Z1093,Z1093⟩,(R u49 Z2524 49),Z3467,(R Z4900 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5152 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1315,(R Z6914 u82 82),Z1315,Z1315⟩,(R u49 Z2546 49),Z3575⟩,⟨⟨Z255,(R Z5762 u36 36),Z255,Z255⟩,⟨Z1533,Z7144,Z1533,Z1533⟩,(R u63 Z2820 63),Z3849⟩,⟨⟨Z568,Z6097,Z568,Z568⟩,⟨(R u40 Z1980 40),Z7633,(R u40 Z1980 40),(R u40 Z1980 40)⟩,(R Z3095 u44 44),(R (R Z4258 u26 26) u86 86)⟩,⟨⟨(R u15 Z763 15),Z6572,(R u15 Z763 15),(R u15 Z763 15)⟩,Z2302,(R u127 Z3257 127),Z4708⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5353 u36 36) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1370,Z6971,Z1370,Z1370⟩,(R u49 Z2606 49),Z3637⟩,⟨⟨(R u15 Z318 15),(R (R Z5812 u38 38) u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1659,(R Z7200 u82 82),Z1659,Z1659⟩,(R u49 Z2926 49),Z3884⟩,⟨⟨(R u79 Z646 79),(R Z6176 u82 82),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),Z7728,(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,(R u127 Z3151 127),(R (R (R Z4334 u38 38) u87 87) u102 102)⟩,⟨⟨(R (R Z886 u20 20) u26 26),Z6696,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,(R u106 Z2375 106),Z3318,(R Z4767 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5440 u87 87) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1428 84),Z7008,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R Z2694 u120 120),Z3704⟩,⟨⟨(R u1 Z423 1),(R Z5867 u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1765,(R Z7290 u82 82),Z1765,Z1765⟩,(R Z2986 u42 42),(R Z4036 u72 72)⟩,⟨⟨Z695,Z6260,Z695,Z695⟩,(R u106 Z2170 106),Z3196,(R (R Z4436 u38 38) u102 102)⟩,⟨⟨Z1048,(R (R Z6752 u68 68) u82 82),Z1048,Z1048⟩,(R u127 (R u79 Z2447 79) 127),Z3417,(R (R Z4863 u36 36) u72 72)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5558 u26 26) u38 38) u102 102),Z194,Z194⟩,⟨Z1491,Z7106,Z1491,Z1491⟩,Z2753,Z3769⟩,⟨⟨(R u106 Z498 106),(R Z5984 u68 68),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u108 Z1852 108),Z7452,(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R u63 Z3037 63),(R Z4128 u86 86)⟩,⟨⟨(R u15 Z734 15),Z6456,(R u15 Z734 15),(R u15 Z734 15)⟩,(R u108 Z2223 108),Z3224,Z4510⟩,⟨⟨(R Z1100 u24 24),(R Z6881 u68 68),(R Z1100 u24 24),(R Z1100 u24 24)⟩,(R u113 Z2528 113),Z3493,(R (R Z4963 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5162 u38 38) u102 102) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1327,Z6922,Z1327,Z1327⟩,(R u49 Z2550 49),Z3582⟩,⟨⟨(R Z271 u38 38),(R (R Z5780 u36 36) u120 120),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u96 Z1542 96),Z7168,(R u96 Z1542 96),(R u96 Z1542 96)⟩,(R u127 Z2846 127),Z3861⟩,⟨⟨Z582,Z6120,Z582,Z582⟩,⟨Z1990,Z7649,Z1990,Z1990⟩,(R u108 Z3105 108),(R (R (R Z4278 u38 38) u86 86) u102 102)⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z6596,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,Z2342,(R u63 Z3265 63),Z4730⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5379 u36 36) u86 86) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1389 u95 95),Z6980,(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u113 Z2623 113),Z3647⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z5816 u38 38) u102 102),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7235 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2932 49),Z3902⟩,⟨⟨(R u79 Z660 79),(R Z6200 u82 82),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2096,Z7756,Z2096,Z2096⟩,(R u127 Z3162 127),(R (R Z4357 u87 87) u120 120)⟩,⟨⟨Z917,Z6712,Z917,Z917⟩,(R u106 Z2386 106),Z3326,(R (R (R (R Z4790 u38 38) u72 72) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5472 u36 36) u87 87),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z7038 u82 82),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,(R u49 Z2712 49),Z3722⟩,⟨⟨(R u65 Z437 65),Z5882,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1786 u36 36),Z7306,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u106 Z2997 106),(R Z4058 u86 86)⟩,⟨⟨Z714,Z6284,Z714,Z714⟩,(R u108 (R u106 Z2176 106) 108),Z3200,(R Z4460 u120 120)⟩,⟨⟨(R Z1074 u86 86),(R Z6782 u68 68),(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R Z2477 u44 44),Z3434,(R (R (R Z4872 u38 38) u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z5646,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1497 u95 95),Z7119,(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R Z2777 u38 38),Z3799⟩,⟨⟨(R u15 Z518 15),(R Z6008 u68 68),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1886,Z7486,Z1886,Z1886⟩,(R u127 Z3061 127),Z4140⟩,⟨⟨(R u79 Z743 79),Z6500,(R u79 Z743 79),(R u79 Z743 79)⟩,(R u108 (R u106 Z2269 106) 108),Z3228,(R (R Z4592 u38 38) u102 102)⟩,⟨⟨(R Z1153 u24 24),Z6889,(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u113 Z2532 113),Z3505,(R (R Z5024 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5190 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1337,Z6935,Z1337,Z1337⟩,(R u113 Z2570 113),Z3595⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R (R Z5793 u38 38) u102 102) u120 120),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7186 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u40 Z2865 40),Z3868⟩,⟨⟨(R u108 Z607 108),Z6136,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z2025 u104 104),Z7684,(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3119,(R Z4296 u86 86)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6620,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2347,(R u63 Z3270 63),(R Z4747 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z5387 u38 38) u86 86) u102 102) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1404,Z6991,Z1404,Z1404⟩,(R u113 Z2636 113),Z3665⟩,⟨⟨(R u40 Z366 40),(R Z5829 u120 120),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7246 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2952 113),(R (R Z3988 u72 72) u86 86)⟩,⟨⟨Z680,(R Z6224 u82 82),Z680,Z680⟩,⟨(R Z2108 u42 42),Z7768,(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3166 127),(R (R (R Z4386 u26 26) u38 38) u102 102)⟩,⟨⟨(R Z969 u87 87),(R Z6721 u68 68),(R Z969 u87 87),(R Z969 u87 87)⟩,Z2401,Z3353,(R (R (R (R Z4817 u26 26) u38 38) u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5503 u87 87) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1465,(R Z7052 u82 82),Z1465,Z1465⟩,Z2724,Z3756⟩,⟨⟨(R u65 Z452 65),Z5918,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1798,Z7412,Z1798,Z1798⟩,(R u106 Z3007 106),Z4072⟩,⟨⟨Z719,Z6316,Z719,Z719⟩,(R u106 Z2180 106),Z3211,Z4484⟩,⟨⟨Z1083,(R Z6819 u68 68),Z1083,Z1083⟩,(R u49 Z2514 49),Z3460,(R Z4878 u72 72)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5702 u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1509,Z7125,Z1509,Z1509⟩,(R (R Z2801 u86 86) u120 120),Z3817⟩,⟨⟨(R u15 Z531 15),Z6032,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1896 u38 38),Z7595,(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3071,Z4160⟩,⟨⟨(R u79 Z748 79),Z6536,(R u79 Z748 79),(R u79 Z748 79)⟩,(R u108 (R u106 Z2280 106) 108),(R u63 Z3247 63),(R (R (R Z4610 u38 38) u102 102) u120 120)⟩,⟨⟨(R Z1256 u26 26),Z6899,(R Z1256 u26 26),(R Z1256 u26 26)⟩,(R u113 Z2536 113),Z3534,(R (R (R Z5079 u38 38) u86 86) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5124 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1285,(R Z6907 u82 82),Z1285,Z1285⟩,(R u49 Z2543 49),Z3553⟩,⟨⟨(R u65 Z237 65),(R (R (R (R Z5758 u36 36) u38 38) u102 102) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u96 Z1529 96),Z7135,(R u96 Z1529 96),(R u96 Z1529 96)⟩,Z2806,Z3843⟩,⟨⟨Z562,Z6068,Z562,Z562⟩,⟨Z1923,Z7629,Z1923,Z1923⟩,Z3089,Z4184⟩,⟨⟨(R u15 Z759 15),Z6560,(R u15 Z759 15),(R u15 Z759 15)⟩,(R u108 Z2293 108),(R u127 Z3253 127),Z4696⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z5331 u26 26) u38 38) u86 86) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1343,Z6945,Z1343,Z1343⟩,(R u49 Z2596 49),Z3632⟩,⟨⟨Z300,(R (R (R Z5808 u38 38) u102 102) u120 120),Z300,Z300⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z7196 u82 82),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,Z2912,Z3881⟩,⟨⟨(R u15 Z632 15),Z6164,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u40 Z2039 40),Z7708,(R u40 Z2039 40),(R u40 Z2039 40)⟩,(R u63 Z3138 63),(R Z4310 u86 86)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6668,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2364,(R u127 (R u96 Z3297 96) 127),(R Z4763 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5413 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 (R u84 Z1425 84) 96),Z6999,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,(R u84 Z2683 84),Z3697⟩,⟨⟨(R u1 Z414 1),Z5858,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z7263 u82 82),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,Z2965,(R (R Z4012 u36 36) u72 72)⟩,⟨⟨Z691,Z6244,Z691,Z691⟩,(R u108 (R u106 Z2164 106) 108),Z3191,(R Z4418 u26 26)⟩,⟨⟨Z1023,(R Z6746 u68 68),Z1023,Z1023⟩,(R u127 (R u79 Z2437 79) 127),Z3380,(R (R Z4846 u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R (R Z5555 u26 26) u38 38) u102 102),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1481,Z7080,Z1481,Z1481⟩,(R u113 Z2739 113),Z3763⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z5960 u68 68),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1817,Z7442,Z1817,Z1817⟩,(R u63 Z3025 63),(R Z4112 u120 120)⟩,⟨⟨(R u15 Z731 15),Z6436,(R u15 Z731 15),(R u15 Z731 15)⟩,(R Z2212 u44 44),Z3221,(R Z4502 u120 120)⟩,⟨⟨Z1094,(R Z6845 u68 68),Z1094,Z1094⟩,(R u113 Z2525 113),Z3488,(R Z4903 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5157 u38 38) u102 102),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1318,(R Z6915 u82 82),Z1318,Z1318⟩,(R u49 Z2547 49),Z3577⟩,⟨⟨Z261,(R Z5763 u36 36),Z261,Z261⟩,⟨Z1536,Z7151,Z1536,Z1536⟩,(R u63 Z2821 63),Z3854⟩,⟨⟨Z573,(R Z6104 u82 82),Z573,Z573⟩,⟨(R u40 Z1983 40),Z7639,(R u40 Z1983 40),(R u40 Z1983 40)⟩,(R Z3096 u44 44),(R Z4262 u86 86)⟩,⟨⟨(R u15 Z765 15),Z6580,(R u15 Z765 15),(R u15 Z765 15)⟩,Z2303,(R u127 Z3258 127),(R Z4712 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5359 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1382,Z6972,Z1382,Z1382⟩,(R u49 Z2610 49),Z3639⟩,⟨⟨(R u15 Z320 15),(R (R Z5813 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7201 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2927 49),Z3885⟩,⟨⟨(R u79 Z647 79),(R Z6184 u82 82),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),Z7732,(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,(R u127 Z3152 127),(R (R (R Z4336 u38 38) u87 87) u102 102)⟩,⟨⟨(R Z887 u20 20),Z6700,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u106 Z2380 106),Z3320,(R (R (R Z4784 u72 72) u86 86) u87 87)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5451 u87 87) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u96 (R u84 Z1431 84) 96),Z7032,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,Z2700,Z3706⟩,⟨⟨(R u1 Z424 1),Z5868,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1782,(R Z7291 u82 82),Z1782,Z1782⟩,(R (R Z2989 u26 26) u42 42),(R (R Z4040 u72 72) u120 120)⟩,⟨⟨Z702,Z6264,Z702,Z702⟩,(R u108 (R u106 Z2173 106) 108),Z3197,Z4440⟩,⟨⟨(R (R Z1070 u86 86) u87 87),(R (R Z6753 u68 68) u82 82),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,Z2454,Z3418,(R (R (R Z4868 u38 38) u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5621 u38 38) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1494 u95 95),Z7107,(R Z1494 u95 95),(R Z1494 u95 95)⟩,Z2768,Z3773⟩,⟨⟨(R u106 Z501 106),(R Z5992 u68 68),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u108 Z1858 108),Z7459,(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u127 Z3051 127),(R Z4132 u87 87)⟩,⟨⟨(R u15 Z736 15),Z6460,(R u15 Z736 15),(R u15 Z736 15)⟩,(R u108 Z2224 108),Z3225,(R (R (R Z4556 u36 36) u38 38) u102 102)⟩,⟨⟨(R Z1102 u24 24),(R Z6883 u68 68),(R Z1102 u24 24),(R Z1102 u24 24)⟩,(R u113 Z2529 113),Z3495,(R (R (R Z5012 u36 36) u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5164 u38 38) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1333,Z6930,Z1333,Z1333⟩,(R u49 Z2551 49),Z3585⟩,⟨⟨(R Z272 u38 38),(R Z5782 u36 36),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1545,Z7170,Z1545,Z1545⟩,(R u127 Z2849 127),Z3863⟩,⟨⟨(R Z587 u44 44),Z6125,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z2003,Z7650,Z2003,Z2003⟩,Z3108,(R (R (R Z4280 u38 38) u86 86) u102 102)⟩,⟨⟨(R u79 Z788 79),Z6600,(R u79 Z788 79),(R u79 Z788 79)⟩,Z2343,(R u63 Z3266 63),(R Z4733 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5382 u38 38) u86 86) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1390 u95 95),Z6981,(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u113 Z2633 113),Z3649⟩,⟨⟨Z354,Z5823,Z354,Z354⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7236 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2940 113),(R (R Z3938 u38 38) u102 102)⟩,⟨⟨Z671,(R Z6204 u82 82),Z671,Z671⟩,⟨(R Z2104 u42 42),Z7757,(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3163 127),(R (R Z4359 u87 87) u120 120)⟩,⟨⟨(R Z940 u20 20),(R Z6713 u68 68),(R Z940 u20 20),(R Z940 u20 20)⟩,Z2390,Z3327,(R (R Z4798 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z5477 u38 38) u87 87) u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z7042 u82 82),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,(R u49 Z2713 49),Z3724⟩,⟨⟨(R u65 Z440 65),(R Z5886 u82 82),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1788 u36 36),Z7331,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u106 Z3001 106),(R Z4060 u86 86)⟩,⟨⟨Z715,Z6288,Z715,Z715⟩,(R u108 (R u106 Z2177 106) 108),Z3201,Z4466⟩,⟨⟨(R Z1075 u87 87),(R Z6791 u68 68),(R Z1075 u87 87),(R Z1075 u87 87)⟩,(R Z2504 u104 104),Z3437,(R (R (R (R Z4873 u38 38) u72 72) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z5675 u38 38) u102 102),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1499 u95 95),Z7120,(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R Z2778 u38 38),Z3803⟩,⟨⟨(R u15 Z519 15),(R Z6013 u68 68),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1892 u38 38),Z7488,(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u127 Z3062 127),Z4144⟩,⟨⟨(R u79 Z744 79),Z6504,(R u79 Z744 79),(R u79 Z744 79)⟩,(R u108 (R u106 Z2270 106) 108),Z3229,(R (R Z4600 u38 38) u102 102)⟩,⟨⟨(R Z1154 u24 24),Z6890,(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u113 Z2533 113),Z3517,(R (R Z5025 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5191 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1338 u82 82),Z6936,(R Z1338 u82 82),(R Z1338 u82 82)⟩,(R u113 Z2572 113),Z3596⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R (R Z5795 u38 38) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7190 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u40 Z2871 40),Z3873⟩,⟨⟨(R Z612 u68 68),Z6140,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R Z2027 u104 104),Z7687,(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3124,(R Z4298 u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6624,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2348,(R u63 Z3272 63),(R (R Z4752 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5388 u38 38) u86 86) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1415 u20 20) u26 26) u32 32),Z6992,(R (R (R Z1415 u20 20) u26 26) u32 32),(R (R (R Z1415 u20 20) u26 26) u32 32)⟩,Z2647,Z3666⟩,⟨⟨(R u40 Z368 40),Z5830,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1712,(R Z7247 u82 82),Z1712,Z1712⟩,(R u113 Z2953 113),(R (R Z3994 u26 26) u72 72)⟩,⟨⟨Z686,(R Z6225 u82 82),Z686,Z686⟩,⟨(R u106 Z2110 106),Z7785,(R u106 Z2110 106),(R u106 Z2110 106)⟩,Z3175,(R (R (R Z4388 u26 26) u38 38) u102 102)⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R Z6727 u68 68),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,(R u63 (R u15 Z2411 15) 63),Z3357,(R (R (R Z4829 u38 38) u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5506 u87 87) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1468,Z7057,Z1468,Z1468⟩,(R u113 Z2727 113),Z3758⟩,⟨⟨Z459,Z5922,Z459,Z459⟩,⟨Z1812,Z7422,Z1812,Z1812⟩,(R u106 Z3008 106),Z4076⟩,⟨⟨Z720,Z6336,Z720,Z720⟩,(R u106 Z2187 106),Z3212,Z4492⟩,⟨⟨Z1084,(R Z6829 u68 68),Z1084,Z1084⟩,(R u49 Z2515 49),Z3463,(R Z4894 u72 72)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z5753 u36 36) u38 38) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1510,Z7126,Z1510,Z1510⟩,(R (R (R Z2802 u86 86) u102 102) u120 120),Z3823⟩,⟨⟨(R u79 Z544 79),(R Z6036 u82 82),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1911,Z7596,Z1911,Z1911⟩,Z3073,Z4168⟩,⟨⟨(R u79 Z750 79),Z6537,(R u79 Z750 79),(R u79 Z750 79)⟩,(R u108 (R u106 Z2281 106) 108),(R u127 Z3248 127),(R (R Z4616 u38 38) u102 102)⟩,⟨⟨(R Z1257 u26 26),Z6900,(R Z1257 u26 26),(R Z1257 u26 26)⟩,(R u113 Z2537 113),Z3536,(R Z5083 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5128 u36 36),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1286,(R Z6908 u82 82),Z1286,Z1286⟩,(R u49 Z2544 49),Z3560⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5759 u36 36) u38 38) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 Z1530 96),Z7136,(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R u63 Z2814 63),Z3847⟩,⟨⟨Z565,Z6088,Z565,Z565⟩,⟨Z1977,Z7631,Z1977,Z1977⟩,(R Z3092 u44 44),Z4188⟩,⟨⟨(R u15 Z760 15),Z6564,(R u15 Z760 15),(R u15 Z760 15)⟩,Z2300,(R u127 Z3254 127),Z4704⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5346 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1364,Z6961,Z1364,Z1364⟩,(R u49 Z2597 49),Z3633⟩,⟨⟨(R u15 Z308 15),(R (R Z5810 u38 38) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z7198 u82 82),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,(R u49 Z2920 49),Z3882⟩,⟨⟨(R u15 Z634 15),Z6168,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u40 Z2040 40),Z7719,(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R u63 Z3139 63),(R Z4320 u87 87)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6672,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R (R Z2369 u38 38) u42 42),(R u127 (R u96 Z3300 96) 127),(R Z4764 u72 72)⟩⟩,⟨⟨⟨Z88,(R Z5414 u86 86),Z88,Z88⟩,⟨(R u96 Z1426 96),Z7000,(R u96 Z1426 96),(R u96 Z1426 96)⟩,(R u84 Z2689 84),Z3701⟩,⟨⟨(R u1 Z415 1),(R Z5863 u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z7281 u82 82),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,Z2966,(R (R (R Z4014 u38 38) u72 72) u102 102)⟩,⟨⟨Z693,Z6248,Z693,Z693⟩,(R u108 (R u106 Z2165 106) 108),Z3194,Z4422⟩,⟨⟨Z1025,(R Z6747 u68 68),Z1025,Z1025⟩,(R u127 (R u79 Z2443 79) 127),Z3412,(R (R (R (R Z4859 u36 36) u38 38) u72 72) u102 102)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R (R (R Z5556 u26 26) u38 38) u102 102) u120 120),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1482,Z7081,Z1482,Z1482⟩,(R u113 Z2744 113),Z3764⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z5964 u68 68) u82 82),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u108 Z1846 108),Z7443,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u63 Z3035 63),Z4116⟩,⟨⟨(R u15 Z732 15),Z6440,(R u15 Z732 15),(R u15 Z732 15)⟩,(R Z2214 u44 44),Z3222,(R Z4504 u120 120)⟩,⟨⟨Z1095,(R Z6846 u68 68),Z1095,Z1095⟩,(R u113 Z2526 113),Z3489,(R Z4948 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5160 u38 38) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1321,(R Z6916 u82 82),Z1321,Z1321⟩,(R u49 Z2548 49),Z3578⟩,⟨⟨(R Z269 u38 38),(R Z5775 u36 36),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u96 Z1538 96),Z7159,(R u96 Z1538 96),(R u96 Z1538 96)⟩,(R u63 Z2824 63),Z3858⟩,⟨⟨Z576,Z6108,Z576,Z576⟩,⟨(R u40 Z1984 40),Z7641,(R u40 Z1984 40),(R u40 Z1984 40)⟩,(R Z3097 u44 44),(R Z4264 u86 86)⟩,⟨⟨(R u15 Z767 15),Z6588,(R u15 Z767 15),(R u15 Z767 15)⟩,Z2304,(R u127 Z3260 127),Z4720⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z5373 u36 36) u38 38) u86 86) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1387,Z6976,Z1387,Z1387⟩,(R u113 Z2621 113),Z3641⟩,⟨⟨(R u79 Z341 79),(R (R (R Z5814 u38 38) u102 102) u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7226 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2929 49),Z3886⟩,⟨⟨(R u79 Z648 79),(R Z6188 u82 82),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),Z7738,(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,(R u127 Z3153 127),(R Z4352 u87 87)⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z6704,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,(R u106 Z2381 106),Z3324,(R (R Z4787 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R (R Z5464 u36 36) u38 38) u87 87) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 Z1432 96),Z7034,(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R u49 Z2706 49),Z3716⟩,⟨⟨(R u1 Z426 1),(R Z5870 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1783,(R Z7292 u82 82),Z1783,Z1783⟩,(R (R Z2990 u26 26) u42 42),(R Z4046 u72 72)⟩,⟨⟨Z708,Z6272,Z708,Z708⟩,(R u108 (R u106 Z2174 106) 108),Z3198,Z4448⟩,⟨⟨(R (R Z1071 u86 86) u87 87),(R (R Z6762 u68 68) u82 82),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,(R u40 Z2468 40),Z3420,(R (R (R Z4870 u38 38) u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z5622 u38 38) u102 102) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1495 u95 95),Z7114,(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R Z2774 u38 38),Z3793⟩,⟨⟨(R u106 Z504 106),(R Z5996 u68 68),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R (R Z1867 u68 68) u104 104),Z7460,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,(R u127 Z3056 127),(R Z4134 u26 26)⟩,⟨⟨(R u15 Z741 15),Z6484,(R u15 Z741 15),(R u15 Z741 15)⟩,Z2235,Z3226,(R Z4572 u36 36)⟩,⟨⟨Z1148,(R Z6884 u82 82),Z1148,Z1148⟩,(R u113 Z2530 113),Z3496,(R (R Z5021 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5166,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1335 u82 82),Z6931,(R Z1335 u82 82),(R Z1335 u82 82)⟩,(R u113 Z2568 113),Z3589⟩,⟨⟨(R Z273 u38 38),(R (R Z5791 u38 38) u102 102),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1551 u86 86),Z7171,(R Z1551 u86 86),(R Z1551 u86 86)⟩,(R (R Z2855 u87 87) u120 120),Z3864⟩,⟨⟨(R Z588 u44 44),Z6128,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z2015,Z7676,Z2015,Z2015⟩,(R u108 Z3111 108),(R Z4284 u86 86)⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z6608,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,Z2344,(R u63 Z3267 63),(R (R Z4735 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5385 u38 38) u86 86) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1392 u95 95),Z6988,(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u113 Z2634 113),Z3651⟩,⟨⟨(R u40 Z360 40),Z5824,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7237 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2943 113),(R Z3976 u72 72)⟩,⟨⟨Z677,(R Z6212 u82 82),Z677,Z677⟩,⟨(R Z2105 u42 42),Z7766,(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u127 Z3164 127),(R Z4370 u26 26)⟩,⟨⟨(R Z941 u20 20),(R (R Z6714 u68 68) u82 82),(R Z941 u20 20),(R Z941 u20 20)⟩,(R u106 Z2393 106),Z3351,(R (R (R (R Z4804 u38 38) u72 72) u87 87) u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z5478 u38 38) u87 87) u102 102) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1447,(R Z7049 u82 82),Z1447,Z1447⟩,(R u49 Z2717 49),Z3733⟩,⟨⟨(R u65 Z446 65),Z5890,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1789 u36 36),Z7359,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z3002,(R Z4064 u87 87)⟩,⟨⟨Z717,Z6292,Z717,Z717⟩,(R u108 (R u106 Z2178 106) 108),Z3203,(R (R Z4478 u38 38) u102 102)⟩,⟨⟨Z1081,(R Z6808 u68 68),Z1081,Z1081⟩,(R u49 Z2509 49),Z3439,(R (R (R Z4874 u38 38) u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5676 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1500,Z7122,Z1500,Z1500⟩,(R Z2779 u38 38),Z3810⟩,⟨⟨(R u15 Z524 15),(R Z6016 u68 68),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1893 u38 38),Z7577,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u127 Z3063 127),(R (R Z4154 u38 38) u102 102)⟩,⟨⟨(R u79 Z746 79),Z6520,(R u79 Z746 79),(R u79 Z746 79)⟩,(R u108 (R u106 Z2271 106) 108),(R u63 Z3233 63),(R (R Z4604 u38 38) u102 102)⟩,⟨⟨Z1235,Z6897,Z1235,Z1235⟩,(R u113 Z2534 113),Z3527,(R (R (R Z5026 u38 38) u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5192,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1339 u82 82),Z6937,(R Z1339 u82 82),(R Z1339 u82 82)⟩,(R u113 Z2573 113),Z3602⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R (R Z5803 u38 38) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z7191 u82 82),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,(R u40 Z2873 40),Z3874⟩,⟨⟨Z618,Z6148,Z618,Z618⟩,⟨(R Z2028 u104 104),Z7693,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u63 Z3125 63),(R Z4300 u86 86)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6628,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2351,(R u127 Z3291 127),(R Z4755 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5389 u38 38) u86 86) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1416 u20 20) u26 26) u32 32),Z6995,(R (R (R Z1416 u20 20) u26 26) u32 32),(R (R (R Z1416 u20 20) u26 26) u32 32)⟩,(R (R Z2670 u20 20) u36 36),Z3668⟩,⟨⟨(R u40 Z371 40),Z5853,(R u40 Z371 40),(R u40 Z371 40)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z7254 u82 82),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,(R u113 Z2955 113),(R Z3998 u72 72)⟩,⟨⟨Z688,(R Z6228 u82 82),Z688,Z688⟩,⟨(R u106 Z2115 106),Z7840,(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z3177,(R Z4402 u26 26)⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R Z6729 u68 68),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,(R u63 (R u15 Z2417 15) 63),Z3359,(R Z4837 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z5542 u26 26) u36 36) u38 38) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1470,Z7071,Z1470,Z1470⟩,(R u113 Z2731 113),Z3759⟩,⟨⟨Z460,Z5930,Z460,Z460⟩,⟨Z1813,Z7423,Z1813,Z1813⟩,(R u106 Z3010 106),(R (R Z4086 u38 38) u102 102)⟩,⟨⟨Z721,Z6340,Z721,Z721⟩,Z2203,Z3214,Z4496⟩,⟨⟨Z1085,(R Z6837 u68 68),Z1085,Z1085⟩,(R u49 Z2518 49),Z3464,(R Z4897 u72 72)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z5755 u36 36) u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1520,Z7127,Z1520,Z1520⟩,(R (R (R Z2803 u86 86) u102 102) u120 120),Z3826⟩,⟨⟨(R u79 Z550 79),Z6040,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1918 u102 102),Z7604,(R Z1918 u102 102),(R Z1918 u102 102)⟩,Z3080,Z4172⟩,⟨⟨(R u79 Z751 79),Z6540,(R u79 Z751 79),(R u79 Z751 79)⟩,(R u108 (R u106 Z2282 106) 108),(R u127 Z3249 127),(R (R Z4618 u38 38) u102 102)⟩,⟨⟨(R Z1259 u26 26),(R Z6902 u82 82),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u113 Z2540 113),Z3538,(R Z5084 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5148 u36 36) u38 38) u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1287,(R Z6911 u82 82),Z1287,Z1287⟩,(R u49 Z2545 49),Z3572⟩,⟨⟨Z247,(R (R (R Z5760 u36 36) u38 38) u102 102),Z247,Z247⟩,⟨Z1532,Z7143,Z1532,Z1532⟩,(R u63 Z2815 63),Z3848⟩,⟨⟨Z567,Z6092,Z567,Z567⟩,⟨(R u40 Z1978 40),Z7632,(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R Z3094 u44 44),(R (R Z4256 u86 86) u87 87)⟩,⟨⟨(R u15 Z762 15),Z6568,(R u15 Z762 15),(R u15 Z762 15)⟩,Z2301,(R u127 Z3255 127),Z4706⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5348 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1366,Z6970,Z1366,Z1366⟩,(R u49 Z2598 49),Z3635⟩,⟨⟨(R u15 Z315 15),(R (R (R Z5811 u38 38) u102 102) u120 120),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z7199 u82 82),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,(R u49 Z2921 49),Z3883⟩,⟨⟨(R u79 Z645 79),(R Z6172 u82 82),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u40 Z2050 40),Z7721,(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R u63 Z3140 63),(R Z4324 u87 87)⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z6692,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,(R (R Z2370 u38 38) u42 42),Z3317,(R Z4766 u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5417 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 Z1427 96),Z7007,(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u84 Z2693 84),Z3703⟩,⟨⟨(R u1 Z421 1),(R Z5866 u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1761 u102 102),(R Z7288 u82 82),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2976,(R Z4017 u72 72)⟩,⟨⟨Z694,Z6256,Z694,Z694⟩,(R u108 (R u106 Z2166 106) 108),Z3195,(R Z4432 u36 36)⟩,⟨⟨Z1046,(R (R Z6749 u68 68) u82 82),Z1046,Z1046⟩,(R u127 (R u79 Z2446 79) 127),Z3413,(R (R Z4862 u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R (R Z5557 u26 26) u38 38) u102 102),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1490,Z7103,Z1490,Z1490⟩,(R u113 Z2745 113),Z3765⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z5968 u68 68),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1847,Z7451,Z1847,Z1847⟩,(R u63 Z3036 63),Z4118⟩,⟨⟨(R u15 Z733 15),Z6444,(R u15 Z733 15),(R u15 Z733 15)⟩,(R u108 Z2217 108),Z3223,Z4508⟩,⟨⟨Z1096,(R Z6872 u68 68),Z1096,Z1096⟩,(R u113 Z2527 113),Z3491,(R (R Z4949 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5161 u38 38) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1324,Z6921,Z1324,Z1324⟩,(R u49 Z2549 49),Z3579⟩,⟨⟨(R Z270 u38 38),(R (R Z5776 u36 36) u120 120),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u96 Z1539 96),Z7161,(R u96 Z1539 96),(R u96 Z1539 96)⟩,(R u63 Z2826 63),Z3860⟩,⟨⟨Z579,Z6112,Z579,Z579⟩,⟨Z1989,Z7642,Z1989,Z1989⟩,Z3099,(R Z4268 u86 86)⟩,⟨⟨(R u79 Z785 79),Z6592,(R u79 Z785 79),(R u79 Z785 79)⟩,Z2318,(R u127 (R Z3263 u95 95) 127),(R Z4726 u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5378 u36 36) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1388 u95 95),Z6978,(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u113 Z2622 113),Z3642⟩,⟨⟨(R u79 Z344 79),(R (R (R Z5815 u38 38) u102 102) u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7227 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2930 49),(R Z3894 u72 72)⟩,⟨⟨(R u79 Z658 79),(R Z6196 u82 82),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2095,Z7739,Z2095,Z2095⟩,(R u127 Z3154 127),(R Z4356 u87 87)⟩,⟨⟨(R Z889 u26 26),Z6708,(R Z889 u26 26),(R Z889 u26 26)⟩,Z2384,Z3325,(R (R (R Z4789 u36 36) u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5469 u36 36) u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 Z1433 96),Z7036,(R u96 Z1433 96),(R u96 Z1433 96)⟩,(R u49 Z2707 49),Z3719⟩,⟨⟨(R u65 Z434 65),(R Z5872 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1785,Z7296,Z1785,Z1785⟩,Z2992,Z4052⟩,⟨⟨Z711,Z6280,Z711,Z711⟩,(R u108 (R u106 Z2175 106) 108),Z3199,(R Z4458 u120 120)⟩,⟨⟨(R (R Z1072 u86 86) u87 87),(R Z6769 u68 68),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,(R u40 Z2469 40),Z3432,(R (R (R Z4871 u38 38) u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5639,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1496 u95 95),Z7118,(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R Z2776 u38 38),Z3794⟩,⟨⟨Z512,(R Z6000 u68 68),Z512,Z512⟩,⟨Z1885,Z7484,Z1885,Z1885⟩,(R u127 Z3057 127),Z4138⟩,⟨⟨(R u79 Z742 79),Z6496,(R u79 Z742 79),(R u79 Z742 79)⟩,Z2241,Z3227,(R (R Z4580 u36 36) u120 120)⟩,⟨⟨(R Z1151 u24 24),Z6886,(R Z1151 u24 24),(R Z1151 u24 24)⟩,(R u113 Z2531 113),Z3498,(R (R Z5023 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5184 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1336 u82 82),Z6934,(R Z1336 u82 82),(R Z1336 u82 82)⟩,(R u113 Z2569 113),Z3591⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z5792 u38 38) u102 102),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7172,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u40 Z2862 40),Z3866⟩,⟨⟨(R Z590 u44 44),Z6132,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z2024 u104 104),Z7683,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u108 Z3114 108),(R Z4292 u86 86)⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z6616,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,Z2345,(R u63 Z3269 63),(R (R (R Z4742 u38 38) u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5386 u38 38) u86 86) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1394,Z6990,Z1394,Z1394⟩,(R u113 Z2635 113),Z3661⟩,⟨⟨Z364,Z5828,Z364,Z364⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7245 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2947 113),(R Z3980 u72 72)⟩,⟨⟨Z678,(R Z6220 u82 82),Z678,Z678⟩,⟨(R Z2107 u42 42),Z7767,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3165 127),(R Z4374 u26 26)⟩,⟨⟨(R u84 Z952 84),(R Z6716 u68 68),(R u84 Z952 84),(R u84 Z952 84)⟩,(R Z2398 u102 102),Z3352,(R (R (R Z4810 u72 72) u87 87) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5494 u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1464,(R Z7051 u82 82),Z1464,Z1464⟩,(R u49 Z2719 49),Z3746⟩,⟨⟨(R u65 Z449 65),Z5914,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1797,Z7360,Z1797,Z1797⟩,(R u106 Z3003 106),(R Z4066 u26 26)⟩,⟨⟨Z718,Z6312,Z718,Z718⟩,(R u106 Z2179 106),Z3208,(R (R Z4480 u38 38) u102 102)⟩,⟨⟨Z1082,(R Z6817 u68 68),Z1082,Z1082⟩,(R u49 Z2510 49),Z3452,(R (R (R Z4875 u38 38) u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z5677 u38 38) u102 102) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1508,Z7124,Z1508,Z1508⟩,(R (R Z2800 u102 102) u120 120),Z3813⟩,⟨⟨(R u15 Z525 15),(R Z6020 u68 68),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1894 u38 38),Z7594,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3068,(R (R Z4156 u38 38) u102 102)⟩,⟨⟨(R u79 Z747 79),Z6524,(R u79 Z747 79),(R u79 Z747 79)⟩,(R u108 (R u106 Z2279 106) 108),(R u63 Z3238 63),(R (R Z4608 u38 38) u102 102)⟩,⟨⟨Z1248,Z6898,Z1248,Z1248⟩,(R u113 Z2535 113),Z3528,Z5050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5323 u86 86) u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1340 u82 82),Z6943,(R Z1340 u82 82),(R Z1340 u82 82)⟩,Z2594,Z3613⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R (R Z5804 u38 38) u102 102) u120 120),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z7192 u82 82),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,(R u40 Z2876 40),Z3875⟩,⟨⟨(R u15 Z621 15),Z6156,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2029,Z7694,Z2029,Z2029⟩,(R u63 Z3127 63),(R Z4306 u86 86)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6660,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2352,(R u127 Z3293 127),(R Z4756 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5408 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1420 u20 20) u26 26) u32 32),Z6997,(R (R (R Z1420 u20 20) u26 26) u32 32),(R (R (R Z1420 u20 20) u26 26) u32 32)⟩,(R (R Z2671 u20 20) u36 36),Z3686⟩,⟨⟨Z406,(R Z5854 u120 120),Z406,Z406⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z7255 u82 82),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,(R u113 Z2956 113),(R Z4000 u72 72)⟩,⟨⟨Z689,(R Z6232 u82 82),Z689,Z689⟩,⟨Z2135,Z7849,Z2135,Z2135⟩,Z3183,(R Z4406 u26 26)⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),(R (R Z6731 u68 68) u82 82),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,(R u63 (R u15 Z2420 15) 63),Z3375,(R (R Z4839 u36 36) u72 72)⟩⟩,⟨⟨⟨Z146,(R (R (R Z5551 u26 26) u38 38) u102 102),Z146,Z146⟩,⟨Z1471,Z7078,Z1471,Z1471⟩,(R u113 Z2732 113),Z3760⟩,⟨⟨(R Z481 u42 42),Z5942,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1814,Z7432,Z1814,Z1814⟩,Z3013,(R (R Z4088 u38 38) u102 102)⟩,⟨⟨Z722,Z6344,Z722,Z722⟩,Z2204,Z3217,Z4498⟩,⟨⟨Z1086,(R Z6838 u68 68),Z1086,Z1086⟩,(R u49 Z2520 49),Z3465,(R (R Z4898 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z5756 u36 36) u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1522 u26 26) u32 32),Z7133,(R (R Z1522 u26 26) u32 32),(R (R Z1522 u26 26) u32 32)⟩,(R (R Z2804 u86 86) u102 102),Z3827⟩,⟨⟨(R u79 Z555 79),Z6060,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1919 u102 102),Z7611,(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3082,Z4176⟩,⟨⟨(R u79 Z753 79),Z6548,(R u79 Z753 79),(R u79 Z753 79)⟩,(R u108 (R u106 Z2283 106) 108),(R u127 Z3250 127),(R (R Z4620 u38 38) u102 102)⟩,⟨⟨(R Z1260 u26 26),(R Z6905 u82 82),(R Z1260 u26 26),(R Z1260 u26 26)⟩,Z2541,Z3539,(R (R Z5099 u87 87) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15782 ok15782)
