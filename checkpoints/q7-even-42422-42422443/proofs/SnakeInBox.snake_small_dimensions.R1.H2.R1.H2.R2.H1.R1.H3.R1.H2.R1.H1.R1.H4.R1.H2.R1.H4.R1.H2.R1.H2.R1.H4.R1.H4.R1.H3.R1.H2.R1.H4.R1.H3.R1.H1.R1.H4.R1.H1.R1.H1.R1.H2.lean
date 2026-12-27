import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s23882 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 1269911) (lf 12214403126) (lf 1269911) (lf 1269911)) (node (lf 48933166964745) (lf 6567707497755597504520) (lf 48933166964745) (lf 48933166964745)) (node (lf 139104933028021) (lf 1098976173398392882) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 83572548509828) (lf 12886237248) (lf 83572548509828) (lf 83572548509828)) (node (lf 1941645) (lf 666607518017028104) (lf 1941645) (lf 1941645)) (node (lf 1728595) (lf 666609714691473420) (lf 1728595) (lf 1728595)) (node (lf 141304224719085) (lf 9003074068540780544074) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5570207763) (lf 7527082313574408159256) (lf 5570207763) (lf 5570207763)) (node (lf 134702591025301) (lf 122606955348004) (lf 134702591025301) (lf 134702591025301)) (node (lf 139103053766861) (lf 801722103438393364) (lf 139103053766861) (lf 139103053766861)) (lf 3375377)) (node (node (lf 84122774184073) (lf 12214255656) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124558541550665754) (lf 122609640030268) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1941613) (lf 990900775847247908) (lf 1941613) (lf 1941613)) (lf 3195211))) (node (node (node (lf 729663413244969092) (lf 864780748316999696) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 4362346513) (lf 1116998268757803072) (lf 4362346513) (lf 4362346513)) (node (lf 1053962173398221003) (lf 74772696563720) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16577880247) (lf 945857082320977976) (lf 16577880247) (lf 16577880247))) (node (node (lf 42333143932939) (lf 6641512492847125954576) (lf 42333143932939) (lf 42333143932939)) (node (lf 1581201) (lf 74773166751752) (lf 1581201) (lf 1581201)) (node (lf 2007251) (lf 7453232280287582666764) (lf 2007251) (lf 2007251)) (lf 2105591)) (node (node (lf 29139004497941) (lf 927825091357114392) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669491) (lf 129757338239012) (lf 135802102669491) (lf 135802102669491)) (node (lf 942181) (lf 1098959680723976212) (lf 942181) (lf 942181)) (lf 3490079)) (node (node (lf 6107389979) (lf 981897974504865832) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860061) (lf 1099000917913403462) (lf 68723570860061) (lf 68723570860061)) (node (lf 16980484301) (lf 7453250308979743342630) (lf 16980484301) (lf 16980484301)) (lf 3359063))) (node (node (node (lf 4764803079) (lf 89620667236380) (lf 4764803079) (lf 4764803079)) (node (lf 10773132748219717271556) (lf 14362001480) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15906480331) (lf 9002812823478508863496) (lf 15906480331) (lf 15906480331)) (node (lf 1153058410315284664) (lf 990893079266000952) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13758505101) (lf 100065222246416) (lf 13758505101) (lf 13758505101)) (node (lf 133603213615283) (lf 105012756414476) (lf 133603213615283) (lf 133603213615283)) (node (lf 1108007568553853078) (lf 891789696731414540) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8658067569)) (node (node (lf 10268876933) (lf 6715425576528734748700) (lf 10268876933) (lf 10268876933)) (node (lf 31339772715033) (lf 122606687289382) (lf 31339772715033) (lf 31339772715033)) (node (lf 13208400242012120989734) (lf 91263491948580) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3359023)) (node (node (lf 51129237020685) (lf 100067638165556) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806208975238779568160) (lf 1062964973599031378) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1657395039200723052) (lf 91265371176998) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3318163))) (node (node (node (lf 22541129293829) (lf 918833290969448500) (lf 22541129293829) (lf 22541129293829)) (node (lf 22542605918217) (lf 119861129461846) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071978770998018190) (lf 7453376393276635529224) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727732084845) (lf 1098999263142838332) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13892706443) (lf 138548129792016) (lf 13892706443) (lf 13892706443)) (node (lf 29140480991253) (lf 1004411578487455764) (lf 29140480991253) (lf 29140480991253)) (node (lf 138003407790235) (lf 909808493555646484) (lf 138003407790235) (lf 138003407790235)) (lf 3260675)) (node (node (lf 10268893319) (lf 10469572636) (lf 10268893319) (lf 10268893319)) (node (lf 106115288719513) (lf 122607492595762) (lf 106115288719513) (lf 106115288719513)) (node (lf 1925227) (lf 97862440861732) (lf 1925227) (lf 1925227)) (lf 3277117)) (node (node (lf 8117288054694580748428) (lf 9298077846437966217268) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 56630687948871) (lf 1099008059235991647) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846315731) (lf 7305739408983605051434) (lf 16846315731) (lf 16846315731)) (lf 3482023)))) (node (node (node (node (lf 155659) (lf 3408255) (lf 155659) (lf 155659)) (node (lf 1237135) (lf 119858981978166) (lf 1237135) (lf 1237135)) (node (lf 50033081294923) (lf 7453151213295266594824) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121147495) (lf 7748542335944778924082) (lf 8121147495) (lf 8121147495))) (node (node (lf 2885902347) (lf 13691543628) (lf 2885902347) (lf 2885902347)) (node (lf 61026049810471) (lf 860278797419986952) (lf 61026049810471) (lf 61026049810471)) (node (lf 12470404365078690807826) (lf 666609716570521612) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1153060609606975724) (lf 1099008059235991640) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10134659219) (lf 819738699897421848) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296319124) (lf 14965768228) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14832738461) (lf 7453313349478921994260) (lf 14832738461) (lf 14832738461)) (lf 3178773)) (node (node (lf 101715094446217) (lf 1135009369000722472) (lf 101715094446217) (lf 101715094446217)) (node (lf 138001260109979) (lf 129757338239036) (lf 138001260109979) (lf 138001260109979)) (node (lf 13429734148749317144652) (lf 111056580591652) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3342667))) (node (node (node (lf 2483101701) (lf 1080953530431176720) (lf 2483101701) (lf 2483101701)) (node (lf 10805780625) (lf 113262583201856) (lf 10805780625) (lf 10805780625)) (node (lf 1053962173398212746) (lf 747672308961034248) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 2039929) (lf 1098979471933276216) (lf 2039929) (lf 2039929))) (node (node (lf 9887797105876965343236) (lf 7084252365015470014480) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131954281660560) (lf 1098953083654496264) (lf 131954281660560) (lf 131954281660560)) (node (lf 1810581) (lf 765688906493804556) (lf 1810581) (lf 1810581)) (lf 2056439)) (node (node (lf 10182836931262867980292) (lf 9150503878454858579992) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653869361651925158) (lf 860280998456541222) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990887) (lf 9002902902068126203924) (lf 1990887) (lf 1990887)) (lf 3227941)) (node (node (lf 14698127515) (lf 14630469672) (lf 14698127515) (lf 14698127515)) (node (lf 68723570810909) (lf 111057050468426) (lf 68723570810909) (lf 68723570810909)) (node (lf 7449960495) (lf 801731997163995174) (lf 7449960495) (lf 7449960495)) (lf 3227993))) (node (node (node (lf 9597689991) (lf 102265520603176) (lf 9597689991) (lf 9597689991)) (node (lf 10773348927598900822020) (lf 16912449608) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15906611405) (lf 7748461248061741924360) (lf 15906611405) (lf 15906611405)) (node (lf 8255135803) (lf 9003002001051137835064) (lf 8255135803) (lf 8255135803))) (node (node (lf 13758603405) (lf 105562780467216) (lf 13758603405) (lf 13758603405)) (node (lf 8929061901273753084066) (lf 1004423672578670604) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 66526426882073) (lf 7748524300655548481548) (lf 66526426882073) (lf 66526426882073)) (lf 8657969217)) (node (node (lf 12147990677) (lf 98966515908636) (lf 12147990677) (lf 12147990677)) (node (lf 35737953542169) (lf 1062972118746890278) (lf 35737953542169) (lf 35737953542169)) (node (lf 1892519) (lf 91265370996772) (lf 1892519) (lf 1892519)) (lf 3522863)) (node (node (lf 85837127537679366701088780) (lf 837768491569725492) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806492703664705568800) (lf 120959097602136) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1974509) (lf 9002902911963730853926) (lf 1974509) (lf 1974509)) (lf 3260771))) (node (node (node (lf 40134926082057) (lf 864791194952532022) (lf 40134926082057) (lf 40134926082057)) (node (lf 1333096278779002888) (lf 131956025983066) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 5302231057) (lf 9002902895471056437256) (lf 5302231057) (lf 5302231057)) (node (lf 70926889492541) (lf 8707809067571555745862) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 7600842263877932630150) (lf 85772107743256) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538930286613) (lf 105013293285396) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956933029609626) (lf 6789149498030877360148) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326211)) (node (node (lf 14429642899) (lf 117658213859356) (lf 14429642899) (lf 14429642899)) (node (lf 136902151184565) (lf 1098983324385181746) (lf 136902151184565) (lf 136902151184565)) (node (lf 8255266891) (lf 909828284765110308) (lf 8255266891) (lf 8255266891)) (lf 3440961)) (node (node (lf 990879889489035404) (lf 117659824472116) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 98531217785703672605851654) (lf 6272523563778688778248) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007157) (lf 93464394432554) (lf 2007157) (lf 2007157)) (lf 3277173)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 1826959) (lf 105565599039546) (lf 1826959) (lf 1826959)) (node (lf 99740291179273090748661770) (lf 9002677715489687502856) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986798679) (lf 9002956961756329164850) (lf 7986798679) (lf 7986798679))) (node (node (lf 13624254603) (lf 14362632278) (lf 13624254603) (lf 13624254603)) (node (lf 11745452199) (lf 105012487749640) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 891789696731217932) (lf 14698602707) (lf 14698602707)) (lf 1153060609204256988)) (node (node (lf 12013723795) (lf 7084387477402337886232) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796967) (lf 122609103093796) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826911) (lf 8707691946493453205524) (lf 1826911) (lf 1826911)) (lf 3326229)) (node (node (lf 828750302635278484) (lf 1116998268757737512) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1126004372998078618) (lf 1004413780866187334) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139104396091627) (lf 1098993765584617508) (lf 139104396091627) (lf 139104396091627)) (lf 3260753))) (node (node (node (lf 9463472261) (lf 864780748853870616) (lf 9463472261) (lf 9463472261)) (node (lf 319523) (lf 136352327729216) (lf 319523) (lf 319523)) (node (lf 5167996941) (lf 6789167505832317108232) (lf 5167996941) (lf 5167996941)) (node (lf 13872496543863466033208) (lf 8707755016679445807160) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 9731940491) (lf 864770297587630096) (lf 9731940491) (lf 9731940491)) (node (lf 32439284424723) (lf 105012755988492) (lf 32439284424723) (lf 32439284424723)) (node (lf 1761367) (lf 9002812825677532119052) (lf 1761367) (lf 1761367)) (lf 2023663)) (node (node (lf 10268876947) (lf 131951596797976) (lf 10268876947) (lf 10268876947)) (node (lf 1515577) (lf 860288695038050342) (lf 1515577) (lf 1515577)) (node (lf 1990819) (lf 9002920916466635718676) (lf 1990819) (lf 1990819)) (lf 3162407)) (node (node (lf 14698111115) (lf 7084387489496965791790) (lf 14698111115) (lf 14698111115)) (node (lf 516155) (lf 1062972121162809418) (lf 516155) (lf 516155)) (node (lf 16175194343) (lf 9002812839971183280166) (lf 16175194343) (lf 16175194343)) (lf 3473755))) (node (node (node (lf 11208351879) (lf 1335336) (lf 11208351879) (lf 11208351879)) (node (lf 56628540203047) (lf 131955086458956) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 9002839845076273135624) (lf 1695823) (lf 1695823)) (node (lf 16980598971) (lf 111056580591676) (lf 16980598971) (lf 16980598971))) (node (node (lf 5301739535) (lf 9664266256) (lf 5301739535) (lf 5301739535)) (node (lf 1482805) (lf 1098955282677751820) (lf 1482805) (lf 1482805)) (node (lf 12691900403601495359512) (lf 8707809035685718540300) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 17249018097)) (node (node (lf 3691192343) (lf 7084387479601361141788) (lf 3691192343) (lf 3691192343)) (node (lf 66524279119897) (lf 105014769680426) (lf 66524279119897) (lf 66524279119897)) (node (lf 16577781927) (lf 93462515236900) (lf 16577781927) (lf 16577781927)) (lf 3326259)) (node (node (lf 85837127663781805736230924) (lf 7527136372163099492404) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 581699) (lf 134153237332056) (lf 581699) (lf 581699)) (node (lf 7852679219) (lf 990883183661350950) (lf 7852679219) (lf 7852679219)) (lf 3178861))) (node (node (node (lf 79791760605869319544422404) (lf 864793393975787578) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10994736874783047434250) (lf 138554572243056) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7583932489) (lf 990866690986934280) (lf 7583932489) (lf 7583932489)) (node (lf 68726792364093) (lf 9003002008747719229510) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 9731956877) (lf 864774695634141208) (lf 9731956877) (lf 9731956877)) (node (lf 64325255864341) (lf 1062954525352886292) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725718605853) (lf 9002758786880050085908) (lf 68725718605853) (lf 68725718605853)) (lf 3227913)) (node (node (lf 7896026202252887867526) (lf 138548935098396) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1116998273120780468) (lf 1004418177973239864) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15906726091) (lf 108856349261860) (lf 15906726091) (lf 15906726091)) (lf 3547567)) (node (node (lf 188431) (lf 138550545711156) (lf 188431) (lf 188431)) (node (lf 127007486173319) (lf 7453115184498247565320) (lf 127007486173319) (lf 127007486173319)) (node (lf 112434676557187077582389300) (lf 828760191998033970) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3375481)))) (node (node (node (node (lf 1335431) (lf 89619861667856) (lf 1335431) (lf 1335431)) (node (lf 2214830097) (lf 112162668904506) (lf 2214830097) (lf 2214830097)) (node (lf 113813212455051) (lf 828737101985251336) (lf 113813212455051) (lf 113813212455051)) (node (lf 16712130791) (lf 9003001997752602951730) (lf 16712130791) (lf 16712130791))) (node (node (lf 13624369291) (lf 16107462768) (lf 13624369291) (lf 13624369291)) (node (lf 1581231) (lf 1004413776705437704) (lf 1581231) (lf 1581231)) (node (lf 133605361377491) (lf 6272640659568023879692) (lf 133605361377491) (lf 133605361377491)) (lf 1007727)) (node (node (lf 14161436819) (lf 7527136356769936703512) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 14965997604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827035) (lf 945837291111677972) (lf 1827035) (lf 1827035)) (lf 3490077)) (node (node (lf 1269787) (lf 136347495497768) (lf 1269787) (lf 1269787)) (node (lf 35738222026781) (lf 1004423676470984774) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906726093) (lf 1098999263142838308) (lf 15906726093) (lf 15906726093)) (lf 3227987))) (node (node (node (lf 1155205) (lf 89620666974236) (lf 1155205) (lf 1155205)) (node (lf 1400995) (lf 13690830920) (lf 1400995) (lf 1400995)) (node (lf 6241755149) (lf 8707628889501600137224) (lf 6241755149) (lf 6241755149)) (node (lf 16712130745) (lf 8707773031077955321912) (lf 16712130745) (lf 16712130745))) (node (node (lf 13758472331) (lf 95667175669776) (lf 13758472331) (lf 13758472331)) (node (lf 92487031319405306755432466) (lf 909832137485139980) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804116066455) (lf 828739303156154380) (lf 135804116066455) (lf 135804116066455)) (lf 1958079)) (node (node (lf 86321931657349) (lf 864776894657396764) (lf 86321931657349) (lf 86321931657349)) (node (lf 66524279136309) (lf 909832139229970470) (lf 66524279136309) (lf 66524279136309)) (node (lf 7852564517) (lf 1062930883168370708) (lf 7852564517) (lf 7852564517)) (lf 3244331)) (node (node (lf 15944730714125) (lf 6863008549512073887796) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564859) (lf 115461539430482) (lf 1564859) (lf 1564859)) (node (lf 16040911023) (lf 8117396146029278461990) (lf 16040911023) (lf 16040911023)) (lf 3244381))) (node (node (node (lf 13356032135) (lf 11678277678) (lf 13356032135) (lf 13356032135)) (node (lf 1035923583015338118) (lf 119860592590926) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131405532717199) (lf 74772696760328) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846250171) (lf 115454627168316) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731956875) (lf 117657408552976) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864371) (lf 860278798225293332) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608357357961242) (lf 801722100888141844) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3187075)) (node (node (lf 3691175943) (lf 864776895194464284) (lf 3691175943) (lf 3691175943)) (node (lf 66524279021593) (lf 1004403883919212594) (lf 66524279021593) (lf 66524279021593)) (node (lf 16644964582) (lf 97860561813540) (lf 16644964582) (lf 16644964582)) (lf 3522871)) (node (node (lf 88521223348365) (lf 963869282075738164) (lf 88521223348365) (lf 88521223348365)) (node (lf 1671300) (lf 1062972122370768988) (lf 1671300) (lf 1671300)) (node (lf 16443662547) (lf 9003074048749571244070) (lf 16443662547) (lf 16443662547)) (lf 3342701))) (node (node (node (lf 684626317392527492) (lf 1135009371618508858) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15772115115) (lf 860264503768612872) (lf 15772115115) (lf 15772115115)) (node (lf 1513271052682756168) (lf 9003074032256896827400) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 114852675792889672121417788) (lf 9002956974950468698186) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10805715081) (lf 1116976278524985368) (lf 10805715081) (lf 10805715081)) (node (lf 64324987297813) (lf 1099000914557960212) (lf 64324987297813) (lf 64324987297813)) (node (lf 1567320846287601692) (lf 6789203541226405904404) (lf 1567320846287601692) (lf 1567320846287601692)) (lf 3244301)) (node (node (lf 48932092846101) (lf 12080021544) (lf 48932092846101) (lf 48932092846101)) (node (lf 33539064487979) (lf 108864469516348) (lf 33539064487979) (lf 33539064487979)) (node (lf 16846250187) (lf 134148203708452) (lf 16846250187) (lf 16846250187)) (lf 3260743)) (node (node (lf 1319063) (lf 7527136373262611120182) (lf 1319063) (lf 1319063)) (node (lf 126458200121478) (lf 8707493781512778776584) (lf 126458200121478) (lf 126458200121478)) (node (lf 16712114419) (lf 9002839868166017318962) (lf 16712114419) (lf 16712114419)) (lf 3539321))))) (node (node (node (node (node (lf 155653) (lf 3441021) (lf 155653) (lf 155653)) (node (lf 1269903) (lf 1116992771199664182) (lf 1269903) (lf 1269903)) (node (lf 5973286921) (lf 6789068426640514777096) (lf 5973286921) (lf 5973286921)) (node (lf 16712114357) (lf 7453376416366379712562) (lf 16712114357) (lf 16712114357))) (node (node (lf 1138699) (lf 1080969474624847936) (lf 1138699) (lf 1138699)) (node (lf 15839084684) (lf 1004384089891045384) (lf 15839084684) (lf 15839084684)) (node (lf 50033618214931) (lf 7305577262904345001996) (lf 50033618214931) (lf 50033618214931)) (node (lf 141304224719069) (lf 1062964968028831826) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5570256915) (lf 98966247473176) (lf 5570256915) (lf 5570256915)) (node (lf 101167217918100) (lf 122607492284452) (lf 101167217918100) (lf 101167217918100)) (node (lf 121510733389981) (lf 9002812830075578630164) (lf 121510733389981) (lf 121510733389981)) (lf 3457297)) (node (node (lf 101715094462601) (lf 1116992771199516712) (lf 101715094462601) (lf 101715094462601)) (node (lf 94905178124558541550600218) (lf 12818513980) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68727060930637) (lf 1062958370958917668) (lf 68727060930637) (lf 68727060930637)) (lf 3244363))) (node (node (node (lf 1089541) (lf 963859940119330832) (lf 1089541) (lf 1089541)) (node (lf 10805813401) (lf 1135012667535720512) (lf 10805813401) (lf 10805813401)) (node (lf 981897982156300426) (lf 990866690986508296) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16577781975) (lf 101160975827000) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944059559941) (lf 83572547584016) (lf 15944059559941) (lf 15944059559941)) (node (lf 1974465) (lf 122604674023432) (lf 1974465) (lf 1974465)) (node (lf 1728661) (lf 7748380185467472363532) (lf 1728661) (lf 1728661)) (lf 2105583)) (node (node (lf 29139004465157) (lf 10201137176) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107859607) (lf 134153237332004) (lf 101717107859607) (lf 101717107859607)) (node (lf 942187) (lf 7453376399873705295892) (lf 942187) (lf 942187)) (lf 3522847)) (node (node (lf 10537361555) (lf 13825065000) (lf 10537361555) (lf 10537361555)) (node (lf 35738221977629) (lf 945866985240674378) (lf 35738221977629) (lf 35738221977629)) (node (lf 1135039063399416012) (lf 8117333095634495160358) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3424599))) (node (node (node (lf 4764852231) (lf 10940022812) (lf 4764852231) (lf 4764852231)) (node (lf 10773348927599102173218) (lf 14630469704) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 13758980237) (lf 828737102253850632) (lf 13758980237) (lf 13758980237)) (node (lf 2056315) (lf 1062950674377670712) (lf 2056315) (lf 2056315))) (node (node (lf 10537246853) (lf 7084387473004291375120) (lf 10537246853) (lf 10537246853)) (node (lf 102816619585683) (lf 76972190007308) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798001593970114710) (lf 909804095509331980) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8658067521)) (node (node (lf 12147957909) (lf 6862999529118679597084) (lf 12147957909) (lf 12147957909)) (node (lf 66524279136297) (lf 990896932522786854) (lf 66524279136297) (lf 66524279136297)) (node (lf 1958119) (lf 891803990382395428) (lf 1958119) (lf 1958119)) (lf 3440943)) (node (node (lf 51131384569877) (lf 8855256909476329340980) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705601592) (lf 1062972121699680338) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16175194349) (lf 990883183661121574) (lf 16175194349) (lf 16175194349)) (lf 3514795))) (node (node (node (lf 22541666230281) (lf 12080930868) (lf 22541666230281) (lf 22541666230281)) (node (lf 31338833174537) (lf 131955757547606) (lf 31338833174537) (lf 31338833174537)) (node (lf 8781650092016033906830) (lf 891787498916200456) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727732019261) (lf 1099008059235991612) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 11745222791) (lf 6715317487938654404632) (lf 11745222791) (lf 11745222791)) (node (lf 64324987412517) (lf 909832138022010900) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956933029675210) (lf 945837291111481364) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3285391)) (node (node (lf 12282175639) (lf 1134992876326420508) (lf 12282175639) (lf 12282175639)) (node (lf 136902151184567) (lf 1004423675128807474) (lf 136902151184567) (lf 136902151184567)) (node (lf 7315742795) (lf 1098976173398310948) (lf 7315742795) (lf 7315742795)) (lf 3350935)) (node (node (lf 990879889489084564) (lf 8043708256622689763380) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 56630687883271) (lf 1099008066416705644) (lf 56630687883271) (lf 56630687883271)) (node (lf 16846315699) (lf 7453313361573549899818) (lf 16846315699) (lf 16846315699)) (lf 3539313)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1564823) (lf 131953610063926) (lf 1564823) (lf 1564823)) (node (lf 58829979623499) (lf 666607517547266056) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147479) (lf 909824987169898546) (lf 8121147479) (lf 8121147479))) (node (node (lf 5033517067) (lf 1117004868713644108) (lf 5033517067) (lf 5033517067)) (node (lf 11142328850567594852390) (lf 1004393985495842824) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12470512451469747699730) (lf 9002677717688710758412) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1153060609606975708) (lf 9003074078436385194076) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10403094675) (lf 7527091320773662916632) (lf 10403094675) (lf 10403094675)) (node (lf 134152566751380) (lf 108864469516324) (lf 134152566751380) (lf 134152566751380)) (node (lf 16980353181) (lf 7748461254658811691028) (lf 16980353181) (lf 16980353181)) (lf 3227925)) (node (node (lf 101715631349897) (lf 105557948629032) (lf 101715631349897) (lf 101715631349897)) (node (lf 138001260044443) (lf 134153237332028) (lf 138001260044443) (lf 138001260044443)) (node (lf 13429788193594314408012) (lf 1098989367538040868) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3178833))) (node (node (node (lf 1409392645) (lf 1116982327450206224) (lf 1409392645) (lf 1409392645)) (node (lf 12953329817) (lf 117660629778496) (lf 12953329817) (lf 12953329817)) (node (lf 1679437) (lf 747672310840082440) (lf 1679437) (lf 1679437)) (node (lf 66528305946681) (lf 7748524324844804292664) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 9887797112474236461066) (lf 85771570872336) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1466419) (lf 1099000913752653832) (lf 1466419) (lf 1466419)) (node (lf 16443482261) (lf 801717703512834060) (lf 16443482261) (lf 16443482261)) (lf 2056431)) (node (node (lf 10182836931263069331460) (lf 113259898847256) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9076653869361651925142) (lf 860285396503117862) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892515) (lf 7748542319452104507412) (lf 1892515) (lf 1892515)) (lf 3260709)) (node (node (lf 12550627475) (lf 16107044904) (lf 12550627475) (lf 12550627475)) (node (lf 11658900736126696767540) (lf 122609103208522) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 7449927727) (lf 7453286337776762372134) (lf 7449927727) (lf 7449927727)) (lf 3277145))) (node (node (node (lf 10134560903) (lf 105564055535656) (lf 10134560903) (lf 10134560903)) (node (lf 1368103) (lf 113263388508236) (lf 1368103) (lf 1368103)) (node (lf 14832738445) (lf 828737104132898824) (lf 14832738445) (lf 14832738445)) (node (lf 16980599027) (lf 9003074058645175894072) (lf 16980599027) (lf 16980599027))) (node (node (lf 7526974222789667537028) (lf 9298023783451228373008) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8929043885775664726162) (lf 1062954524816015372) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526426767385) (lf 8707754992490189996044) (lf 66526426767385) (lf 66526426767385)) (lf 17249050873)) (node (node (lf 12147925125) (lf 9297969746852769595420) (lf 12147925125) (lf 12147925125)) (node (lf 66524816023605) (lf 1098983323579875366) (lf 66524816023605) (lf 66524816023605)) (node (lf 16040911047) (lf 990883183660941348) (lf 16040911047) (lf 16040911047)) (lf 3162419)) (node (node (lf 85837127663781805736280084) (lf 102266661453876) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953526433) (lf 122610311200856) (lf 12953526433) (lf 12953526433)) (node (lf 2105585) (lf 8117477210822571278374) (lf 2105585) (lf 2105585)) (lf 3309923))) (node (node (node (lf 79790579942186610048679940) (lf 981884785264377910) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 136354072559706) (lf 1400875) (lf 1400875)) (node (lf 7583948873) (lf 909801897425715208) (lf 7583948873) (lf 7583948873)) (node (lf 68727329366109) (lf 9002956972751445442630) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1187857) (lf 9297861658262689251352) (lf 1187857) (lf 1187857)) (node (lf 64325524332597) (lf 81370236518420) (lf 64325524332597) (lf 64325524332597)) (node (lf 9224371956382669815962) (lf 747678906030800916) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3457287)) (node (node (lf 12282159239) (lf 119857237147676) (lf 12282159239) (lf 12282159239)) (node (lf 136901614280857) (lf 1098976173398679602) (lf 136901614280857) (lf 136901614280857)) (node (lf 7181262891) (lf 101160975794212) (lf 7181262891) (lf 7181262891)) (lf 3473729)) (node (node (lf 270363) (lf 119858847760436) (lf 270363) (lf 270363)) (node (lf 98531217821732469624815622) (lf 6789032397843495747592) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68727329415221) (lf 1062942977796046890) (lf 68727329415221) (lf 68727329415221)) (lf 3309941)))) (node (node (node (node (lf 1335429) (lf 1335363) (lf 1335429) (lf 1335429)) (node (lf 8191210140627507527822) (lf 9298023806540972556346) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291233316286277107722) (lf 747672307484622856) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7986798647) (lf 990889780731117618) (lf 7986798647) (lf 7986798647))) (node (node (lf 11476787339) (lf 1080981569252753494) (lf 11476787339) (lf 11476787339)) (node (lf 16040452267) (lf 891787499385962504) (lf 16040452267) (lf 16040452267)) (node (lf 16309215443) (lf 945832893064970252) (lf 16309215443) (lf 16309215443)) (lf 1056887)) (node (node (lf 14161207443) (lf 102264782405656) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508531) (lf 115461539381284) (lf 65424767508531) (lf 65424767508531)) (node (lf 778331) (lf 9002839851673342902292) (lf 778331) (lf 778331)) (lf 3424537)) (node (node (lf 828746454143238280) (lf 1135012667535654952) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1126004372998013082) (lf 1004418178912763974) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 132507057873101) (lf 120952453791780) (lf 132507057873101) (lf 132507057873101)) (lf 3293521))) (node (node (node (lf 10000343173) (lf 10939990040) (lf 10000343173) (lf 10000343173)) (node (lf 352291) (lf 138551351017536) (lf 352291) (lf 352291)) (node (lf 59929625469003) (lf 765686707470549000) (lf 59929625469003) (lf 59929625469003)) (node (lf 13872528070710259286072) (lf 9002902921859335503928) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 112709673787531) (lf 79169669365776) (lf 112709673787531) (lf 112709673787531)) (node (lf 63225878470707) (lf 860278797688422412) (lf 63225878470707) (lf 63225878470707)) (node (lf 48934106587207) (lf 828739301277106188) (lf 48934106587207) (lf 48934106587207)) (lf 2023647)) (node (node (lf 99516339626131) (lf 136349643374616) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558581) (lf 1004403883113906214) (lf 35737953558581) (lf 35737953558581)) (node (lf 133056612319394) (lf 8707809040083765051412) (lf 133056612319394) (lf 133056612319394)) (lf 3424553)) (node (node (lf 14698373275) (lf 11677532206) (lf 14698373275) (lf 14698373275)) (node (lf 516151) (lf 1098989372571549770) (lf 516151) (lf 516151)) (node (lf 16175194319) (lf 828753594928267302) (lf 16175194319) (lf 16175194319)) (lf 3490139))) (node (node (node (lf 13355835527) (lf 131952334995496) (lf 13355835527) (lf 13355835527)) (node (lf 56628003266567) (lf 136353133035596) (lf 56628003266567) (lf 56628003266567)) (node (lf 5302214727) (lf 891787497708158984) (lf 5302214727) (lf 5302214727)) (node (lf 16846315739) (lf 990902974870536252) (lf 16846315739) (lf 16846315739))) (node (node (lf 3154239499) (lf 1134986279256653840) (lf 3154239499) (lf 3154239499)) (node (lf 33538930286643) (lf 1099000914021089292) (lf 33538930286643) (lf 33538930286643)) (node (lf 1794139) (lf 990868890010189836) (lf 1794139) (lf 1794139)) (lf 17249018049)) (node (node (lf 5838675991) (lf 837755297430192156) (lf 5838675991) (lf 5838675991)) (node (lf 35737953443865) (lf 122606955724842) (lf 35737953443865) (lf 35737953443865)) (node (lf 15503777959) (lf 891806189405683748) (lf 15503777959) (lf 15503777959)) (lf 3359031)) (node (node (lf 86322065875085) (lf 105565196386356) (lf 86322065875085) (lf 86322065875085)) (node (lf 614467) (lf 134148203995224) (lf 614467) (lf 614467)) (node (lf 7718199347) (lf 1098969576328855590) (lf 7718199347) (lf 7718199347)) (lf 3244397))) (node (node (node (lf 84122371432583) (lf 918836589504331834) (lf 84122371432583) (lf 84122371432583)) (node (lf 10994736881380117200906) (lf 138555109113976) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5167980561) (lf 1062924286098604040) (lf 5167980561) (lf 5167980561)) (node (lf 114852675792889672658419804) (lf 9003074066341757288518) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 9731956873) (lf 83567715876888) (lf 9731956873) (lf 9731956873)) (node (lf 33538661720085) (lf 1062972117538930708) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725718491165) (lf 6789167512429386874900) (lf 68725718491165) (lf 68725718491165)) (lf 3293449)) (node (node (lf 1253401) (lf 819754091852234792) (lf 1253401) (lf 1253401)) (node (lf 1116998273120780440) (lf 105015709204536) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15906726059) (lf 5906071588) (lf 15906726059) (lf 15906726059)) (lf 3162439)) (node (node (lf 778263) (lf 7084387493895012302902) (lf 778263) (lf 778263)) (node (lf 126458200178887) (lf 7748263089678137262088) (lf 126458200178887) (lf 126458200178887)) (node (lf 13724918087124272316468) (lf 7305739413381651562546) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3424633)))) (node (node (node (node (lf 1204363) (lf 810737552788455440) (lf 1204363) (lf 1204363)) (node (lf 4362346525) (lf 119859250413626) (lf 4362346525) (lf 4362346525)) (node (lf 129207314784459) (lf 74770817515528) (lf 129207314784459) (lf 129207314784459)) (node (lf 16712130775) (lf 9003074055346641010738) (lf 16712130775) (lf 16712130775))) (node (node (lf 13624500363) (lf 16644333688) (lf 13624500363) (lf 13624500363)) (node (lf 1433745) (lf 945860934235734024) (lf 1433745) (lf 1433745)) (node (lf 1089990970954113170) (lf 6567788564747913576460) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 974943)) (node (node (lf 7748434236364146507923) (lf 105563317338136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 120959097602084) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827031) (lf 81369766526996) (lf 1827031) (lf 1827031)) (lf 3522845)) (node (node (lf 3959660571) (lf 138546787188776) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311931) (lf 1062958376529264710) (lf 68723839311931) (lf 68723839311931)) (node (lf 139104396091597) (lf 1099008059235991588) (lf 139104396091597) (lf 139104396091597)) (lf 3277139))) (node (node (node (lf 1220741) (lf 819744752848519196) (lf 1220741) (lf 1220741)) (node (lf 1466531) (lf 963883575726948424) (lf 1466531) (lf 1466531)) (node (lf 7315496973) (lf 801715504489578504) (lf 7315496973) (lf 7315496973)) (node (lf 17249018101) (lf 9002920936257845018680) (lf 17249018101) (lf 17249018101))) (node (node (lf 9731940485) (lf 810727102596153360) (lf 9731940485) (lf 9731940485)) (node (lf 102816619602099) (lf 1004413776973873164) (lf 102816619602099) (lf 102816619602099)) (node (lf 1108007568553951430) (lf 8117396131735627300876) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9445859000902036996286)) (node (node (lf 99516339658901) (lf 85766739132444) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737953558569) (lf 945860936248999974) (lf 35737953558569) (lf 35737953558569)) (node (lf 1892455) (lf 1098959680724205588) (lf 1892455) (lf 1892455)) (lf 3260715)) (node (node (lf 18143888187405) (lf 7084369478396991160372) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564855) (lf 115455096979538) (lf 1564855) (lf 1564855)) (node (lf 16040714415) (lf 8707691956389057855526) (lf 16040714415) (lf 16040714415)) (lf 3277149))) (node (node (node (lf 7305658333200028598407) (lf 819754099167117364) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035927981061849222) (lf 131955220676686) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1071978770998051014) (lf 990866690986704904) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846119099) (lf 1098993765584617532) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731956871) (lf 119856431841296) (lf 9731956871) (lf 9731956871)) (node (lf 33538661834789) (lf 1004400583371014164) (lf 33538661834789) (lf 33538661834789)) (node (lf 104576584825608357357895706) (lf 828743699055018004) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3219847)) (node (node (lf 5838659591) (lf 105563585773596) (lf 5838659591) (lf 5838659591)) (node (lf 106115288719541) (lf 1004411580500721714) (lf 106115288719541) (lf 106115288719541)) (node (lf 1966310) (lf 891810587452260388) (lf 1966310) (lf 1966310)) (lf 3359035)) (node (node (lf 121506840682645) (lf 12080185396) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630279) (lf 1098999263142862940) (lf 1630279) (lf 1630279)) (node (lf 16443662515) (lf 6789203553321033809962) (lf 16443662515) (lf 16443662515)) (lf 3285391))) (node (node (node (lf 79174032212100) (lf 918839888039215168) (lf 79174032212100) (lf 79174032212100)) (node (lf 8633913991695749628042) (lf 630578720997998600) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513252360850833424) (lf 666609713080860684) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 139105067245805) (lf 1062960569982320714) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 720655664502898824) (lf 6715425574329711493144) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101716973740181) (lf 105014500835364) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832853197) (lf 801722101559345172) (lf 14832853197) (lf 14832853197)) (lf 3260685)) (node (node (lf 48932092846089) (lf 1135006070465789992) (lf 48932092846089) (lf 48932092846089)) (node (lf 33539064422427) (lf 122608834625596) (lf 33539064422427) (lf 33539064422427)) (node (lf 16846250155) (lf 909835981346619428) (lf 16846250155) (lf 16846250155)) (lf 3293511)) (node (node (lf 1319055) (lf 105565330604086) (lf 1319055) (lf 1319055)) (node (lf 1035945575865442438) (lf 9002641686692668473352) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16980549875) (lf 891810587452342322) (lf 16980549875) (lf 16980549875)) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 3506557) (lf 286725) (lf 286725)) (node (lf 1564827) (lf 112162400469046) (lf 1564827) (lf 1564827)) (node (lf 1477229061188665352) (lf 666607515668217864) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 16980549813) (lf 7748524321546269409330) (lf 16980549813) (lf 16980549813))) (node (node (lf 2885787659) (lf 1135012670153392192) (lf 2885787659) (lf 2885787659)) (node (lf 1433647) (lf 105012487553032) (lf 1433647) (lf 1433647)) (node (lf 63227757748243) (lf 7453151215494289850380) (lf 63227757748243) (lf 63227757748243)) (node (lf 141304224653533) (lf 9003074072938827055186) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5570453523) (lf 9297969744653746339864) (lf 5570453523) (lf 5570453523)) (node (lf 134152768102578) (lf 122607894986788) (lf 134152768102578) (lf 134152768102578)) (node (lf 139103053766813) (lf 828743699323617300) (lf 139103053766813) (lf 139103053766813)) (lf 3490065)) (node (node (lf 88520954912905) (lf 864793387331960872) (lf 88520954912905) (lf 88520954912905)) (node (lf 102816351084699) (lf 14965997628) (lf 102816351084699) (lf 102816351084699)) (node (lf 110016824881924623630630988) (lf 1098987168514752548) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3260747))) (node (node (node (lf 872488965) (lf 981874338628845584) (lf 872488965) (lf 872488965)) (node (lf 10805813393) (lf 112163071557696) (lf 10805813393) (lf 10805813393)) (node (lf 1053955576194228362) (lf 1062924286098178056) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16577781943) (lf 990893079265771576) (lf 16577781943) (lf 16577781943))) (node (node (lf 42333143965709) (lf 702640709391581200) (lf 42333143965709) (lf 42333143965709)) (node (lf 1974417) (lf 1004423672310235144) (lf 1974417) (lf 1974417)) (node (lf 16443400341) (lf 8117315066942334484492) (lf 16443400341) (lf 16443400341)) (lf 2105567)) (node (node (lf 10182836931263069331474) (lf 1116976278525247512) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 135802102669479) (lf 134148203995172) (lf 135802102669479) (lf 135802102669479)) (node (lf 106994141370981130044981282) (lf 7748524305053594992660) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178789)) (node (node (lf 10537361547) (lf 981902372551442472) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311925) (lf 1004418179181199434) (lf 68723839311925) (lf 68723839311925)) (node (lf 7584211023) (lf 8707628905994274553894) (lf 7584211023) (lf 7584211023)) (lf 3539287))) (node (node (node (lf 4765048839) (lf 1134996726765027356) (lf 4765048839) (lf 4765048839)) (node (lf 10773348921001831055364) (lf 16107044936) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 130306960629963) (lf 7305739390291907379208) (lf 130306960629963) (lf 130306960629963)) (node (lf 8389615707) (lf 1098979471933505592) (lf 8389615707) (lf 8389615707))) (node (node (lf 112710479093893) (lf 9297996761853464100880) (lf 112710479093893) (lf 112710479093893)) (node (lf 133603213631667) (lf 122604942458892) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526426882121) (lf 945832893065166860) (lf 66526426882121) (lf 66526426882121)) (lf 8658034801)) (node (node (lf 99516339626117) (lf 7084360458003596869660) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524279136281) (lf 1004423674323501094) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023655) (lf 909818389160312868) (lf 2023655) (lf 2023655)) (lf 3457327)) (node (node (lf 51131384569869) (lf 9297978767246163886132) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268288241696) (lf 1098993765584724050) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1974511) (lf 1062940778772791334) (lf 1974511) (lf 1974511)) (lf 3162467))) (node (node (node (lf 40133852274697) (lf 1080962877555081268) (lf 40133852274697) (lf 40133852274697)) (node (lf 31338833158153) (lf 136353804124246) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302231113) (lf 8117459179931387346952) (lf 5302231113) (lf 5302231113)) (node (lf 70926889558125) (lf 8707773038774536716358) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 13892706439) (lf 6862891440528599253016) (lf 13892706439) (lf 13892706439)) (node (lf 64324987412501) (lf 945860935041040404) (lf 64324987412501) (lf 64324987412501)) (node (lf 8191345281055680184474) (lf 81369766330388) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3293443)) (node (node (lf 14429659287) (lf 112160655638556) (lf 14429659287) (lf 14429659287)) (node (lf 136901614297241) (lf 1062954527366152242) (lf 136901614297241) (lf 136901614297241)) (node (lf 7315742763) (lf 101159096746020) (lf 7315742763) (lf 7315742763)) (lf 3375425)) (node (node (lf 990879889489084556) (lf 113261777895476) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98531217821735768226848834) (lf 5460866824533992112136) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16309182643) (lf 7748461266753439596586) (lf 16309182643) (lf 16309182643)) (lf 3178869)))) (node (node (node (node (lf 1106053) (lf 3473791) (lf 1106053) (lf 1106053)) (node (lf 1826967) (lf 136351656640566) (lf 1826967) (lf 1826967)) (node (lf 99740291233317385855918146) (lf 8117233999950018412552) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8121147447) (lf 9002920932959310135346) (lf 8121147447) (lf 8121147447))) (node (node (lf 9597722763) (lf 13825761358) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594852366) (lf 1004400582565707784) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470512453668770955282) (lf 747674506507878412) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 1153060609606910172)) (node (node (lf 12013707411) (lf 100065759117336) (lf 12013707411) (lf 12013707411)) (node (lf 134152768102548) (lf 122608834625572) (lf 134152768102548) (lf 134152768102548)) (node (lf 139103053652125) (lf 828743701202665492) (lf 139103053652125) (lf 139103053652125)) (lf 3277077)) (node (node (lf 6789122479188201341064) (lf 918839882200645672) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 855786745484361882) (lf 134148203995196) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 13429788191944845590604) (lf 115454627168292) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3211601))) (node (node (node (lf 2483134469) (lf 89620398538776) (lf 2483134469) (lf 2483134469)) (node (lf 1335331) (lf 119859653066816) (lf 1335331) (lf 1335331)) (node (lf 6241755211) (lf 8707610875103090622472) (lf 6241755211) (lf 6241755211)) (node (lf 13872528070710259515448) (lf 891813887195267128) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9887797112474035109892) (lf 9297861653864642740240) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 32439284441139) (lf 860268902083624972) (lf 32439284441139) (lf 32439284441139)) (node (lf 2007189) (lf 7305712370893166362636) (lf 2007189) (lf 2007189)) (lf 2056415)) (node (node (lf 86321931657363) (lf 117657945423896) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651826838) (lf 801731999512805414) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990891) (lf 909808494495481876) (lf 1990891) (lf 1990891)) (lf 3309861)) (node (node (lf 14698111123) (lf 16643981352) (lf 14698111123) (lf 14698111123)) (node (lf 1564735) (lf 1004423676739420234) (lf 1564735) (lf 1564735)) (node (lf 7449731119) (lf 8117369124431514189862) (lf 7449731119) (lf 7449731119)) (lf 3359067))) (node (node (node (lf 11208302727) (lf 112161125400616) (lf 11208302727) (lf 11208302727)) (node (lf 30239724216359) (lf 117661435084876) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906480269) (lf 8117396129536604045320) (lf 15906480269) (lf 15906480269)) (node (lf 16980599019) (lf 108857557303356) (lf 16980599019) (lf 16980599019))) (node (node (lf 1140973575) (lf 918813493921644560) (lf 1140973575) (lf 1140973575)) (node (lf 8929061900174174208146) (lf 1062972117002059788) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1549304248486510664) (lf 909804096448970764) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 17249050865)) (node (node (lf 6641530511650192507012) (lf 6863008536317934354460) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339638497305) (lf 1098969576328912934) (lf 31339638497305) (lf 31339638497305)) (node (lf 16040911015) (lf 1062940778772611108) (lf 16040911015) (lf 16040911015)) (lf 3227955)) (node (node (lf 85837127663781805736280076) (lf 9297996781644673400884) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17248559289) (lf 129755190755416) (lf 17248559289) (lf 17248559289)) (node (lf 1990771) (lf 8707773021182350671910) (lf 1990771) (lf 1990771)) (lf 3342691))) (node (node (node (lf 79791760533807327459983364) (lf 12215148598) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 32438747488267) (lf 138553095848026) (lf 32438747488267) (lf 32438747488267)) (node (lf 5302198289) (lf 9002920909869565952008) (lf 5302198289) (lf 5302198289)) (node (lf 68727329366077) (lf 1062958370959065158) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1140957193) (lf 810731499300388888) (lf 1140957193) (lf 1140957193)) (node (lf 31339638464533) (lf 122605479329812) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810525) (lf 8117315071340380995604) (lf 1810525) (lf 1810525)) (lf 3178761)) (node (node (lf 14429642887) (lf 131951865233436) (lf 14429642887) (lf 14429642887)) (node (lf 136902151184537) (lf 1099000916571226162) (lf 136902151184537) (lf 136902151184537)) (node (lf 16040960235) (lf 1062950674377408548) (lf 16040960235) (lf 16040960235)) (lf 3506497)) (node (node (lf 270359) (lf 131953475846196) (lf 270359) (lf 270359)) (node (lf 127008023109831) (lf 630578718649188360) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727597867061) (lf 9002920928561263624234) (lf 68727597867061) (lf 68727597867061)) (lf 3342709)))) (node (node (node (node (lf 1138823) (lf 734170311808974864) (lf 1138823) (lf 1138823)) (node (lf 1318945) (lf 12482838586) (lf 1318945) (lf 1318945)) (node (lf 120410416455883) (lf 765686706262540296) (lf 120410416455883) (lf 120410416455883)) (node (lf 7986667575) (lf 1062947375842787378) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624270987) (lf 14631067738) (lf 13624270987) (lf 13624270987)) (node (lf 16040452263) (lf 1004411577682149384) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 76971719819276) (lf 14430134419) (lf 14430134419)) (lf 1056879)) (node (node (lf 12013756563) (lf 9297996766251510611992) (lf 12013756563) (lf 12013756563)) (node (lf 93694038668630720082395158) (lf 122609640030244) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778327) (lf 891794094777925652) (lf 778327) (lf 778327)) (lf 3490073)) (node (node (lf 828750302635278472) (lf 113254932742184) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9224227823600260169882) (lf 108858027212870) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139104127639757) (lf 129749620555812) (lf 139104127639757) (lf 139104127639757)) (lf 3342673))) (node (node (node (lf 1122437) (lf 1080953530968047640) (lf 1122437) (lf 1122437)) (node (lf 417827) (lf 9298276011418640646208) (lf 417827) (lf 417827)) (node (lf 59928551710733) (lf 7305676339897124077576) (lf 59928551710733) (lf 59928551710733)) (node (lf 13872528070710125068344) (lf 909828285704781880) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 10537246859) (lf 9664004112) (lf 10537246859) (lf 10537246859)) (node (lf 92487031319406406334308386) (lf 105012756185100) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 103367511432038939215052822) (lf 7305739392490930634764) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2023615)) (node (node (lf 10537312403) (lf 138548666662936) (lf 10537312403) (lf 10537312403)) (node (lf 31339772813353) (lf 105014501015590) (lf 31339772813353) (lf 31339772813353)) (node (lf 7852630117) (lf 9002956945263654748180) (lf 7852630117) (lf 7852630117)) (lf 3457321)) (node (node (lf 8043618171440365453450) (lf 112161863598126) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516143) (lf 1098989367538212938) (lf 516143) (lf 516143)) (node (lf 16040943823) (lf 7305739406784581795878) (lf 16040943823) (lf 16040943823)) (lf 3539291))) (node (node (node (lf 11208417415) (lf 136350381572136) (lf 11208417415) (lf 11208417415)) (node (lf 88859811120682653817520134) (lf 138552156323916) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405532717255) (lf 909801896486076424) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315707) (lf 1062960569982206012) (lf 16846315707) (lf 16846315707))) (node (node (lf 3154239495) (lf 112159850332176) (lf 3154239495) (lf 3154239495)) (node (lf 31339638579237) (lf 105013292859412) (lf 31339638579237) (lf 31339638579237)) (node (lf 51133398278219) (lf 1062926485121859596) (lf 51133398278219) (lf 51133398278219)) (lf 17248952513)) (node (node (lf 3691175955) (lf 102265050841116) (lf 3691175955) (lf 3691175955)) (node (lf 66524816023593) (lf 1004423674591936554) (lf 66524816023593) (lf 66524816023593)) (node (lf 16712081639) (lf 1098971775351734308) (lf 16712081639) (lf 16712081639)) (lf 3424567)) (node (node (lf 121506572230805) (lf 9298023803242437673012) (lf 121506572230805) (lf 121506572230805)) (node (lf 680003) (lf 134155384815704) (lf 680003) (lf 680003)) (node (lf 16577896691) (lf 8707854085975643488294) (lf 16577896691) (lf 16577896691)) (lf 3260781))) (node (node (node (lf 84122371432581) (lf 12483584058) (lf 84122371432581) (lf 84122371432581)) (node (lf 12550791339) (lf 105014501302310) (lf 12550791339) (lf 12550791339)) (node (lf 7583932433) (lf 1098953083654438920) (lf 7583932433) (lf 7583932433)) (node (lf 114852675792889672658419772) (lf 945866978328461386) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 9731940489) (lf 918817891967893528) (lf 9731940489) (lf 9731940489)) (node (lf 64325524299813) (lf 1098983322371915796) (lf 64325524299813) (lf 64325524299813)) (node (lf 1567320846287716428) (lf 765693304540315668) (lf 1567320846287716428) (lf 1567320846287716428)) (lf 3178765)) (node (node (lf 31337759285257) (lf 864790088797028392) (lf 31337759285257) (lf 31337759285257)) (node (lf 1116998273120764056) (lf 122607895248952) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 16040943819) (lf 120952453562404) (lf 16040943819) (lf 16040943819)) (lf 3211591)) (node (node (lf 86441664369572614215221262) (lf 102266795671606) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 117661570228358) (lf 630578720528236552) (lf 117661570228358) (lf 117661570228358)) (node (lf 13724936101522781798452) (lf 828760193877082162) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3449251)))) (node (node (node (node (lf 1335435) (lf 819744752043212816) (lf 1335435) (lf 1335435)) (node (lf 2214797329) (lf 138550948364346) (lf 2214797329) (lf 2214797329)) (node (lf 120410282221707) (lf 891787497707962376) (lf 120410282221707) (lf 120410282221707)) (node (lf 16712130743) (lf 891813885987225656) (lf 16712130743) (lf 16712130743))) (node (node (lf 7453250302387237781643) (lf 16912769148) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1974447) (lf 1004418174752014344) (lf 1974447) (lf 1974447)) (node (lf 1810643) (lf 6789149493632830849036) (lf 1810643) (lf 1810643)) (lf 115457138689183988937637950)) (node (node (lf 1220629) (lf 9150449835259330035736) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 122610311200804) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827023) (lf 990873288056471572) (lf 1827023) (lf 1827023)) (lf 3359007)) (node (node (lf 6107144219) (lf 13690830888) (lf 6107144219) (lf 6107144219)) (node (lf 33539064504349) (lf 1062972120894373958) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980517101) (lf 6567806593440074252326) (lf 16980517101) (lf 16980517101)) (lf 3293523))) (node (node (node (lf 1105927) (lf 837759151358033948) (lf 1105927) (lf 1105927)) (node (lf 29139809902597) (lf 13825065032) (lf 29139809902597) (lf 29139809902597)) (node (lf 59929625468941) (lf 801715506368626696) (lf 59929625468941) (lf 59929625468941)) (node (lf 16712114361) (lf 945857082723811384) (lf 16712114361) (lf 16712114361))) (node (node (lf 10537279629) (lf 98965710602256) (lf 10537279629) (lf 10537279629)) (node (lf 100617462112403) (lf 945860934504169484) (lf 100617462112403) (lf 100617462112403)) (node (lf 999917328870719638) (lf 8707691942095406694412) (lf 999917328870719638) (lf 999917328870719638)) (lf 2105473)) (node (node (lf 10537345173) (lf 1134992876326158364) (lf 10537345173) (lf 10537345173)) (node (lf 35737953558553) (lf 1004418176765280294) (lf 35737953558553) (lf 35737953558553)) (node (lf 7986798663) (lf 9003074038853966594068) (lf 7986798663) (lf 7986798663)) (lf 3309867)) (node (node (lf 33537319477261) (lf 7527091336166825705524) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564847) (lf 122609640079442) (lf 1564847) (lf 1564847)) (node (lf 8855513644349823500462) (lf 9002839861568947552294) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3293533))) (node (node (node (lf 1122313) (lf 837768497676632116) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 136353267253326) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 999912930287337614) (lf 1062924286098374664) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9298289549712696230074) (lf 129749620555836) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13892722831) (lf 131951059927056) (lf 13892722831) (lf 13892722831)) (node (lf 33538661834773) (lf 1004403881905946644) (lf 33538661834773) (lf 33538661834773)) (node (lf 138003407855819) (lf 81367887282196) (lf 138003407855819) (lf 138003407855819)) (lf 3227907)) (node (node (lf 5838921751) (lf 9298023790048298139676) (lf 5838921751) (lf 5838921751)) (node (lf 101717107974297) (lf 1004418177570586674) (lf 101717107974297) (lf 101717107974297)) (node (lf 2031846) (lf 909824986230177828) (lf 2031846) (lf 2031846)) (lf 3391803)) (node (node (lf 121506572181645) (lf 1135006070465953844) (lf 121506572181645) (lf 121506572181645)) (node (lf 47834058006599) (lf 1099000919389798492) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577880275) (lf 801734196187250730) (lf 16577880275) (lf 16577880275)) (lf 3408241))) (node (node (node (lf 83572078723204) (lf 927847087293972544) (lf 83572078723204) (lf 83572078723204)) (node (lf 1400973) (lf 666607515869544456) (lf 1400973) (lf 1400973)) (node (lf 12396716463577138528272) (lf 6124985642184786214924) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 139105067245789) (lf 1098989367538155594) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1204243) (lf 7084360455804573614104) (lf 1204243) (lf 1204243)) (node (lf 134702591025331) (lf 122606686879780) (lf 134702591025331) (lf 134702591025331)) (node (lf 16980353243) (lf 7305712375291212873748) (lf 16980353243) (lf 16980353243)) (lf 3293453)) (node (node (lf 84628054252200188107210772) (lf 864791188308672552) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 67624059232299) (lf 111063492804668) (lf 67624059232299) (lf 67624059232299)) (node (lf 15772246187) (lf 945864778902454308) (lf 15772246187) (lf 15772246187)) (lf 3375433)) (node (node (lf 1564833) (lf 9150449851752004452406) (lf 1564833) (lf 1564833)) (node (lf 5973286983) (lf 666607514057605128) (lf 5973286983) (lf 5973286983)) (node (lf 16443662517) (lf 945853783786094642) (lf 16443662517) (lf 16443662517)) (lf 3219847))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 90119) (lf 90119)) (node (lf 1826971) (lf 113261912113206) (lf 1826971) (lf 1826971)) (node (lf 1663051) (lf 7305577260705321746440) (lf 1663051) (lf 1663051)) (node (lf 1135043461982863540) (lf 9002902918560800620594) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 5033271307) (lf 1335368) (lf 5033271307) (lf 5033271307)) (node (lf 25841409253391) (lf 122604673597448) (lf 25841409253391) (lf 25841409253391)) (node (lf 12470512453668972421186) (lf 7748299120674179547148) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 9445872513900345131228) (lf 1098999263142838360) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 82814444134824463330082835) (lf 7084369463003828371480) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1098979476296319124) (lf 12818284580) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16980353229) (lf 7305739396888977145876) (lf 16980353229) (lf 16980353229)) (lf 3424531)) (node (node (lf 101715631349909) (lf 102259413696552) (lf 101715631349909) (lf 101715631349909)) (node (lf 138001260109995) (lf 120952655151164) (lf 138001260109995) (lf 138001260109995)) (node (lf 13429788193594314408036) (lf 945866977925742628) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3293515))) (node (node (node (lf 1409359877) (lf 10939924496) (lf 1409359877) (lf 1409359877)) (node (lf 12953329821) (lf 9150503900445091135552) (lf 12953329821) (lf 12953329821)) (node (lf 1053962173263995018) (lf 1098953083654012936) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16577650871) (lf 1062950674377441336) (lf 16577650871) (lf 16577650871))) (node (node (lf 81000833945388945089052676) (lf 6862891436130552741904) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174817425) (lf 1062954524547579912) (lf 16174817425) (lf 16174817425)) (node (lf 2007261) (lf 6789167508031340363788) (lf 2007261) (lf 2007261)) (lf 2105535)) (node (node (lf 10182836929063844724740) (lf 112160387203096) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 7010591510958326464662) (lf 134155384815652) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925351) (lf 8707754996888236507156) (lf 1925351) (lf 1925351)) (lf 3195173)) (node (node (lf 12550643867) (lf 14362001448) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311901) (lf 111063492919370) (lf 68723839311901) (lf 68723839311901)) (node (lf 7584210991) (lf 9002776811174164250662) (lf 7584210991) (lf 7584210991)) (lf 3178841))) (node (node (node (lf 79187223900077411688054791) (lf 98966985670696) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 88255274414891845003001860) (lf 16643981384) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 121509793849485) (lf 7453313342881852227592) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389615675) (lf 8707854095871248138296) (lf 8389615675) (lf 8389615675))) (node (node (lf 13758472325) (lf 864770298124697616) (lf 13758472325) (lf 13758472325)) (node (lf 6863008549520194945170) (lf 990896930777956364) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48934106505241) (lf 76971720015884) (lf 48934106505241) (lf 48934106505241)) (lf 8658034753)) (node (node (lf 10537312389) (lf 810733699665920028) (lf 10537312389) (lf 10537312389)) (node (lf 35737953542185) (lf 1062954526560845862) (lf 35737953542185) (lf 35737953542185)) (node (lf 1892551) (lf 945847186716147748) (lf 1892551) (lf 1892551)) (lf 3506479)) (node (node (lf 85835946946058649289785356) (lf 7084387492795500675124) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806492703664705601568) (lf 1099000918718709842) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 17248952557) (lf 1098969576328626214) (lf 17248952557) (lf 17248952557)) (lf 3228003))) (node (node (node (lf 40134926016521) (lf 1135006070465912884) (lf 40134926016521) (lf 40134926016521)) (node (lf 1333096278779019272) (lf 138552827412566) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 7583948877) (lf 8707754990291166740488) (lf 7583948877) (lf 7583948877)) (node (lf 70926889558077) (lf 9002920943954426413126) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 13892968591) (lf 7084252369413516525592) (lf 13892968591) (lf 13892968591)) (node (lf 33538930286629) (lf 1004418175557320724) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956933029675162) (lf 1098959680723779604) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3318163)) (node (node (lf 12282159251) (lf 113260167282716) (lf 12282159251) (lf 12282159251)) (node (lf 106115288703129) (lf 1062972119552196658) (lf 106115288703129) (lf 106115288703129)) (node (lf 7449960523) (lf 891813885987192868) (lf 7449960523) (lf 7449960523)) (lf 3408193)) (node (node (lf 990878240020267148) (lf 9298086853637220974644) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98530627489893313900199942) (lf 630578717038575624) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224480056519836713138) (lf 828755795830571050) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3228021)))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 1564815) (lf 864793387868880954) (lf 1564815) (lf 1564815)) (node (lf 99739700883462732043010058) (lf 8707529810309797806088) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986896951) (lf 8707809056576439468082) (lf 7986896951) (lf 7986896951))) (node (node (lf 10403029131) (lf 981902377450422358) (lf 10403029131) (lf 10403029131)) (node (lf 11142328850567594819598) (lf 1004403881100640264) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438020456222074355730) (lf 828739301008506892) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 1139548161054703836)) (node (node (lf 14161191059) (lf 9150404799263056248856) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 111063492804644) (lf 1499191) (lf 1499191)) (node (lf 1135028616763637916) (lf 8117396136133673811988) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3293461)) (node (node (lf 720660063086346376) (lf 12885426216) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1126004372998078634) (lf 134155384815676) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 13429788193594314358860) (lf 1062964968028782628) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3244369))) (node (node (node (lf 2483200005) (lf 819744752580083736) (lf 2483200005) (lf 2483200005)) (node (lf 303139) (lf 131954281152576) (lf 303139) (lf 303139)) (node (lf 7315497035) (lf 9002758780282980319240) (lf 7315497035) (lf 7315497035)) (node (lf 113643749955258445950812216) (lf 8117459206319666413624) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 9887797112474236461060) (lf 810727101253877776) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 32439150206995) (lf 666609717040283660) (lf 32439150206995) (lf 32439150206995)) (node (lf 134155184259220) (lf 801717705391882252) (lf 134155184259220) (lf 134155184259220)) (lf 2056383)) (node (node (lf 99516071190675) (lf 119856968712216) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653868811560468630) (lf 1004400584578973734) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925283) (lf 8707773011286746021908) (lf 1925283) (lf 1925283)) (lf 3326245)) (node (node (lf 12550627467) (lf 9297969756748374245422) (lf 12550627467) (lf 12550627467)) (node (lf 532543) (lf 1062960575552520266) (lf 532543) (lf 532543)) (node (lf 16175194347) (lf 8707664934791293583398) (lf 16175194347) (lf 16175194347)) (lf 3440987))) (node (node (node (lf 13355786375) (lf 119857706909736) (lf 13355786375) (lf 13355786375)) (node (lf 30239724199943) (lf 119860458373196) (lf 30239724199943) (lf 30239724199943)) (node (lf 1062970472097464460) (lf 8707691939896383438856) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16980599003) (lf 1098987168514752572) (lf 16980599003) (lf 16980599003))) (node (node (lf 3154255887) (lf 927820693310603280) (lf 3154255887) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 1098983321835044876) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1549287205854838808) (lf 945832893468000268) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 17249050817)) (node (node (lf 1237015) (lf 100066027552796) (lf 1237015) (lf 1237015)) (node (lf 66524279119913) (lf 1004411579963850794) (lf 66524279119913) (lf 66524279119913)) (node (lf 16577781959) (lf 1098969576328445988) (lf 16577781959) (lf 16577781959)) (lf 3277107)) (node (node (lf 85837127663780156267462668) (lf 864790089333997620) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1153027620231119008) (lf 129757338239064) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852679251) (lf 9002920926362240368678) (lf 7852679251) (lf 7852679251)) (lf 3539303))) (node (node (node (lf 79791760605864921497911300) (lf 1080963977066709046) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831894059) (lf 136355548954736) (lf 58827831894059) (lf 58827831894059)) (node (lf 7583948817) (lf 9002956938666584981512) (lf 7583948817) (lf 7583948817)) (node (lf 68727329235005) (lf 1098987168514900038) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10035172900632860393480) (lf 819738698689347608) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325255864357) (lf 1004423673115541524) (lf 64325255864357) (lf 64325255864357)) (node (lf 51133398229021) (lf 8707610881700160389140) (lf 51133398229021) (lf 51133398229021)) (lf 3211529)) (node (node (lf 14429905047) (lf 136349911810076) (lf 14429905047) (lf 14429905047)) (node (lf 864792845495992472) (lf 1004411580903374904) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16846266603) (lf 1098979471933243428) (lf 16846266603) (lf 16846266603)) (lf 3522881)) (node (node (lf 778273) (lf 136351522422836) (lf 778273) (lf 778273)) (node (lf 118211393151111) (lf 7305541231908302716936) (lf 118211393151111) (lf 118211393151111)) (node (lf 13724936103172250681444) (lf 9003074050948594499626) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 734172510832263184) (lf 1204359) (lf 1204359)) (node (lf 2214830105) (lf 1135009369000837178) (lf 2214830105) (lf 2214830105)) (node (lf 129206509478091) (lf 801715503818375176) (lf 129206509478091) (lf 129206509478091)) (node (lf 16712130803) (lf 1098976173398622258) (lf 16712130803) (lf 16712130803))) (node (node (lf 11476885643) (lf 1080983768276009050) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 909832137216704520) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309248211) (lf 1098955282677268492) (lf 16309248211) (lf 16309248211)) (lf 1056863)) (node (node (lf 14161240211) (lf 864774696171208728) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 12818513956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778319) (lf 909808493555843092) (lf 778319) (lf 778319)) (lf 3375389)) (node (node (lf 828750302635262088) (lf 589864) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 35738222026805) (lf 122608834773062) (lf 35738222026805) (lf 35738222026805)) (node (lf 16980484331) (lf 134148203937828) (lf 16980484331) (lf 16980484331)) (lf 3162451))) (node (node (node (lf 10000375941) (lf 1116982327987077144) (lf 10000375941) (lf 10000375941)) (node (lf 1368227) (lf 927853678659469384) (lf 1368227) (lf 1368227)) (node (lf 7315628109) (lf 765686709349597192) (lf 7315628109) (lf 7315628109)) (node (lf 16712130805) (lf 8117477220718175928376) (lf 16712130805) (lf 16712130805))) (node (node (lf 112710479093899) (lf 1134986279256391696) (lf 112710479093899) (lf 112710479093899)) (node (lf 92487031301390908245950482) (lf 1004411577950584844) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116164807) (lf 7748461250260765179916) (lf 135804116164807) (lf 135804116164807)) (lf 1958111)) (node (node (lf 12147925139) (lf 837755296490520604) (lf 12147925139) (lf 12147925139)) (node (lf 31339772813337) (lf 1004411579695415334) (lf 31339772813337) (lf 31339772813337)) (node (lf 7315693605) (lf 990873288056700948) (lf 7315693605) (lf 7315693605)) (lf 3162411)) (node (node (lf 1286173) (lf 113261375242286) (lf 1286173) (lf 1286173)) (node (lf 1581247) (lf 1099000918181838922) (lf 1581247) (lf 1581247)) (node (lf 16040911055) (lf 828753596807315494) (lf 16040911055) (lf 16040911055)) (lf 3178845))) (node (node (node (lf 13355901063) (lf 138549404860456) (lf 13355901063) (lf 13355901063)) (node (lf 1035927981531652258) (lf 117661569302606) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 113813078204559) (lf 945830694041911304) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250203) (lf 1098989367538040892) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301985295) (lf 113259361976336) (lf 5301985295) (lf 5301985295)) (node (lf 31339638579221) (lf 122605478903828) (lf 31339638579221) (lf 31339638579221)) (node (lf 50033349713947) (lf 1098955282677694476) (lf 50033349713947) (lf 50033349713947)) (lf 3162371)) (node (node (lf 5838659603) (lf 9297996768450533867548) (lf 5838659603) (lf 5838659603)) (node (lf 66524816023577) (lf 1062954526829281322) (lf 66524816023577) (lf 66524816023577)) (node (lf 16644964582) (lf 828760191729549348) (lf 16644964582) (lf 16644964582)) (lf 3473719)) (node (node (lf 121506572230797) (lf 927840484519903284) (lf 121506572230797) (lf 121506572230797)) (node (lf 1679493) (lf 1062970471157170268) (lf 1679493) (lf 1679493)) (node (lf 16846332147) (lf 9003001991155533185062) (lf 16846332147) (lf 16846332147)) (lf 3309933))) (node (node (node (lf 684626317392527492) (lf 1080966176089964602) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12550758539) (lf 122610311200831) (lf 12550758539) (lf 12550758539)) (node (lf 7583899665) (lf 9003001974662858768392) (lf 7583899665) (lf 7583899665)) (node (lf 114852675792889672658288700) (lf 8707809069770579001418) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10805715085) (lf 10200875032) (lf 10805715085) (lf 10805715085)) (node (lf 64325524299797) (lf 1098959680724262932) (lf 64325524299797) (lf 64325524299797)) (node (lf 1567303803656044572) (lf 9002776801278559600660) (lf 1567303803656044572) (lf 1567303803656044572)) (lf 3195149)) (node (node (lf 48929945329673) (lf 98960878764072) (lf 48929945329673) (lf 48929945329673)) (node (lf 1531963) (lf 1098979471933562936) (lf 1531963) (lf 1531963)) (node (lf 16040943787) (lf 129749620326436) (lf 16040943787) (lf 16040943787)) (lf 3227975)) (node (node (lf 1319067) (lf 864791188845625398) (lf 1319067) (lf 1319067)) (node (lf 126457663250566) (lf 8117197971152999383048) (lf 126457663250566) (lf 126457663250566)) (node (lf 13724936103172250566708) (lf 8707691962986127622194) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3506553)))) (node (node (node (node (lf 1335443) (lf 837759150552727568) (lf 1335443) (lf 1335443)) (node (lf 4362346521) (lf 12885491776) (lf 4362346521) (lf 4362346521)) (node (lf 129207314800843) (lf 945830694041714696) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880279) (lf 909828284765143096) (lf 16577880279) (lf 16577880279))) (node (node (lf 1155085) (lf 1117024659922944112) (lf 1155085) (lf 1155085)) (node (lf 16174669969) (lf 74772696784904) (lf 16174669969) (lf 16174669969)) (node (lf 16443482323) (lf 747674507984289804) (lf 16443482323) (lf 16443482323)) (lf 2105595)) (node (node (lf 29138736029715) (lf 9298023787849274884120) (lf 29138736029715) (lf 29138736029715)) (node (lf 101717107957911) (lf 129755190755364) (lf 101717107957911) (lf 101717107957911)) (node (lf 876645) (lf 1062930883168141332) (lf 876645) (lf 876645)) (lf 3440927)) (node (node (lf 3959644179) (lf 1117004865827602472) (lf 3959644179) (lf 3959644179)) (node (lf 68723570860085) (lf 1098987168514957382) (lf 68723570860085) (lf 68723570860085)) (node (lf 16175177933) (lf 765703200144965670) (lf 16175177933) (lf 16175177933)) (lf 3342675))) (node (node (node (lf 2617319431) (lf 864780749122306076) (lf 2617319431) (lf 2617319431)) (node (lf 55528894308389) (lf 1135020364117164104) (lf 55528894308389) (lf 55528894308389)) (node (lf 14832738507) (lf 8117369107938839773192) (lf 14832738507) (lf 14832738507)) (node (lf 17249018041) (lf 8707809059874974351416) (lf 17249018041) (lf 17249018041))) (node (node (lf 112710479126669) (lf 9297969740255699828752) (lf 112710479126669) (lf 112710479126669)) (node (lf 102816485367955) (lf 1004418175020449804) (lf 102816485367955) (lf 102816485367955)) (node (lf 1108007568553951382) (lf 9002839847275296391180) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8658067577)) (node (node (lf 99516071190661) (lf 6862972507520915324956) (lf 99516071190661) (lf 99516071190661)) (node (lf 66524816023607) (lf 105014501244966) (lf 66524816023607) (lf 66524816023607)) (node (lf 6912794663) (lf 801731996492808228) (lf 6912794663) (lf 6912794663)) (lf 3326251)) (node (node (lf 33537050976269) (lf 7600878312461798129716) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581121) (lf 1004423677276291154) (lf 1581121) (lf 1581121)) (node (lf 1974385) (lf 909818389160493094) (lf 1974385) (lf 1974385)) (lf 3342685))) (node (node (node (lf 22541129293831) (lf 864790095440904244) (lf 22541129293831) (lf 22541129293831)) (node (lf 31338833174565) (lf 138552290541646) (lf 31338833174565) (lf 31338833174565)) (node (lf 1071978770998050958) (lf 1098953083654209544) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2072701) (lf 134148203937852) (lf 2072701) (lf 2072701))) (node (node (lf 11745222795) (lf 136349106503696) (lf 11745222795) (lf 11745222795)) (node (lf 64325524299827) (lf 122605479100436) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003407855771) (lf 891794094777729044) (lf 138003407855771) (lf 138003407855771)) (lf 3252619)) (node (node (lf 10268893331) (lf 927827290380369948) (lf 10268893331) (lf 10268893331)) (node (lf 136901614297269) (lf 105015306551346) (lf 136901614297269) (lf 136901614297269)) (node (lf 2031856) (lf 945853783786012708) (lf 2031856) (lf 2031856)) (lf 3440955)) (node (node (lf 720662262378037388) (lf 112162266251316) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 56630687899719) (lf 1099008064269221996) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577880243) (lf 9002812842170206535722) (lf 16577880243) (lf 16577880243)) (lf 3457393))) (node (node (node (lf 83572548509830) (lf 981890282822516800) (lf 83572548509830) (lf 83572548509830)) (node (lf 1941675) (lf 860268901815189512) (lf 1941675) (lf 1941675)) (node (lf 1513271052682756112) (lf 6789068428839538032652) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 139105067180253) (lf 9003002010946742485066) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3422724115) (lf 810731500642664472) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573461) (lf 105014769303588) (lf 134702322573461) (lf 134702322573461)) (node (lf 14832853149) (lf 7453286327881157722132) (lf 14832853149) (lf 14832853149)) (lf 3326221)) (node (node (lf 84628054252200188107210760) (lf 100060390408232) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 67623924949035) (lf 115461539381308) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224444023324234301610) (lf 108857557303332) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162443)) (node (node (lf 1826977) (lf 9298023804341949300790) (lf 1826977) (lf 1826977)) (node (lf 4899528713) (lf 6272559592575707807752) (lf 4899528713) (lf 4899528713)) (node (lf 16980582645) (lf 97862440943666) (lf 16980582645) (lf 16980582645)) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p23882 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x41e3838106808f1bac023400b8dd2002a372c6e500151b86370800a8dbb1b7400546d78dae002a764c22f0a6a3b221c0c3b107010e0e1d8838289b3144c26c44b58a2a12d274ac4711d29103e1e9840e88270f4c209440d87a61032246c3d509193d4e1dc8f528103146404043cf876e0f3a7a3c2371e8d3c9e28d8f2699db08e46764f4187723d027afc3671e753c8e2b58f228633179418c4f5d8a6e3b3a778c3b11de10fae1e883ea9de714647794297877a0a5a231c51d08c5138e28c84e29d3b08ec74e445d8a3a117222dc51d08b5118628e846086530eec194432d87760cb2197c3bb065d0e561dc8394871f0ee41c7438d87720e3212dc23704b5095e11b825684bb08dc12e42c784760b1a165c23b0595130e28d84c28983146c26044bf8a3612fa193c3bb064d0cae1dd832a859f08ec16742c984760b22166c23b059909ee11c827a8977146c25d44bd8a3612f274fc5b31d3d13ae28c84ea89cf146427344e58a321392274c51909d13d5e1b28f569d6f146c75b41e9847607a2760c3bb1d810c8e11b83228e271fd43894f5b827a063a12cc55304b11cce3fa87328eab1fd43aa4f59834e077a325c70f0fd50fee02c855307f5038e11d86510c960b3a06fc0e301be00827abc3bb0c3a058c19549099eae2424479833d12fd24261a9890891c70d4c19d88e29eaf245c4fb834113153d560d880d904251c6e3b8871a9ea719441c74f4f8a921572606c5b10b5e14ca4bec3bb02c60c9a3f9c7f50fe5241e483897d11e20cfc477497d86ae0d144be490786b20d0c1aa890697cb3d3c60681c3038a2f92606cc0d037e2fda7a8c5490ab13d3e6028bed0382316a4c1c6a10d521a1a487c983121d3d360d280b503bd3d2e366859d0d1133b62be853293fb33b465281bf1b850e461dc83908e7f1d8c39f498393fa0d4c19e898293fb26441a089fc921f243c47c833b12393d260d783929e8f013412d4f458aa2153435d42b7846a0ada7a1c22303193d0632883909ddb1b3477643cf8d9e0f3a484c9090676245a379c7c10de53cfe196816302d601f279ec2370a92095a79dc3b704560f3a79cc0cf051d0e4e1dc83929e6f0ee432883929e6b069c0f24f339e523cc6119808504e53cbe2658a409e5b13242638a469e57159411980851e2a09cc794c7370de93c9e0b284be9e4b07dc100818e9e4708cc04582729e43040401782f91d723c7e75981268e1f1f043874f1d8b96171435d47118ec61c4278dc5270a521972750c5531d413c662a48f028fbb1ffc40087dc9e2f1b0c1e241d9819202f405a81d900a2008278ac0851db13b5629a8ed49e2714dc2b28233010a3b3c13887370e493c462e880ff024e0adc3a587089e1f3c0c36586ba9e1b18e431f86ba9e1705dc093474b8ff61d2a0cbc0dd01f5064e0c981f9032d0c6608c849a852b0ecc18c4259846e016414a82589e1302442114f078eca1d0640387409e0b07f410780fa83e318340f84f038c9a192c2994f01846e0962750c2371d413bfe1db83ce9dfb18f42ac4efb8c9e14143464ef9833a136a77bc5a7049a0a3a22fc51d01ce117a77ac091084d3bce329849709cd07c61d9824d0b4e0a3c0f8831a9de319240d083809ddf0ee432c8eed8b5e1aea775c5190772196c35d4ee980760f62773c5ff0d1507a62f281190595079e0f381f703d13b4e2928ed30b190fae29f804507d506ae0d580209dcb0984771c24500de3b8639386ef8ffa1bba76fc6510d753b763e987288dbf1ca436f86f91db13b6e335843d0b193b66012843b1daf03b40544ed58cda1632769c7d10ff61f12768c66b0be9090e11782429d9f08bc01682489d9b158c2c44ecb845e3b2617a82489d8f15942c447d38fde1f4a762c2f51d8719b42fa46e38dc61fa42fa4ec18c4e05bc1954ebf830a06041094ebd8b8e170c35d4ebb820204a275cc53905f2092275bc62702de12fa75ac1291d671cac386c7db0e193ac6054846f0b111dfe3bf87fb0de93abe31b863b0d753a3e01c83d88fef18cc38ac7150f861fda2c7c3b302a2183418d86330ea6201c3f840818c9e139a03fc081001a01fa191c5490646015412d458b8b1e147c2c546918ac610cc2c644258afa026c212410b82160424109445f8b76117a0ecc1d303b202d410981091d1d1a3e347869f0d213a3e11b80cb0042074c0ec8e8e9d3708ec17f8e9a9d5b147422f477b8f821dea3b9c7fb0efd1b6636c87728e6f1fec39b46db8db61e023cdc16504251dd6371879a8e9f1b8c3a746db8db61dd2755c7830fde1e62373c6e70e793aa62c687878efe1fec3e846e78dce1e1a398c7fb0e611d363a687398fde1ce2381c7e10e053a9e0b4816d00413a960b5816700413a8e0b0815f00413a8602c825a9d3f146420a845e878f0ebc1e34e9d85f60434165433986720d2c199834713050ce619c89fd066a264219cc339069e25f274dc10d0bb60b2a74bc1f9040207926abc1a50352109a16cc1fb04060792122c22f04890b4e1698e9705b235e416a8e0085a7355c17582d305ce358a74cc6a70d3e069c1c842d985b20bbc6ac4e979d2e355e74c82df05ea355a74ccd6f05b637e274bcd651be20b8c7144e9588d6292a749c47308ca235a748c47108ce28f2747c055042531ee7468e8f004a00a463d4e8f9d1a2ff40168be49d1b009c015802f17cd) (q (ReplayFast.packedGroup 6 0x3f8c2ed8b3b15b226ec4b98b4b0fbe05cc1a988fa901b2bec7f286a707761ad41db894116960b8c4dd8973101a2cc41aa864113dd20361dd8fe5076e2bec4a08b4b05c61744477836f06e205cc7f3818915b200bc4064fe78c522a240148ff292832bec1dd83b712820b547f38b3092833f944a08b349373129c5a1494187760edc4dd83b913721abc35381fd040a0de41cd8399165227144a0827f04fa1a3425481de91f70dbc59848ef91de2d2c29c8afa91df2bec47784ad15b123be7f48a891fca2cfc08e820b03fa0eec0bb818f11de08fc47d4fe9823a3f940fe820507762bec29b8b47006a0f64224844d1686078455981c1129d3f967f58afb1fda3fa429c8fe49fd30eec1db8fed06de3fdc0c48ad91ff22bec01781731fd2049c7fdc70d0e5609227fcc3b9077603f407f82c716553fde1dd83b71fda0dbc57d8feb0c523fa410583b903fa2a240c780291f6a2cac31e8b4b1feb14e42e88ff38be63fc63f68fef8e5e09227f6cb311fd20edc7f6833b13a512ae2558b429fdb3fa44bc4feb9fd20eec1db89ef06e22cc419f834312e93fa657d8fe316560eec1db82d505c62cc45a58fe78c7a0dc27f1c3b907763f8a7f2c63d16953f8e1648fb50bb62b645a582f915f53f861b5814303213f7e1d287e09fbb3f744e7839b13913f761cf83a5141d3f6e3b787ca9fb3291451e846f11a13f5e46c846d14ad177e2f185de9fab191c33c4fd3805e09027e8c20109d53f3e05f822503c93f360d9865b09cd3f2e36585ff0c813f2606c80db00413cbe03a8073004118560cd864707010c6e312832e82bb18540ae831a8ebf1d543af4f2d94ca24cc49184c5125929967968f2f14c9045e08b811304253f1e24884ba9f8b087c1d286c306920f127e1c3b9034e084a7c6c1a707253d6e0328f8c816f088c05b8f5a8347142406281a300413f062dd80e708c13eae0ae8faa9f7f0b447da82d294bb1d743b3428d9e0e0a3246fc8df14ba11b45234141826205040104fbd892212fa7ddc121042e072a7dcc24b05560cba0d1c1a3026a07827dbc2ad1de13ebe0ae8fae9f6b04341634fb382de13027d8c16509813ebe28a83b10c2a0ab414a87590f953ea67d48fad89221aa427340b78a1208040b0815f1e32031405b4fab8c2a0a527d4c49109ca12fc20e8ea69f4b005c0a64713882a3e920bfc71302fd3e9e0d682129f4b1a7c3518fa389d23e861018eac8e271c4c3754f9f840613a27cec6af0d193e6e32c827907253e660198ecb004135d662d8dc304c235d27cbcc5d1aef37141308d769f2b058c0c84f93878e3e460e68f8f8e321db27bcc19b1ef106960d181a500413de61d08f789f1b05440bf4f8b844604f479281de9f131a84354868c9f0f16347c2c6ff0fb13e0e06485a11e6a079434681a50c9a09ec14145df8bbe1aea7c0c57b04f53dfe27386a9097d3df636b872504913dee0cd839903993d1e1d38f469ef3191c1c1479b8a361e6a7bbc6c3078e19e409cc7cf0ecd04b609c812d00413dd637f871e9ee704f40c940c5818a051c0f0418d841206327b8cea506593dbe05d80b100413db61ee861502ba12d27b5c16306553da601b80ca9ecf07ec7b2c209031d3d8e0b1832c9ec301347804f558a923c027a3c6c3078d3cfe2a983f89e73080c07d4f218a6e3d7476e858c9e33088c09e81e09e2f06cc32d84e89e23086c785c6c9078d1f8e3b787e29df33b2c03d4eed8b5a0a3a773c5491e8d3b96094800901593b6e10481949da302fc0f0473f8e7e1c7a765c0490096084a762c13500413ae6372871c816f02dc01047c38c8a1f0a487c16f0c4e3adc249832f02320b32483c1190bca0b32408c6770a6a19e20ecc03703b1203e1dd8f3e901b08d478841f1868607c2405c0291dc920260138f0a8b1f0d142c748078a6a3b42400c5391d891ffe29a8eda8ffb14647aa47fb8c9a3bb23fac3b51e711fbe483890e8fd308dc78c47e1875e3c5a3efc22f1e411f0e2898ef88f8300bc75c47b38a723b2a3b8c6cb1dcd0906117824087930ebc1e4428d876a0a32139c23304e509c6119827087cb0f441f2431b87660c6a12ac23104a90a3e1da828e88230f4c208431787660c5a18ac3b306290a2e1da828a848f08bc1234249845e092215cc23505710ad611a82b4878b0ebc1e243c3875e0f0a1e0c3af0781122e1ea848a87cf0f441f343e987a20fa2243c3d5090d123e1ea848e89130f5424444db8a26136a383c7710e0d1dbe3b8876e8eb31dc43ac47498ee21d220fac7c303e91c663e187188ec71f0c3d947058f861c12005c76300151cbe3b1872e8dff1d8c37f47518ec61d42372c7c10dc91ef63e087bc8f271f043c946fd8f821bf23cec7c10f39011e3f080468fb71f843ef47458fc21d1239ac7e10e69041e3fa81068f471fd43d147cf90021ffa3aec8010eb91ba640386e88f5b201c3d647a1900e1e823adc8070eb51d4e40387528f9b1f6c3f447bb8fb61eea3d5c7db0f551d863ed87608f731fbc3dc478f8fde1e3a3c1c7ef0f051be63f786f88f1b1ff43c647218ff61c8236bc7fb0dad1e5e3fd87968d3b203434e47cb90221a723e4c8090d391f1e407869c8f8b202c34e45418f9e1502292c7c90a491c8e3e385248e431f14292471f8f9a149238ec7cb0a4907d639081f48e0f1c8c0fa46eb8e3e07d2374c71d03e9) (ReplayFast.packedGroup 6 0x2a2208c0870ac61042813c2f71d8606fc3f5870f1d75409618e825aa0470fe46344411886a1042810cf1f1eb9407e13b81af07191d3e08282db05724064124473b805e0de407f82730e761cdc3a7872505721484124501d8c06270280dd0130c5d40663a58724a02f3d1c37487649f27086c7c94251820a174c246424f862608c41dc83bd04a2093c38f86d70ac2020c13d407182ee01c280ac0090571404e3b787f8a0231f343ea500f85721d4438f500d8d8e0f22805c4d5091940262f9864b0251401e39787c0a00b14a42ae500387720eec2ed82fd05913b0e2e78ec2a0030a942ad4fff8aca1ffa7fcc72f04853b7676e85889fdb0ef41db82a89fd7030415446df810a1b7a7f2c6fd1db1147e1bc851e8db71b6c2084eb18ce21a42754c52d04f51dee3bd871c8e7f15ac39f8f228dd71d543754b4b8a4e168a38ac10d059d05f638a817c968f01040384b4385920b1c294801704b92cfe04280a896770ee41de8b398afa026c13d480d885e1622189c80d06252cd600683d8966315ac2084b2b89162ca63ba877895f701c4377872704890286392872d0dae1c3c050812895b31e743964ab39d2628f423488d095131abc10284a113ff129c273480d87760ef479e431386262b647748afb085620340168ab3089a2d1c29b8fed15123aa457d880d005a2acc2268b471fda27fc2218b39000210ac5a1831316562b62406c42b13fe2d0c5948b47089a11045598b39010e203439686fd015a071459a480d86262b6457d880d05a2092429c8fe49657104c26a84a316752ca621589ff16862bec40682d116522acc2218b3915121a4629b82491dba1a42544c9ff15122d0a594cfed15f614dc4ff8b43101a0b447ae87290fa61634544c671166929d600a80ca93ff0c4c2548ad893e71c9439687290ee61bf43e98eb108211ee60bd80708b1f1cb437e80ac893f013c1fc43ab811615ac20943138b1e1ee45a189f30e561f3440682d115f600bc396870f025227fc189849f16950c4e189880d05a20eac2fa83a71669127e57d802f0b1e203416887b9168627cc396870f024e04a4392874b06262cfc0bc8b3105fa2cd459583990572174c24f8b3a93ff2bec3dc8b430a72129c5a549f395f600bc117880d05a209243e0853716962d1c4f989b98892198a3dccafb045e1ee45a587c115f6163c017880d05a226e23dcc58f15f600bc40682d10f7227cc4dcc72d0e1e26e24f9ca8915f6047440682d1041607f41dd83b71fa60994598863d031e0dca3dcc4a1167627cc01a858f15f600bc40682d102521c2c38687b90e560f6421589ff1672135427b49ff95f62034168844308822acc7ae8b46937327cc09445f18e561f342f843ad89520792189c31315f604741d68539169626e425389ff03fa08140f149ff876e256a4dccafb075a14e45a589b9062527ce0e18b34875b0eb45a58afb101a0b44189802f04921cb4387858f025226e659a81c313710eae2e883ab1655163e08080ff167626c459543ad95f620341688313005e092439587cd0e5a1c3c1d6858f165603fc2e88afb005e203416883bb076e17cc093862902e60dca2c7cafb101a0b44189802f04921cac3e6872d0e1e1c943cb83b907760edc1d589b1166a2cec75d87df020217d42f9848b0cce0e84264858f13e526c61dc83bb0dc704642f282ce8cd315c42d14663806a0f621d6c80d0bd20c4c08e830c87570ee41dd85cd0b9e0b3c08c8b3a86272b6457d880d05a20ee41dd831316560bec17f810d16622d2c16785390b9a0eac33182490e561f341d685f28cc72bec011802d0ec22aca1d6c62b167d0eae1898b2b07720eec08682cf0b9a2bec40682ff169614e417d8b3505a22d1c33683ab0dc61caa1d5cafb169614e440682d113fe090a189cb3515f620341688a7507720eb41dd83bd076e0eac5a3853720062acc0168f5d1ffe1c9439487370fa63fb42c68feb0b123b543318669165216fc5a582a9060203ac598900113e626c41898ff89fdb15947f68b28a0072cd41d5880d07720eec1db827d16520de44f9898520060c04598834102862442801cb47166a1abc1dc86a7076e2d2c344866d14253ff63e98586875709fc1d54241848212ae7f380a887572cd4255803316520de41d58761889a0f6228fc001000609cc3a682b887572ca459a8afb101a0b441de83b7156600b404285c9055203ac7fe8f310a3e1584124872d0e561bf43b080a9075610ac32f85a29ffb2bec01687370e4a1ecc7f244ab95f62a240148b35101a0b447fe827d05022ca45a383790a6e09243958761075619b433884ab16953ff65448ab31ffa0ee41db8ab315123c1407688c29ffb2bec0148b3506f22ca47fe80eb200209fc5a3500195f6203416885371eba3fb439687290dfa1f4c7ff80af074216327ffc43d09522d0a7fecb3506f22ca457d880d05a20ef41db827f168e14dc7f68f5d05521ca42df87d3087616227fcc5a705161d243e54a35824e192c2f949ff966a2cc45a586af0d4e0eec35a83b7168e1a2433689ff0686190451a4ff7873227327f6c3b9077a15842b1827b01362ce27f5c3791fd315947984fe78df21ca24a2c1df037e250e4a289430736252a7f2c4ad16953f8e25686409283151c1fc48fb8ba6041424548ef82f2049a406c3b907760edc7f28afb101a2cac16481e91f6a))) (q (ReplayFast.packedGroup 6 0x147454a83fb15151d8601c876098032f8c5ee8671171d2ffe08285d3201d2a7e33585ee9533173c2f94a7d80360532405c03f10152996086814c946f041415c49f388a61bc2402c18900ed200e57e83fb1619200654e81b917251fce28c8a6a8f932a640dc8b908dc30f4c39e81050dc11f1e28d851d16820fec5cb47c5806606243d1c04d00f9043e28d8519021d1d8e08682cc8ebb2d141fd8b988ea31bfc053473d89aa094239cc7f30f891c7e28d8a408de3011429f83e88acf173c2b38eba8dc31dd437046e58ac610cc26a840c8373146c28e81b88d3b146428e84431e1119de04f82828ccf146428e864b813615f421446118bb60b32304c4410375163e25386888ae7146c28c831887eb146c28c851d07e60fd42938015085115a635686a50c0a1a2a2b3c64b0be9135e474892f09e224d2269c14903c512c628e851b1fae2902146c0d70b5a0a32205c6f90de10f8e37c86dc87c3146c28e8a5714c611ac52043df8d920f0a09cc1390ced0e4e26289a6870318a428d8a64821f043c24d425d85420dd20dec2f9048d06ee28c851d0ae210820dcc04f07e9056e32d81b30725040e1d383a11221028602c8f3e808f1b3476f404383ee3ce2005c00b204600d401d8bfd0202173c0118c21183640c4384879709160e0425985471839002e00590230142011c02182f90a72173c1eb80350046003c7ae87250e5a1cac3cb87cd091a17cc26980cd084e08bc12e8c6a8087008c05090230a72011c81782f9045e173c01a83d50f821f7c392872d0e561e5c38787cd091a122c75d85f50be6144c0a981bb0372070435f8645019a182c33c8803100a1e8c3b184b509b6021c3728043153e07d2066c70f0f3a049c264848a808f028481185390b9e00d401d8023001a011c81c80cd0491011e81185390b9e00d401d8023008e300c17782490e561f341f085f2808f003c01d80350016028481183d70046004c0088046819b1c943cb848b0962302c2598941180d011e5418a7f019a14cc2f18046819b29f45408539045e173c1ea853b0206109c604808707be0b441248c050e4a1cb439587970dae1c8437e87cd091a122c2b385690bea17cc20584d702b6199c305858f01521f1c0de80cd03e90f7e29d8529150629fc11782cd05960ddc190873f17fe0e1c2a18f0d0d76172c2af41038a72173c269848d0f3e1cbc1ef40a1807600d400581012046040c01d8035020214e42e783d70046092429c872b0f9a02842fa43e18c56302a050c65f0142303c2e485a281432004602400ba046173c01a803b0046149c005810117fa14e4050872b0f9a040c2f986290ab9028629c83de808f15742ad85c51e19002e811800b0b9e00d401d8023001a011c5fe8c09045e14e404380a10e4a0f7e124810385ea3012050c5270ac20f543cb87210dae122c25883e32065011e8118035008e040c2b990070ae614e417c8035008e040c00585270ac2173c1eb8023001a0f543cf87ed0e3e122c2f984b107f218241f183e107be1f040508a370b6a116a304c00d0a4e12c41fc803518c613243ef4573806a149c2e7802307021e7c388903118350e0601a800d09161cf46104103845e08cc61285731829011e01a80230a6a409c023822f1835011e29a85610b9e0f540238721004614d4813800b0a4e173c01a800d07aa1e5c24584b107f2040c36b83e3183a318412ec4350a6a27cc3e04103810e3152023c0230a6a409c01a87250f82306a005c0350076008c2b8800b17fa309429a90271835002e00582ab001a0044011803b006a3fa42be85710ac2173c1ea822f0a72011c124810102061c943958a8114fa303c5ff87370e421f344008f131e6217d42f985ab0c8e1afc30482538f921d741c0400b806a00ec0058047020a040460040478a7200340088023007600d47f485cf0ae215f4124872b0f9a17cc2fa86bf045e15841ea87250e421e5c293848d0916144c258864507f209740238c35096630da023c611045e021478986d7076a16ac0ad80d504a60f8c023869c84bb30e4633808507c61b5a005c00d0022008c01d80351fd215f42b885270ac2173c1ea8bfd184a305460b81010a6a08cc042873904e20a14610873d09161e7c3ba87510016149415b8253061e0974609473d896212cc81d47398a4e15841ea873d0e721e743728723091612c41f1903a9fd33fa481cd03905c60b945fe503998020be460b4fe985a215f42b8852d0a4e173c1ea82cd05960ddc1dc903917fa309460a810105e208cc0428fe918321cf418e879d0dca304c2458045096240ee1fc8c1ca07315e42ba852705f20bbc54190391805408e01a803b004630446138101204631e429b903aa04700d48118c6d184e00ec608810107ae008c0078571084e134c81e8797091a148481d503d806a309c01d8c110202008c820903ca04700d401d8c110202309c011800d208631d4811903d8e1204a40df8c5ea0733c342ae5023810e08bc08083d50f2e1b5c81c903d0a42408a821c035007630448208c26a047122c25884b3204541061798c5ea07f10d44f9503d820240ee8178c5ea07315242a38c2f008a31a24f9c0870ac627ca81bc54707ed40d609486fb8e1a1bea819c3f9180d163e29c82f50b1e0922818c2f7037e3aea817c2f3037e3ad4124502d8afa109a815c43b01da02ba814c087086a) (q (ReplayFast.packedGroup 6 0x159a761c5351d85409e01590269e9309dc7a4500f8c3e421a7fec34520a53e0e32990728c6b187c31a4f5b8c4e3ff2513c5531eb508d611a900e819b04040664a038a1a3e0a4bfc97f13ef280c1a1835513ed0e4e1c989969407280c19d8a209253170c84448f591ea439c4948a26a1cf0d541ac891892530d4c49450e58022005c03e50e3913620cc264889088cf119c44650e184ce1ccc3b445e58bca3ada74ac5430b79119674a846514a1437e23889aa88cb3a542328a5a814f07040948009014d4376152908892670d5449950d1a1a2283619d83551419436e10d896ca1b327ec1a0891a9b83370462c82611ae527d66d98c4304c235924a7c94f073227d24bfc98b13320cfc4bf50d7931626641ab88f2a1ab0aec7a950d3932e3a544d54de38ac615946f14f2985fa0cba6ddc143032530b66168d6d1e523092616cdbb1e52097c6164dbb989e09846dd4f2984ca098c6a64ee182ee3b82666c43b085e3332138cf151e5209c2868ca31068627ea867c98f13020cfc4d64b3181162cc26dec26504c236f24cfc2631a9d26360228eb891eb23d44cf83571319433622586869dc300a40368ee1049115362a68f00a19717442fa50c98b9e17d26dbcc4b1ad609846db50c187324302748ce9114713bd6443888908e222621c9c393135916d62da8ef5212d09060428240a18f14dc12350b580563e1e2b280851f0e02a2047d0b5011d43165178a25218711c450f50c183363e4a318c6c70c620f222a5c6b10a9641c48324e919d222912633c96118ce2852514ca1f145228ba85fc6c9079142f6505833d126142ee36485c0a17305dc6824f0b8c0219023f1c6c90b821f8c78550b783f2082407d50b5843e086c47450b3a1660e6c1d38954a16728741cc8970919722a446550b18402082404e8ea28d6f1ae435b857704f6423c0498212a15f13f43434631a02618c212ac04504a941e60a481e69187052483c48a9914e22a41d088c292bb0e741cf895c8eaf1d143ab50ada0d23cb2453c39b074e229a855cd051be20b846b250a995663a4c46650a787de016a852cfa71181428e7eb88c8a14330841ff8d7ea13f004c00e80ca94eb003453a4a378ba228da835c02d20d524ae491846b1255283e1ce8a0ea13b0aec80f508f812e423a84dc6c7078942664ad8a11074228ca84bc0dd08b9425606d805a9dc700a47715093892a12fa848c319095d423e2bb827aa11b3ecc79650658a960fca4abd065124d1afe1cb83a3074a255a047c91b042e256a046c08f011a084a2f2c16f0bca0cba319c4fb09c518be09082170d7e17b4317417d82fa18ca839c4ff20e5422e11d832ea113150c2ad462f82a218343175081869227ba80dc32b065205ac78042c58d561ac41629081065d3f161ab8fc50bda406a843c493097d421624e8f26a107128425d4bff846a2ffa840c201072941fe01b814ca0fb069c83dc2bb072141e628481e6a0ef08dc11d8328a0eb150c2ab4f138b6e3c4a839c497207141c625f84bb02da0fda2f2c23b0bca14ca837c2f71b2d41b602b832ea0d714dc12250699d4e130231ac4931e4d18c631a86930c61419e0748212a0cb28e42658a5287c70f8c056462f82fa18ba760c2bb1d81418e0b7832ea0c3013c22e505f948a132c537505d84020cba829c151052933f667e9052945311ac5144e498ce219b47244ffd82de0cb25fcc029005a2fe27f3cffd0e511f8610d83a70fc13c662848f1883a300b40e88b3e83d700b405581d19fce09120e7c1cf03d6074282dc02f04894166314855ea0af015412d505586da01fa829cd8519be0b946ad5051920e0cba827c4950041140628086869eb7016478047f78c1a1fdc7ad47a1801e005403e477d8f421df2826c10d0595412e085814ca093045c24d40af82860c32055c0af000202aa823c04f206d1ce639c8632a08b08940ef50438ba240c607f82b883b308dc0ec4bff87aa2ffa370c2350dc11d3e2e9874ea04300b4810473b85ba1cea39fc3d30e7d3c1e1108f06953f14d454f4ec385ee3b0a813c535204d40ae012902a9eb708747ad50238a86408a79fc1151e7d3d7e0168244808f0ee40234f47805640c2062c50901893bde1da8ef68c2b0e8430a488584363d1a3e0c22f0f8121e63678f5e907b221441e88790732211241ec39b074e20f2442c871110a0e8441f4271810a159413850418832038422e4fb38c4e3eca81ec5430a8a1aea81dc4ff20750a563068294a077124481c5033a066290a7ecc8dd1fb140e60d484e6a067236c2368a58a05f0bb41788c2691bb2374236847714b5237646b846b11b9408e2b68532a017152c1fb500780a6084a749ce9311aa11b45254fe99fd2237423888d49fd311dc2398a509faf28a42368a1e9f4f281c2368a009e0f0f0478387f49ef7089406d82129a530d7c12b4cfd99fa0b8c1708d2899fb33f417c8e069e7f081c1028f398bbe0b32797c39707322522789c5b50a653b7e35186ab0d0d3aee11487fd1e5e14647d34eb5844a02fc0cb4eb3844e3bfa633c21b1ef5159e01782f90acd318e17c82e5160531860dd843b17b130e6259871e986b04048054c17896623ea60ac5db0c0d304e0178eb5048d303e2788968981707044b048038a3614744014c079d66301a604c04d181123be08088ee981300c407a807a980f00bc0934a8b8a36) (ReplayFast.packedGroup 6 0x3f4249851314da14545308eb71412145c52c8a43010629ac2f689eb02fa12bc1a28663006a10fc57b87911d5a037487e47918a26145c3c88a58868b03f4249851314da14545308eb71412290c0418a6b0bda27ac0be84af0a2e29641a28a4f0a1e3a3c23988db0f3308940cb4345892612bc21f879882fb144c08e8143125e0d140be47998a26020c5358a43092614545308eb71412145c52c86970f3212fc3588ead03f603740c788db125e0d143fb47998106144c28b8a5904121e4475640838a26145453084930c3612fc041811d095e2a0421f87989503144c5218a4f1d1e198c23990b711b5020e24985130a2a298430d84bf1486225428b8a590106100c3cc8aeb095e2a0421f866295d73ba401d84191d4d1e66289851514c2145c52c84930c3612ec1f684bf04123ab41f2c5b30ab5020e28984930a2a298430d84bf112a145c52c80fd17762bac1f287990f06145c2898ee907ae10ac75380830832103c5d4401d803a14ca0bec4cb02f9124e28b85130a2a298452c8a43169a0fbc24980dd01c2236c2398a4f0a26225428a8a6107ae413a249c5131486124c527847108e629a415288da8927145c2898a5916d63ab428a8a61169a0fb444a8417092614ca5b5c5130a2a298444a851716d629625a6c5131486225428b8a590a2a29845a6846116d7124c7894b4d8a26225428b8a590a2a298410480dd2232130446d86b10c3e11cc22d8533082e293a592c4170a652bde22d845d0d6208242614ad188b611743558f9e9553138c27286ab1f411eee81f8f5c892f1454448851714ae144c53086ab0b663c4c531849708e2138c32bc4fb1499194e32986570a651ede2d98eac8f5714e433782f521911ea6238847314c60a9446c417d8d3607bc0f9869702f91e9e06e84608f2b1ac422a84c28f2316cc83a478d8a8a187c299478b8522289a3c0c0e500411de601687b289a31e343c044cf8b664402243c04f00f9103601a90fc87cf3a9c25e43e58b9e144c28a8486833f19ac27a40fd81fa0f942158663033d03f61f2842b01fa2bdc1f38aa917a6133c5e28e8f081a2b42267c51502ee133c3db847f8f2e1e9a206c3e5087212745ed43e787ca10ac33143e587ce2ddc20680fd15ee145c28a8bd302f2133c3d387a90db21e3c23c85bf164a0f945cf43e781fa2bdc1f38aa9081a145c23f87790eee1eac3c784d108f216fc2af447f87ce2aa420680fd15ee145c28a847f0b7e11e43c887ab09a23d3c2ae8b4d0a8e0fac5cf44d18a2a18a45e9817709a111fe1f2855b0a8e2e7a1f3c40d08fe1e2c36c83e70f221eac01a8515223e01f227bc03500f511fe01a840d0a2e145423c847b0b7e03ac03f855b211243b40c191192202295a1f2c5170a2a0f9429d855a881b10340cfc19f155110365e984f715a203f457b80350f2a2f8428b851307fa2e7c3318b2508862ed42b1840d0f021e3423f44f781fa2bdc27b879117a600d428b83fd16d62e7a27bc5130eea1eec3db8bc5093a2f6c0e084f68f6f144c28a810109111e5628b85130ec20f64568844908822f6c5da81c1010e13dc207848f8ee61eda07ec03b17a61e545e9912101fa2ed424787a70f16145c28a847b01d6133c0b98b8d00fe2aa25c6cb8d17c203b41408ad0971b03f45da91210a26123c3db84a917b613d43388b8c8f2b067c1fe8aa9173e128c3ca448f8a2e144c28a87730f2e103420785230012123c2518bc481fb12a425180fd1f9a2f4c8919127224a2aa2893c513033e290a892c4a300761e52891c513173e0ff452147958a8e127c027855d00fa094630d8f2681fb128c5e28bd304a22f84890803b0a2e3ba42218ad101fa1e541fe819f173e2aa45b5cb2508ff11fc07590fc964b16fc87647958946448401d85170a2a11ec23c80eb01da16fc554855b211201fc2a291011e4e28ea07ec78b0f2a1e5c39780fd05a23d74592425188823ba207ec5130a2a1224243825101fa17341668b6aa243448c8908ad0a24710e42548bdaa24312a41408bdb086e2f8288fc173099e2f4a1f3c5170a2a00f402783e7173d067e2018bd281131cdc0448273033e1b5a15bc5d3056d143628690fa8827158c209406f804a01ba88ec46f13c9446e5598a38a05b2ce475647f789961fda2a9c09b2059016602c8552915f15542994065915e019447648bb91fe018c45d45538aa60fda450c06900ce228288cc62309813fce293855c8bc3177c16445dd8a723fca08fc5e10bba1aea035c06b023e3f4a12dc54904b53bb62eb85d50d752dd606b8eec96e72dd45b98212a22f186430b8532896b165c29943db87b612d288ac36b0abd444e1b28f628eff40a43bf8410a223162c7c280aa803b0074213510f8c361302886c3a71f253ebe1998faea21740f42ab4a179fba285a884c237052d441e11083c6942f288c1cb8a168c6308843185105a1fe116a881c13d03c5440603d8049009e118287fc3f900a63ab287ec04f00f543ee2d0868ea1f31a7c3548640a1ef142c347505182de3ecc75b8a2720a143d611583cea1e7181434750f18c021a3a877c5551e0504ae0b18374824b04ac0018124a1db151c2ad50eb8a4e15bc7868558a1d30e6c49b50e78892168a4c9c353067624324c2c93913260e844c25099a1664262843ca6914e213c44b650739492287c1d38960a0a73a8c75d45678a72)))) (q (q (ReplayFast.packedGroup 6 0x21428e872d0e521bf43e980a91d8e03ac2df8fd884a7114c1fe84b314750226564849117ba14e425c8bad011200b4122872d0dfa199c5aa825303763c545ec42538cce2d5421580ed03a102263338b55010a116429c8499005a08bc53b851b0a2214741308b4507f62e641e880ed084610ac220849301522f6437a85651f0e1b7c795827101121c8433686650cc23d7415785ab0a7a094a211c5490cce2d5428c851d0376108c5ec80151e020a1413844b989222f7429c8ac9097209845a28549080e017456480ed042207fc28e855b0b9203ec22790a88973021c1e98499005a08bc12287250e5a1b5c37e845715de03b4054842b1dd1124624884998a36147401f80410eb912465648491093210c45d6449988563182248cac909322eb43338b55010a12845df83d50921126656483d3010e124624984570921124e016822f0dba1be476b4491895a2bba22bc10101fe115a22cc5d10b9e115e5b18573177d107e2e7848c8197110c01c80ca87cb186c25d42958bf214ca0f9c3bd0b721aea0f7c225017a07920d6c54707e503f60d881ac810703f428b8a3d111a145452b851314b2020c24884a703de3a4c3318e8f216e010c7bf41ef89220f5c24c8fa90c4608047de417d8446063a07ec0fd0d4207bc0be869f010612447de820113fd07be0be80fd03de145407e87f71526298c36680fd0fee05f434f808303e6128481c41f381fa145452687f71526298c53386d5145625a427983a7170d07be27d871282fb144c07e817d03de145453086a1010607cc49784a11e4d07ce2898359135107be2898a4302fa03f428981ef14da1b3c1f28a2c83df05f420f87f90ede1fc43a980fd0d3e144c0f781f308ae28b414a909a88af03f428986d514d211dc15088da883f020c2f4869b0d2e18b214acfdf074e0e6c4f5896b14363a6483e82ab052a28221f2c0830bd21a6c0f786970c6505f607e83e502fa1a8c289889514d61b445348a4308e211dc52788db01ba12e45928eac87cb144c28a8a6082fb05f404185d90a6203f435186a10a2614545308a4307ca12fc75b8f27040207e41048a09125e3ab420c8ea70bfa17ec2fc80c513d629b4535896b06a2132c31743e582fa144c07e86a3148614b4527847311b603747568427001e0f620bec0830bb203f4351869f02fa10543fb84e72072080404185fb0bfa14548078a67149a25a44f484f307522e1a0bec45b02fa3ab207ec7f714f6020c289851107ca225420f80fd07da115452184930a6615e420b8a4f08e6236c74786631e0a3abc7f940fd94f6020c25080fc883f144c1f2889514f6020c20f8af708b61764789441f87ca107c2898a7b01061a6c28886971486115c2fe85fb0bf2175431a89eb14da29ac49784cb1f8a28b41db87910d75115e1f28513112a3c4c1f2851314f60fb420f88950a223ab410786bb0c363fcc299441f94f6020c35486ab1d5a082425084be87cb29ec1f2849115510f9653d841507ca080c22c8fad09850f9620a841f14f6020c25c84570bae0f9222bc511010629ec3ca84b908ad1e562ec84e7040208143ca8eec94f7020c28985110a2a298444887f714f6299c2fd864f1e263e8c20f8533158611842a78a890d752b0e28a808314f6299c2898a610fee193c10184a109cd29ee28a87f714f6298c549c5130a2a29845498415149a11c45204a938a2614545308a93010529ee3fb85150a2629840418a7b12d206a4561814903c6144c28a8a6103f6089474f88d9149a11cc5204ac391223e0c0d48aa10cbe15543034aaf86c63aca550c6530a66107c2744a7b8fee145453d85150a2629840418b8709e6293420a8a9389422aa2540cfd3005e03fc78f4a7b874e0a8c51547f7894e020a3d4c1b30cb60e4232bc36d1e7518ce1e484dda02618b2261c0dd041e082428886bb09860fb427586528987130c26e845a89d722244438473104d12e62db83ed08c11116222801c89273bb42ec85d5041612fa0d6c1ad00410d161b581928107020c28b8515068a295c4468a3d092612e4275866309f6124431184998ca61264299841b09c513ae27583fd08062a4a275cb9507fe2a8225cc517068a124c28a8a571f8e020a24cc49909d5124e28b83450a2a295c2a38493097213ae30f90708973145c1a2888d0a2a295c04183f70ca614cc006849307b2106c31944938922020a1a2c083068a124424944978b664222249c083092610541a28497093a2b4224bc0830926105428a8a410a8e0fe402984968927145425c8a40868b020c28a83451482124c20a84b98f522932249c515068a2904041849309d6080c24bc4971d59124e0418aa90a2a0d1452086ab1d5a037446c84730cad0d1604180fd068a1ac435584551fa212fa1a2c0fd07da020c24982091d5a105425c83450ca512e607e84930972020c1048ead082a0d143fb8415147205944918aeb1d1e198c81d90b712c223440528ac3155e05dc53d47f78a22082c35d8e8f0cc642dc2e58fe8892703f41f68083097e1aa430f817d1d5a115e20f841507cb14cc1a2c01307b105f6101845709d5020e041851309261454530851714b203f41f683e48107144c249851514c2145c52c80fd07da020c0be84bf0c3615720bec513112a1454530851714b20fb47818511041612e478786bb0d9a155a07ec4bd0976082435884608107) (q (ReplayFast.packedGroup 6 0x188e064859f0c45195e08e82e50cad2a962d080c90c452a4e0a183088caf08ec32b8d789513371c6bc826118bd0e560d9839484cf010c02e826683bb07740488f6894f729244b084f1148504e63618139078529de018828294d3195432c88ae94bb141c3474841902e20e40338840820f14fc0834a5984c225124eac40307fa31921d0c3a113a9295e6df8431193d28d610d821911910e5611d82390cb60e52516c21b0432208250ec6d31d650ebe1d7819d202d286e32885070ee1284e30e832c93ff19447a549f984fa3e324e8c21f217d27361a6835913dd26ee06481e693630e9c33041058ba6041223fc47f0915265610d819d03952636043856b04e525ae52e8614853f0a7c03d474d840e1aea15cc61d06510416082837905721d3479147879d8e1e1c5984951834e0e324a6c22f005a021c7be46bf85ea0bcc69d46858d7e1a124a2c0290a6e3b74122439185760ca419386a90721250e3658f0a84ab14fc12a46eb8dd6195a1e7c227079d24fe2d9845a926f0aec195491985ea3582488c3651f291afe1d386fa8d0b1bec35f8ff685bb0b7417a865685bb0b7467382df19b10b7616e82f71ac519fe342867f0d75132e4ed84cb1205153e15d8374893f153c313849e86c30d844be486787363f5203ac07520a5203604c8428811b0234833435186a225d22f2c6270bc91fe669d8ce505c634023fbc2ef05ce397a2ccc5990a651fc630d90928fbb247c1cf89108f770ea450947b9810e02a231ac6350a651ebe1bc901504e51e5630d84be86870d0c4dd46738ce61f742e047918c4e418a3afc39f055a3edc3af8faa8ebb05ec5a34753807e098c3dc47138a52155a375c2e305ea0be467d46578cae0b841798e008caf348416d8d0289871874889415182a21bac7fe42ff87323c42127c6d30cad078e5c181fd040a130c574824f03c60bfc0e184a71791078e25381e285ff1c4c17f89488e27130c57482f3162d1bee4a186bf12ba2542127c4c315d20bfc1dc83bb077a2f4417b8b17005e14e438982490e4a1cac39787cd0df62f343368ec3139a219c4e289af177226c45af80ff0ba20de412746fb89862ba45e882f70e260a0437d4713962e130c5748bd105ee1abc353865f0d161c4c24e8bb88df7130c57482ff077207f410283b7128a2b02261cb17095a130c37d424f849e2d42261cbd107720bfc1dd8fb516be0b6c18986af0d4e0ef426184a91791130e29c84ed0cde1eac34589c5135e1fb41268ff885ff0c4c105820f03fa081416884c316be26c45dc875317922e0c3ae8ae905f60bfc58b8b7317a2097c3d585391ff21fb23aecb1709862d7c4d88bb90ea62f245c181c302020b44189820b041e07f4102802f02521c34387872b0fd61eac5e8900316e6097c7e947539706129c5e884c316be26c45dc82d10ea62f3433684a915d22c5c389c5cf0e251d4e3b084a717a2130c5af89b117722b042548ae900563d1c386872b0f662c5a389c539005e3fc42fa44c3962e0aac389875d179207f45c1875316a20de41dc8205077a2ba40f181c3098624fa3aec4ad17921a9c5c1875316a20de435783b917a21a2c3378a1c8ea71d4c016827d15811d4e1de83b916722e9c13f8bcd17060aac1688eb117921c4e25384a906151bee2518bb88df30ab46f846df8bbe0b3a34dc5cf020228d22c6c563085e16321d9c3b302a21c1a1c8c20107211986361819d09e23e4a145c5a7049a198414546978da62aba332c1a90a0a3bec14081e48cc31d5c18b46098a6e1822319c5270a5a0b3480d42b7820a0ada317c571084d18b648c89f9066e2742311c2390505182601687ba8bfb333466a84311cf5175e29385588bab14ac2ac45b98a5e168a2c4c239221114f67d98a271eb50cae30e832a8a2f0af419344db8a8e1572261c31307720eec49b824d129902b601581bf015912e61dc83bb05f60b1a25ac21f0442228a24cc16307761aec7b1832f06ba0e2479f4493896a1a22248c5650b1902260448b1c890b08cc04286d688b31bec093410784622632044c107011214742418b9908b22a9407a8fd88907146c28e81ac88b3022434e8bad08a60ffc22bc51d1479108e2a4855a820f041c29b85c917b1041e2df80890d3a2eb40838423154a00a412287290fa617245ec85631019108e044810708461a745d6851d03722e6422989948847022434e8bad0ec22f642b181070b7e3a3c21585890fb2108c3978aa500520912083c51b0a3a041c2118aa504c20ffc3ae442383722e641fe8bca820f172404485bf0d3a2eb401c8bd9085e158c2c487d10db21dcc0838aa5037203d45cc807b08a601343788b44820f022434e8bad0a3614741308b4507f62e642298b3104fa2d52044c51d01122a94564802d208e2e64331810715922eb4043842b08a6113c21180a90dea1dcc598827f16a9108e28e80eb02af17247ec410781122a94564802d0cc610ac01a851d208e2e641e8822f0a32101c333860916aa2f6404285370aca108c7ae84590b7e3b1c3e887d70e6e1bf413980a9015a03ac0cd84b100f640cc01e86490dae136c22b82af02ae120c08387ae88b3199c5aa860917b2159429b8ac9010a0224552802d0cc610ac28e904717320f44117851b0a32156c7ec85270a5214ec2a480eb08522d14054801b008a1bd424d83e10dae1c842428bbe8847) (ReplayFast.packedGroup 6 0xa942ce82831bd6027c84f85370856162c3ec872f051220e4121819b15510a2611c801915de13dc6194273847608e400f8f5310e9085e2d08216838f181418240a589e23eea033c5150a26223a02fc3330df1007e44e8067003e0304052895100be20f40e38871073e230c42f41c7874a0e6c1c6405f80ce007c4a882a5042e160444085890d860a2444c876b0b4e1f6c85d401f80ce02944a88589050a08e415486230b3e20f4141809f003e20fc42288170d86033c11083c70eda1c1442080ee803f22744a8888112a228b40528589050a0aa4033862310a208e42cf8283013e20f4215801f110a19843b6870500be207c06780ef15de15ac04583ab0dce09ca02fc8850eca1d6c3b687050e3219844a88a2d07a61624116819b0c2a3de40e3808b0756209c07f8783019e03bc030805f0db90ece21783c30502198c1d943c3847207262e4828280cf019c00f80a512a21624142852f04720f0c15485a3050602f441e840910ae21244268839085a0722204c9510b120a1415482390a5e168c14180bd107a03d41d9842f11110ece1d98c5c87872274052801f054a214411c86c30b920a0c04f887507360a243b687670e0a1f3c44483c3085e3f5200fc0a5003e019c44e839b10e90e36461885c80cf2544440401f92a2220444e801f0d860a243b687670e0a1f3c0338851071a027c42180c9017a0a041e1c589104e2224067822101de10dc1d9c2371aed0e3e1119102871b007c421823905061b0c14487670f9e019c42884ed047614bc11b8e97071e0a942d1838d065e18742ea438d8b1208dc436824d07190e561a983470676211c09d882e871f08e414189510b120a142e482a8851308ec11b83c70786087c198885112fa20ca033c6c3003e029411c80670cf216041418843019202f427540678c8e21d200fc0a5003e066c43a401f92a2227400f876d00cd007e4a8889d003e1d6c3b28067910a220200fc951014a06dc41e889d110221d444287670f9e18547bc85890c8e086c36187050e3208e40e484f310a2222400f86750b020a0c04f80c1104e033c0778067110d007e0e484f3111206dc00f8237002617a4335828910c60ab417185ed0cae21b444d8cdd09860532144c5e90436162411d8239061604740e3809f0506167c1c7889905121f8a1c7c237071b11046df42178b120a1411c8feb0505072644287670f9e1b0c0cd823910ce19dc7c940a5814a2272069c7d10b19029611d8239071a069c421858912a208ec11c838d034e085c2048b250e2e09341c78643072a08dc1d3887f09e2034c0e482830766111426c8c8d0892029226cc23b046e08e426c8c9b193232842b5808b0e7612a463e44d9874e162401680a50b3e136444186fd0b4e1b0439687b30ce50296297887b0b460294152882089b316241428237047210ac2cf82a901d62cfc05480871b411116298852f0a5611121d9c239074e0e5443f84f10b1208ec1c681a708122c9438b824d06ee14c429782370a56368c6a58ca513fa021401683b30e4a1cb439b86fd131a3cc43e18dcb0b521ec400e874508561fd405443b3846e352c652802d0f6612b46eb41c985020e5411d8237047235346d78da51baa07246e6856b01161cec2548cee81a70e544a883a710fe13c41d48b25047608e41c681a70e2e160433682830766034c51682a50182220c2c1887a876708dc11c8da3094e369a069c23701a6352c2538d4e839314c4297852b0391034e2b282390b020a0c04f823b046e14dc0698dad094e36c20e4c4470039034e1ca895110fe144c11d8239071a06641c7864306ee162428f84d90f6a1c6c0e4873b005e03fc06982490766301a28fc5d30a3e1d3a38bc869074e20ea204c84b074e20e210bc9510b12102410b824d0e2d102611d8239071a069c1c78643164a0e54434886b081220ea38bc23b04720e340d3838f0c860e54425884f1072102610d84f10cc219dc7bb4217847608e41c681a7108608dc11c823b071a080c1c786ab0c860e544a885310a5e14ac10b8dc50e2e370c3d6887f089221ec00e8dbf08123ab443e47ad84363dda38bc3950e2d085e1ca82170e2f13c444a421792a20e5411d8239071a1604141809f0332085c43f86c32219085e4a8823b04720e3c1c685810506027c10186ab0b12198410b87170e821eb45ba87c310fa101c7564217813e06640e681cf042e28b408e883101ea3c924a8c2a112a12c7611d823716392c9611d823704720e3c1c686a920b919de2c08676963b0d8c15c4361847608dc1b04aef846e08e46cf82611aa12546151889d15de254458bc86315ef216c2ea4951847608e41cf83a910ea25444214aef904e006411b801305462bdc5758c2900ee093c2ea4aeb904e2bdc42885890476006411b8013049a2bac4368aef18352bde428852b00c620cc127855895d721442c4823b003208dc009824d04be09844368aeb15df0d8403b4aeb8a56310c1b1855892fb0cec4be886c95d3098c6a44ac98a0e43ca42dc23b06d22b2242cc23b046e1e4442c835d06be438a42cc23b046e1e444be82b921c520de4be82b9106d211e423833b10b505960b2910e8b13216414e85889593180c1824ac390860e6443a4589958621642c48899111a11bc4134ac385362162560c49b095d2abe64e8c8f04c22faa2c4c0e70b761622554c2e1038d))) (q (q (ReplayFast.packedGroup 6 0x10b423441bb8376119a234c46908720a0455d4469886e10b45d844678a321474784843708722b32232c5070bfe260a222c32d065e0d74166439b87ae421403e4103820623941cd88e68813164c29943db8b4243c21e1c51921ba1804365864f0d0e1aec2ca9116868b050c1a243bfa01e41921dac0e101ca05021d9c15b059d0a1e143816909790e5631e8c148707252427889ea825704ac197437f8c9e14020cec61b0c8102960ce80a486fb032478c437b9d46063a172c50303520b921b0c057200d0c5e0d9865b20f50c567cc81e085ff089405f8509034a0782172c2251da10ace6bc82e51ab10ac627f81a9071d0ab67e585ff1e1a408c76f428b944e117c02c4289888215c42a383d9001a003c1fb83f9084e11543c686531d7a1aec2ab86cb02a90a1e25d8fb30c3e0b2a139c29d167109be3bd83e884db14ac2a4854700b60082120ca690ca606d211fc9ff038e06d2038c02700e108f630e9050847717741c682f915b508d62fa85230ffd08ce7ff9011153d08b6017838c844f00ac3bf421989e236e210bc2a500f507c607f85d1046907b6102874c839b0efc34241c78c9e42ba0cdce93223505fe1af893681970244065415982ce145a0aac4410cd1054608684b881bf0a142c480de814f00ac05340ef88ca3a42067c02d048101de2da87a680cf08cc39f401f872e257200ec01f00ee142c06e801f00ee214406788890a6214ac29786cd0b3a3bec00e80670766019c72a84371ca5037677a80cf80ee2a9400f406780ce033c00f823900ee02f414185a1054a437406a889908ce222206ac0dd1d59033e00f823900ee02f414185a10a6214bc2958d57003a020e28281ee80cf214406a888104e608ec11b839700ce0cc41a98355106e0cc403b823b108e0e54181406784e60e5c41382210b12033c00f80830d9a01dc298852f0a5608e40a8806710da09342ce82831df6027c00e888910c60554077805d00c611a4419888d044604ec2d98f651d59055611087010e061d043b587f50d2a0f22033c08304e60e5c4138151003e1b3403b859d1df6019c0d0889482a3188c03b4067847608dc3c880670a6214bc295801d111208ec11b87910442162406783b510c6216444881510dd21c1c23487650f4a22341e485b308b61a4c1ed4151847608dc3c88891029e054c193835d10650356151808381aa020c2c4823b0472007c7a9881f10ee01dc11386cf050a280c23a88728107035457b801f00ee03541e783310d9e089c3328589076a08ec11b8151010620a44298897019e144c0d0815510de1e4434b83611126227c41a84c902a60874031817e82ab162411d82370a560562041c0d5003e01dc1e786cf044e19940a88589047608dc2958083103220943248155103a0566156824d1a7e0bd477e8db082ab01dc00f86cf044e199441285130b12169c1e78331076a08ec11b87910d2e0d84411882b102a132430586c50e71020e2c48077050a007c06a82270d9e054450180830c521752041c08308ea222a041c077003e1b3c113866501061a5c43640838b12033c298852b0a5e007400f8077079e0cc41568083033621441568589076a08ec11682370472093477b8b2d1b3a34fc6d587430e8e09bc136837b047e08f41e9875503ea0c5c0ac81550c26183c75c419b8b12033c00f8077079e0cc40f6821d0336093477b87570629066e42a824f1059020e30681c70106066a0e3c5890c920df4145884e8337183436285890b4e0ed43e587590e9207c423a884c82a3162440d8865003e01dc06a82270d9e0a14501847510c103562c48285055101de11d8239003e3d4c2c483b5046e085c03b819b01aa0a8443a884310a2209c1bd837904320e7412680cf10c62cb442d88791136054441940d581aa22020cdc0d500ee08ec11c801f1ea621d4421886d11020e74431835b038d035603b823b0472007c7a98ac280ef066c43682170b1208ec11c801f1ea621d413681cd050e09bc409865f003208b411b8013050221441268da91a82371415982b1055a14dc43180d5185203d403b909f104e21e421588811da60cec2d58f0681ab14dc2c4824d045a00a412487250e521b5c39087d301aa01042d586130b0e3bdc3a48540850f162411b8c9f049a21420e6c01f0b1208dc11c809f050616844448851049a10e452b8dc309fa11120cdc217047608e400f8f530b120a2444088751086086c1e18827054a22642d386c905fe1db43b7819b013e0a0c2c087e283370e0c444823b046e1e444488515043608e400f8f5310ea066c2c483b5218213b427788950c9e1dc444d860b0f960dfc6d48cab050e0a040e643c3851222044218383111208e400f80eb213e0a0c2ce847511310e0e11d82370f22224428a821b0472007c7a98875033616242d08283013e030441380cf039a1db488383c10d8e0cc415c889a839b007c2c483b5047608dc38c81f5039a053c19784ed1f110a2658e82a30ba9071e00f823b038d085e10b82a3042e08ec11c801f1ea60a8443a884305120e7458b4289846e08e45758d9e842f220413982170732210a10bc2730b120a1411b82391b3e354442188510336086c577825f18660f043b687650e321d6c14483830552085c44c869901ea22243f1843b19510e7e016838d85c63fd210bc217003d0a2611c8d510476377400f865f0b7e) (ReplayFast.packedGroup 6 0x146c28c90910615054e276815318010a3e28a80a704962c9c4018379164219ac147437981a2110420f428f87c61454053824b10062c641bc824715ae13b42578573160603fc59383b101a20f5c356820d0d4a07fc3438b21051e201c7f087eb0f461c3c4048a868a2b141405343e3814e0f8c282c5490c7a15721f1c4ed06f212bc240846886f32c64053824b1006128c3e28b15150e12cc200871e842f0de428f40a7842e2c6410b83e303722c3405384a1162a12cc1fe871e87c7085c053820d0a3607fc58c84ad031e18f479642178a0a085c1f18b41154609844cb4505842e0f8c053863d1fe6157c2508483172e146428e84ef08520054281c2a509ed085e1f18483014e18f428d85191e5a140c0c48ff30abe128428282171726144626a8a428a0b13b40ff820718722b9c277869d03c2302c55f4503841a07fc256818e87c7029c31e822f01a210ac25684a10906140c5a08aed177a2e5c022802f07aa04042828bab0cce1a745a98ac5010a07041f1450589062e5c20384d50a0a146c28c851d13420f744d2450581a213b428c851d04c2157c55185c9089e03d481945038906029c25084ad0c7a083428d81ff0a323cb40c78ff30abe140c1fe8b9309aa1fcc2628a608a070ff410bc05d01a20f5c28c851d0f9210a400a821689b30a5c15443eb89660faa233c51914f504a601685dc821f062403f40a7814e043c06884ed0a3614643b0844102521364848846688d3146428d8467063211a457344d985a203441eb842b0a321474251841f09de0ffc1fe84c9158a2eac55184d9005a021c2298189081e40cc532878901d606dc3a8412981a2043c2208761014e04a425185190a3a107c27783fd16822b145d58bbd09b20114016808708a61b844f182fb16c113be28d845708a62eac5d2842d8966290220fc51d16222c6411dc45307fa28f2094c10f0252029c3b081ff042203ec276820703c208ec55183fd083d08ee276820701a21d840ff81e1088208ec200841f81a2146428e8fd90b3629ea11dc4ed040e07fc0f0851d15da2b145d583ff0382114c4af41a1848e2a8a094c10f0ec2029c11d81290b92157c314824709da12bc2b98aed158a07040d0424787fa276a11dc4ed0a36146487285c90ab614a456041298b924452053c10f01a213b4106851b03fe081c28c84830ec211045d08b0d166e2adc5c8802d010e029c1308a950b92157c2ad8529025208ec57084af03c2070424d89491fc2439211dca9501a20f5c28c84a303122e4c27784d50dc227ac17d8b5a82530bd45bd40a78906146405382f915c2128c5c984d51351029e55b802d0a72091c396872b0e1e1bf43e680a709462e4c3d58b7a814f2adc068842b09da07fc103851d15c207840e080a712c211b44b3410f885a043c2418ba0821f10b408781290d4a1ab4276868701a210ac29c848315c22e74251866b17262e5c2e7823b0bde1f943f387730f2e1f4c2808b9109aa00262098009083d1406333869d169e3ffc55b44b98a720b8c865442d82520fd628d83f515e6128c5e1842d179d0fd635286ad09da1a1c28d83f515f22f542518bc7085b12cc1fe8a4087eb19ac1e2c51b14ce292428e83dd14bd0a3e539823b8a36299c2628a48821f04a457e8ad7164e2c84335810f0a6a0344215842d047608c4147412981a210ac0948b2715fa2c8429a82310cd608ec1d883c516220fd4586828f87a20a3a1e2cb27076208c459084b907890ec62e785d107622c5225cc53f085b120c58643c587a608ec59385350e3a1c843ce87e5186a201c58a8573085908ee2b185651622199c5804129825214dc29c8be28253047411d83c50ae6119c2b98b6d01fe00bc06882490e5a1c3c5ea8127025205cc0bb81c115562b4c060807e878b04741e2423b823a13b411d8481095d08ee17c802f04762cf45a48573165e17447f8880684770be401780d1085608ec33584b9100e17dc29186290abe16fc2c284fd9fde1f62277c03d008a01f454a44b985f200bc7f8423b85f200bc08e8bc3097215cc07f85d104762f3c06884ed0a36146428e8629070240147f9812709361c2400d86d90852113c2418b9d08862ec4269c3fd13e512e628d851916ce0c645e1410f8b9a173c0878b14878b13b425743b18ae62c0a147c53f1da507d609287110fb106ee0bb8179151d06865ea8b1916c214e401780ff0ba240220a9c66b0cde2e22068c1bb09da1ab40ff820701a228640a984b913f207920a9c6ad0d4a081c79b827f0d1903460dd84d313be147452581a111aa054c28d81bb149a134c4ef81a111aa0344529860b0a32293c32483b10a3a292c28885ad09fa0a8c512839704420d2c3638fdb0789068628c8a4f0c921474525851b149a083435982a505360a8452889b5144a26742d280d7072e1b241a38faf07be28143b287410eb60a3c7dc8ef081a306ec28e8a4b01a2054e4da829d09dd03460dd851d1496034428c8a4f03420ec426989df0a36293428885ad09fa0a8c512899d072e08841a383c11e0e1db4125824d03ea28140a984c3124d13f60dd851d149613be2378a5089a713b40ff82070ad2134c25c44eb978e0b8c5ae44c989922f5226ccbab09aa2ef2264c2e316c112e60dd851914aa293c278896488d32f1c17c8b1488cf10b457c8ad705c62b6a216cc6316da0b8459341bb8376)) (q (ReplayFast.packedGroup 6 0x10122b4d119221e15722a0c8b508da268a298c5070cc514be7e480fa831b07ec0c6451f8776058c10942b38dd60acc66e451d8f4e440228dc0f901e6026c325807500fa0fec0d9829b04f514664d5899708d622d43d389a28a2f1e3483440df81be0a5a28ac05500a2084a1b0c7e90b450cfe19c897313de0cfc4ba408981120d82156c08905590a2604482888a0b02242f045018112412a046c089011913be044867e89d7022436f41f3811207ca24cc089093113260448f3889630224885411f8112047a255c0891dd912960448ef889070224875446981123afa233c0891ef5115e044903c885b022478e40478112011a20fc0890bbd10260448fc2822f022408b43fb81123b2a1fbc0890ff50fd60448f4483b302240ec43e381123c321f0c0891e1d0f160448eae87630224777410b8112042a1c0c0890d75084e044821286f3022408f9048862b00cc40241ffa22e19020e9c08903a6412a0dcc08906c20fda068c0d101ea312c6db83ff051638b2068cd6b0a6e38d40688e2d07fe114c625807b0092117446e827d0b7e1e1c6f340d1851636dc01890fc818b022411281a701f6084c0f081090629029e0268f548113029c04481ff1372029c0448379089610fc06880c5163103461d88379014e022425480d10702112c0dc82a509610ec61bc80a7011212a4068838108960f840dcc1ff037212cc5ce8ab715c2409c5bd40d18702029c0448379087e07fc0dc80d10a3614745d08253176d0e06053808901a20e0424e8bc68703029c044849d014e02241bc843f089610ac0ff805d17862e944008abf08a6158c20887730fa23b545c043798cc607fa16ac2a503350a7e7ae802d09550846294855a818b031416a8bce83ff0a7c58c80a7011208440ff8379062203ea1bcc0c5014e022428e8fd9033617245e78311087e0b56562860917550a7e14f82d5150e14e40538089095212745418a9d005e173c0808379091612cc2418a9486f304042e780c50f3e1e5c38887e5024e0e042f942d5814e02242538aaa853f100c16a809f042207fc14f42d58806115c16a80a7011208440ff851d08a60de455d80fb087e066a1bcc0a70622022216ac483014e022416a831188963a3a16ac403042207fc55b829f81f603b4468428f918e229c46942558546157a116c26104890836229826e818b03441068b27171e0bcc0628af8841b083458482f9018a2b7a106c2f505ee031456b420788020a3a0ddc00d1f49034605384a70111031605384a90111029e0538211041a07fc103848303762dcc5b783fd0d66029c352851b040e084410681ff03762dcc06281911e5a19043018fcb15ba120c5b780d109da146423389db03c22c141708b590632110c27740c5814e120c0dd8b6f040e084410681ff16e6031459986b3065a1a9411682550c82129474d8b7116b20a3e25983eb165223ea12ac22d014e06ec1038211041a07fc5b9851b1e5a05cc188855f0b920a3a116c0a7090606ec5b78207042208340ff83fd16e506ee12a822d07fa031412a81bb053e029c359820d065a146c1888fcb1e5a0b5487a89f68623119c09e8922845b06ec12a80c509062cdc586825f045a0b5628d8392853f029c35986a50a3605cc7f18f2c8377095424180a709da083428d81ff040e1acc0c88f2d1f960a7c0bc81bb02f62a0c03f80f503c20f1214fc6b3014e146c12a81ff041a06447968fcb0906034427682070a32135c0f0829f161a110c20f429f89da081c0ff86b3014e146c10681911e5a3f2c28c84d703c2034435286410c06240c17682d515c22b6c18c844307fa13ba12ac0c509062e5c5a0829f15da2c6412f82ed04aa2f3c2e480a70d4a1acc2af86410c0625e212acaed05da00bc12f851b0a3214dc86387250e6209541888b6106322ef40808c1303862e1214fc11d09062e5c05386b30d4a12b432083f50b92157a147c4ed0d5a1a94256868683772e5c0bc8ae083430cdc4fd415382a60d341a3891682a723cc1a4898a818b15242ad824b090603140dd81a102a506ee0268f61006a0a7a062cf4f0d66029c35286410c063f2c125848301a2084410681ff040e119c4ed80c5051e06443d1815303762dcc58c82ed15d90a3e7a7822d814e1a943598fe283770684053820d03fe0654352851b0d663cb4320860313b6248c5208997037612cc1a68add094a2dc20d0c3fd07fe2a8a0a9c0a7041a07fc0ca8b6f0f8e2a2c0bd84031245029e05385490ab6172414781530a36147405383fb0a0a2e8429c83790c5214645ce866b03421f543e685ef0972173c5ad8319172506860a9851b0a3a029c1fd850517422e7433585490ab616fc147853901a210ac2c285010ac62e420a9c0a7045a1f140a983b113b60ffc0d043b1814e141411687c5051e0f8c55183b107fa10221f1c3e307fe102628e8519014e0c741168e9d0a5a152481280150852128c27743e3845a128c0538505051e146c26484eb080210b21d8caab05c62a321bccf4f014d08b60a9820d03fe0de40c780a709da146c7a786290c7a12bc2408469045a276c48184c713d108b614784ed095e15cc5ea8aed045a2d821bcc0a701a207fc77383d70f4624447a74153814e3d3c05386030d6615241d8823701a21ab42ad837905f6128c0a985e708110de63018378878b0ff423343b189da15a41e2437989da) (ReplayFast.packedGroup 6 0x45c51a896f12d222ac85184c50c61017e7ec85cb0166157403f8009009602bc256819103fa115c111822b03ee08542509047009a00d42a2880f1fe6172400b80150cc610ac02e829d0262181432880e3010209ec141842901a225845008a1f142a276c1d1805e81a31504851815f141a044c1fe80d11c85044e6da8e1d049a253a057d0470012012c2b4804d006a02cc2ae8545101e40147ec85c50b96172403f8017015e2a4c18384a3027a061421681f30b5207b434384e703c6045c079903302260e4a0c2c07f060e061409e80350012005400b8fd90b92172c05990050aba1514026880f015e2a4c02e86af094a0a8c14e823f04de04c2183c0350012005c03f8fd90b9602cc802855d0a8a01344079047009615a402e8191095e08540fe822b0446126c22b864f05ff0a7409840af815e0b2a137c2d3146a252210cc4e1085102ce7ec85c50b9201fc004804d00960064331805d098615540598191042a07f41158223053a0604098c13101e5060623283e08263197c08b85412146057c852824d0261057e4db846d117104c6361833b024743841e44117a0e6265c4688a01147a26cc7eb824d0b5a0cec78340b39fb2172c256864121f202ca089c11311ae230445e88d911720f7412683351b69044e2368fa7136e27944b3824d066a0862079ca4914be11b447040b38012006488b807f027a3f642e285c90cc602cc14180cb0afd02ce2be827d089d01f61c5827a80eb0ee45348380800b158c1e985350be61f943f587e70e421bf43e9800504623b548148c9e8013160c2a2803500fa411c0048fb10946048c0af866309ee14ac17f859b060e15242a185290a4e08a4075805d00ea17242af85b50986161c08981e906620b7428c8a2904d21cd43b583df21b60f0203ac0f501d610ac227807516462ac458d8b1f16762bfc56a866b0a6a42d203ac0f300fa08a408b851b01650026004812302be166c2c1852b0a4e13dc01a807d0cc62c4c07a80f3026201d2004c4810262048c0af8009163612042cd85830a56149c27b803500fa198c07a80f300eb113c03a880d0301002600483d10246057c01a866309ee160c295859b0a76149c1cd80f504dd0e6e2408131824600d403e85830b360c1c2a485290b92157c2da84c3026212ba137c48100fa10ac22780f300ea10a4325809903020c4c57f8231163e159459181898b9e09ba0c0c469095d01d607e84e7083a1abc03a40098246057c01a866309ee01f42c1852b05fe166c18385450a9214ec293904708562c2c6c28d811a8608c40048d7b088611046488d83073635f41ea85cf04de159428d8d528013350c1188d811b0a00d433184f700fa0bfc21580091b061d84648839b1afa1354585807d045212bc0c481410302203c6b387fd1352282419a89ea8737128c66f8fb11afe07044b0894912d215cc26281e9098625ba004c3d3080e36042b180091afa3ec413785d11ab6241c78b831884df14d433587230e421f4c3f28585153e16fc82c40098a6a158c1e984d50b9e1c8c29287830eea0022091c15f006a198c27b807d0b0614ac17f859b060e15142a4853b02e603ac82389b9093a12a4225843f0736178409185ee841b083411382531b29089e12981078ac604041e98d49192a365c043802b0b9e14d4083420d87a636446c68d8f1a8e114c29a83fd0ac608c4022826f13ae17ac51f4123844e048c1068c930bbe363a106c20d1b2a0ff425989d8841b04041e9856308b2325c64a8c8d0b9e14d41fe8231008a083222cc02b08b240a2113c3d31b0a32446c18d7d1a86173c29a802b2052158c1188f748247114c11383fd12be28ec09184b319261dfc6c745ef9b12361c6c58d451af60fae1fe84b30202173c59583ea844f32541138d948bc333846728ce304a6337a2efc02b0bab114c3bf415f89ee0a940af85b48ba71b2c7e5837f0d0e06243578379095d16d618385ab93b6279423589ec81673f24010849b016603f420e809c8b0f0db43698640854f0a9c84c81ae854f165484c8e22835f276c2ca816587fa38720afc03509ee01f42c1859b060e15142a485290452059429884a9035e203c0c8815f05961baa0d7c07d0b0e157c153855f00fa060c0d783708b530edc36a84568b0f060c2a285490a8614a4261863f0b0e0e041dc82c90dd5161e29482290d5e1bac165811501e6084a089d0f9022504c60c4813085ff04f417f416582ca166c18385830a8a152401a807d208e06247d884af0b0e130c0f486ea8b0f00d403e81830312150c27b82290abe16ac1dd85870b5116ae15383708b5300d40d7c3bb035d05962cd83070b0615142a4852b0a5213dc01a807d208e198c40785030452059487c8113026304c416582d2822712bc0c8811309360804751841d09d1166e18385830a92150c295852909ee00d403e82290cc612b425084a7054a157c261863d0bfe0644100820b02be3a8c1e282cb0b12407c78d45958a3228a44ed833b138611ac4df45938a320d1c5144589883a1392183c4f7060e180c281c2a50abd0c1e27b80350b0614ac03e81430a9214a411485030abe44542618fe121f23a8c0af8f49059e0c1a0d7c5450a5608a4079842d04263aec78d81ab835e06aa2c3c6630d9a166c298837f095e03cc1bc4583a00213da2b9c3fd19f9147624b80350a3910161ee8f6d0efa))))) (q (q (q (ReplayFast.packedGroup 6 0x12cc08b853704921c943cb8c170916173c706415f86ee382c73e8a3720321f02087c107005e04041e8837704a6019c29b8249129a1c9466b8caf0e9628da083c5e102be043c0898d94818b061467e817f04a6019c06281070ff106261c28282830b057c0c28d3105e6395a0c2c2f505f2345a0bfc18902fe06142f082f51a31062669a8d9105e6396a0c2c2d105f2351c29f820c82ff34ac17c8d8682bf17bc2f041138226094c66541179a5e373474083eb1cc9044e1ea82531ce6349c6c1853902022532087c2271b0a32448138d7081f3321c3048d2a81eb182466484d31945031635f8d1b01030be472f40679a723a2466a8e7b1d06365408083d30a720be44a640058012001403383fa80e7107c16540678012013407c807f0316019c11582150cc6017c284853100ba0bfc7ec40679ec6130c2a2855c800b411c004804b00be15a4331843f0a12112c254849d0a6226e4253842b00ba0edc1de83bb0226078c35383bb0d6a0edc026904700ba03ac0398f2d0c5219041b782d120020a9429d8067010203140028acf15ea06fc0af40c587760edc55e815f037e2b92002c5cf000a094c5cd408197662b8c55c8ba3204e2eba033cb7d16f2094c5bf405f8012006400a9047006a017c03980f900ce0fec35a8081215a078a040c05f054a0204004862900be03e403383fb07720eec1db80f5002e198c2ad8529059e03140f783db21320b441858b0717162ad4251802d0311031602f80f90012019c1fd83bb076e020435386b500e60dbc3204081a08e002402f80f900ce0fec1dc83bb076e03d407580d1002e12b431e86030bf217fc0f082cb054a043c08b406780be03d407c800900e603ac068804d0096005c00c8015208e198c01a805d040a019c2568569010218f430183c50c6e17e431d85ff101e0b2c062817f0b92113c2bc88ae82ff034477f81178b56164c85540c5802a02040f38eff018a28a42d583a302bd043e0e68a28818b005c00c80150aaa0902040c2050aba3fcc2af85450b92113c10c842c80cf017c07a80f9001201cc0258049208e198c01a8081094615a4087855f0ab618a429481170882019c06281490012156c2a2855f208e012c2b4807301a2013400b80150cc600d402e818505f6203c3208fcb0da6057c0bf8a28830b157c102831b060a0da41f18a29030a06d432790b2830b28a450d815f02ff0e9c839816594be11ac538415fa0e6072c098c46b12cd03161028501081206a43b180c5026216ac17a82db1c1a381c1298e16826304c40af89db13ca0ff42298e7482bf0bd416d8e1082633814664839f1cd503160af80c51abe35f46c881311b19057e6c48d8b1af63574098c2df048d0316062813105be36141298d96826335841298d5a818b276c4f584d51b020ff46c9406780be002408b86630882043c2ad9047009602042b484a301a203d4024853b0abe081403980eb0096006400a904700ba14640d78377018a06ec1688a1b02fe0a8413f81311cbe37a46b98e591ca214e42e780668263023c51481b30abe081409883e302be135c53d835302c9057e0af8e24826306cc31490f907120cc41e087690e6609a4098818507fa00b453d81891cc106be82380f500e60134025805d054206ba0e5c93114c6296c5228a0b098e10120d7c0eb0a3214a42af8205002e006400a8a29035e06ec0da81cb07861b243618a70835f14a483c876306360dbc7df81af0b2a388a0e5c629002e00540dd81b5011e0b4427183c721f21da4198835f1d3a1ccc1348131030a00b40c48e5f1cb6094c72b4189871a17742e78dfc830b330c6638253198904c67278cc1073e37ea08bc10f0ab6151429d85290a4e157c314805f0102411c00484a3023a08140cc80f500e603ac068804d002e006400a8663085600d402e844f0a3610a47e681a909c206ec22b83e3055a0b4435e86d3101e0b3c0989099022d04c604790990abe18a4075851914520f1c3b4873302be09a40988df71c960e7c65e415f932628a2098c3d101d6099c1348231026232fc65d8cb7194e15940c441319eba0a7c39280850f2e379c6f28c171bb5045e047851914520f1c3b68719022e04c471781cb11c504c64c98de11be632d471985d10465045e4c98e30821f0a9402f40e3898e299a040c05f01ea0344004804b002e00648238663010215142ae855b221e185c88b85c9089e12bc20d849a81a317148444081840a017c0758009009a012c00b90470cc600d4040869f0b96157c2ad910f07c61b4c3658529095e203c24d82e503660b3c18482d3054d020602f80f9040a00240258049208e15a407184ae80bf00240258049208e01fc7ec85cb0b8a017c087818b0ad2020425781310c72034410280e381c60de2068c07f02623f642e58009009201342e2805f0316034404086390cc6411c02585690b92174c82a803500ba12941de811682630024024804d00fe3f642e585c500be062c068810f010212bc823804b0ad2172400b8663006a01742ae90050a8a126c14e837f01c612941db811786fa044e0988a352146088445540e389be07b2068c4c30a3e15742a284988103411c004804b00fe017c2b4818b021e3f642e285cb009a0124331805d0c7a15742a2829d0102126428f40b38ce2162a040c63d200a020430280af85460dc2040c5e90662181c1b389bb0262) (q (ReplayFast.packedGroup 6 0x3d52303c4570a6517de20c8db68b7708ec19640e78b76039a2fac61b07f10a5e07688b281cf039c14b45f3932e23dc26389a68bc7406c79e45d39f66178a143c14b050d106620c85d28bdf36f46b745eb82ce284a28ac5151ea9179e7aa80170c65178e7509057221d154627888da897b028475b8ea1097612f42a890568bc3248c03188d08bbf31343358c4e8ba72ba461045a58b4a1f8a2e3c7f71ae60bac6cb41ef83de3592166cd6b1c460bd4722411182220b32261c4c3147116d6789845a8b5316a451183a912b116b687684468b530e941d189628b370f7c090813085bb3f7450b89dc8057070401542b385ba0aca28ec2010a391656139828289c31684564433b89420f92137c6b104dd044608884e085930454088833b0591164e11984268aeb15d42bc83e30bad147e2ff85a2846715d411943df925624c21eecf130f4d0d9e4f6911d11790d461ef844682a7147c0a98367139d0cfe1ee833f06a20d5c840435186a226422c4c45d08b63f040fd82090d6d16162b685a28b070e1475482ce8aff18947b045738ce20714888456d8a4e156a261c4c3124d153e2a78b388ad7154c3d48b388ad31aac2f38f128a9f1ea4325413192c204c44b6453f83fa077a298cf1308c10e7e1cf90d68a5714b42d1451d83f2077a03ac6d100e9144e200875c888b058c22243af84360eba1b0c56f06c1124629b8490888f147400241b1836216221cac2fd0729077622381dc82d305a43f843f584960fd21d7c513075d14963139050890715b4241451b85e60bd4689415b82b60c6217fc01d05fd11a6049809708d1139e273851b074a0e9c4a4436786a623fa1acc3590a490bc6178855c86b30d9c1a98359146114964c789ad06ae23da28fc15312ed146e4e983a912b5139e4b88a33074627c2272d0771ee1138e08f84be83430684271890306662432271c33d06922702270c1150425137e8148f851d99135e00e8fc889a7135c269439d89be13844e9839d1421138679783a31395137e4ad8f2f12a9135e4c283a707322622269c93d21d224e20e7cf8f039d134648d84c71455132e47484c712d1130e2638a4c87430e844e3401f803e1eea24ccea7097d0bfe60682fe863743bc18d4487812e09ea242c947139e0e9c4ee447d886a3a3c6694459a1de0f8a1a3c34706aa27ba214c65106351076355868c817f3f3c05f804284c7107413282631a81107660d825f18510a7e6028ceb04c2337209fc6a9053d04be09f812f00410f0e1e1840307fe393220dcfe704911066132825f18550fd618983f481b7036406d81408823289c2a3906d07f104e62f686450271101636885c50c7201d21cfc39f122e0d5449241a5803a07940f3803303490f5611d83d481fb03f42724101840a040204ec201013a3a921fdc3bb1d4a00841098115065d05c60b88212834702fc1128f05216e010c07d846703450fae47b898f067a26021eec9cd07ba0d1c1a7891c87bb0f744f743df806a121a1eec35906aa23f21edd11700e90cee1dc821286730ce419d43d5865a153c19743c99d4a3a8c1b943c788863a3a1e1cc5307fa31621e0c45314790e7e1ac83531441022e2b5808b08a61b6c4f9439ba142100c1fe8c1c87173ba4254844e86ff0eec299823b083e406a1bcc4530822134423e43679266246a1a1cf2d211a01643c8433f91da23c41a588f886770cfc4f7835506850cd608188ea86371b3434443098956107c1854191841207ec0c8430784760cba17fc57f0a650bc67a7831a834703640d142e58d621a8c32042ad9dbe0f82153c547223108fe1dc8381076208fa14fc57f0f190a1e09b802084df1aa42bf823a84d3417c4984171802a05c2133c4191d59022604483f884a705dc627424183d20a1a0d0c9d30342246a11fc6550a6508ee31286210a6508ce2bc838082e3006c0b84231883e3a72110c5e30cb905d6110817b02e908ae04980e8844f088c0ef4221980a05e462c417582ea346a10ccc432172388a10ac49d18ad0836365868883e718fc2e38f5083e3088c3cd41ef9c520be468241eba22e0f820c5c6810955060e0c581830425072e1788d78837b03dc0788212836b012483041af9e662cfa0c4cd0d1a0e08ec68441858c220b240b3810e82ff132c4f7415f84f215fa093c65309c5045e3cb873c8227070c338894a805700ac38786fd1dc9043e509832d0a8a155a083c63d0aba0dd41b985451e51040635784e881f314e401781bc81eb070429b81ea813314dc29c8d3c80cf00b43dc405f8c3641c2026c29503fd012e04c809508d1002659f84850de90016004804d0096005c00a803d208e198c02f84a7137214c424e84a9089613ec284843f0ad2001403381b4818b04040df802b206a02aa033c377208e0624062806701ea041c07c8e6d0226399207cc0f91906182469140f98a6e040401782490e4a1cb43a5870f024e05cc03f90010a7603e47338a371c0503e629b83d50ac625345ff8cac81eb35f473480f51a49019e1bb83d100ce03e42f08d8f1a8e36446c38d5f0a7e14d42b181f081f303e407a8e771d0a3344707853901fe253207ac02f0a6e092439286d90e9603d473c90431c1103d630480f5199d03e607c8d3280cf041c087811702be019c3048c8882bf041c12981179a5a34bc6428cff1eba2b6460b410f820e0404017810f02be) (ReplayFast.packedGroup 6 0x2140b980e904ca37e40a2823f003e04d40be408586ea0cfc6fc407d96d23d5c19583631c2e1004700807d0552171422c840505b901f66b18b6901d606f40e98d0305663b82036cf5500aa029c620854904ae08dc5b4807d00da10ac21d8e1b0b9215741b0832b0c3a0f8c0f9848305be16f42b4849d0cd101f67aa80550a92095c2ae835f065501b66b18029079e386c03e8a2700da381c6fc826520d61cb437985131c2d01f61e78e1b050a0a441388dde80db0f3c04f8283144e381c7aa8017001a01b41e78e1b046e01f415485bf010a153c07683ff06f2383203ec54904ae05145b4836307960f3428a807d0b8a3d42042c5c50be101b604f823700ba0a6c1508f55144e381c70b840100da021c0428e0d1bbe15ac700854f1d6a010c114406d802e00f400680db01d6027c6b1802901521bdc377852f00da08940bb81bb1a050f3e2a485c90ab50e862018e1685b311d42068446834b358c70d8e011bbe0a0c53a842b092219c42258e18810706941e7808321ee17fc19f41a58a1643cc041c2d90b3a16843d0807f05020894041862f01de06d40d242d98b3a16840ed8225017a142c16c80fa834b142c0d243898712170c1d084ad21ed181e14e827a8a7f081429f45c381923a3a2c8c6830cfa12ac30343898ec21a5a164c3890591062e366867b0b22170c0c58606881300742e58547023e14cc11984b707f2014c59a411188120442297c4750a5d1aae2ed853285730ae419f446b85ca41d220ec96b1109090e29c8242864b0a9451480db054a0f7c19e90bd08d6280218ac33d069226f20f2c6a3083903a60148afa80f7004400b807a8093012407441d5809e0c520a2c32504ad04ce11281e5026605140ea46a581b6248a2cdc0db054a166a344c44d08961a3a33fc44d2199190e112804303bd0446088832e89df107c321838089af157c2b680dd1252161488b84ee83ab135c0ea45ad8d461aac344457f864e15fc7b544998406423c8164229890a3d0433f85ad074608a20f6c4991339025e328820c80fb025c0f6857b00f90fee84a908b07f516b650789588b071a9c7ce44ffa22e3f2a232c6030619065e152819681af287c51e89b312c2290c06b8a48875f11947e54197832e03ba06dc2a50b5a036a06bc0d7075d131629c8ee281b7007406d84b581823a3a10bc565042d11ae2358a068933437c4cb4475854a16b2120ca7b08ea13145338c0f14c1087625a8241043a232224aceeb06421ea2243c2a306e9099e2e58232848312d448d41d98036125424c41719f660902039c26700e5024e13d8487012605c209ac13503b111a6234814089d313fc83c447d8d5613a2219c99321b1025604a853083a708140e941a9812e160a041c1a9010506162ed818487b710cc23e413f8d6204fa0fbc6d107b5074e0fb81d2842f0b6c10b4493803a124a34fd0d1219d11d623a896e85a7072c82682d2819f03b4067451b85d207140e18c7e8983032446142eb801e29f20a3c1471d890ba66828e25038232ca0f7c4c109350766125831303b1072e0f782e705d2072c66e42e985d60ba467341ef83de146c6b782f719b51a7613a876285cf0bb417382ef1a4107a60f484ae8103020435f906f19c91a6646588a9118a0e6445646978b423ba41d0469583b63f64220845f0551020668d80811ae51176756845d0b6e0fe2163c2c713b5153622f8a270a99076e7f481da8d270ed4230468d9636070456a45f181c21182163c9ed08ee22f2133c3b9058d008601080e104cd090e2f882428d030e1c30c45898f1a3ec2278cb390b1112c633d86810961016e02d802088eb13c453941db83b6291423a88d08d170dcc1e4832e8d0f079479a8486825b02d4061812c8697092c189834a8d0b0c745a1412d844604b41bd467f9392273c1cc89468a9b117422d80e50a990e8628581e6872f080c0fd81de87130c7c190838903da084a0e6c7dd072e0e9448a401f87421bec0e6801e874307341d086fa8cf3142433c43ed87da3eca33cc13d137519de470847514e1038607087808ceb0da41544229872e254a0edcfe91471036e85b822901f6036c0c7415b82b6241a095c12b06e107560ed81d5042519ce0768a848cd30074781868a8713084c1c48110851f3a9419741038206134c0348063051d09461288eb706e10b7e24185a285970b2c33482df123119a670b82db1b2d0b2e72f8dff05c635ca164c2c90595199e1ae83508ccb2434496893512261d7c4974661827a3d0a32ec5630c45195e781868880b73a8c02d4619821a132219bc98112f20cdc47b45f58c3217d2324cead0b6a03941fc46479c92392c3378e468c870e1c2e342ff8c320bfa2d4c6d1003a01d4264416d82da16a2319c5650c4516a607290a6890b16a42424631916222941d388b688e711cc45a46278a82265a04ec209013913c62788a6a89a3134450f4625853a289a272c0c3016a139215cc2b90341138e15385330f1a138a311c5371dba0922310cc5105f2300a30fc3050e2a0c321a5c13303b10d1e1a3898b12ee0d2c4cc46158c060682265c4cb12c1184e104879480a70fe40d68053082e3ab2308c5631289183e24e844e866b43fc0d6410382060cd448f83991229171e2bd865c859b171c16642ff8d52185c17f434f83f63b6a044c54701110d1e1a38a21069e273a306c46101ca))) (q (ReplayFast.packedGroup 6 0x99414f8d051e9e108c31c80d100ea09ca067c2a521da033466e8475180a347c29b82a501d634542118ceb1016100468d40cd85b230142e48423053e1d8464080cd00da24a409a8296819b0b646028d1b080201b468a40998b6608bc49f401182020b6478282d90202063c0fe8011035e026453c8aa7019a10fc54b82af0c11033616c8101013229e400883d9094e12740058a9a8133004416c8101031e07f463d831304c2026429b80cf155a127455e84a703c609140668ace819f063c04c85370626098401f812d03c50266189818f04c206bc00881fd15e2129c24e81e317be2f0429c80cd01f100460fe818f003a040418983b90d72083c10283bb077a07841ec81db0336003c00885bf0b92118475685471672026421385610a5a0b3c1058261066a2f5c5b28acb16ae2bc421c82e1019d0cd619a843b086e2b1a19aca590625082e0f083d9001e083c35c819b1d5a007410284610a8e0264213856103fa0b640ed85c90b7e04040c78c7b14f22a9c157843b0c4507867f683bd077204042e481e1089d07f608083b9077a0edc77482a90b3e0e2c0f0cb39050506be2e48fec831f063c16c8101077207f410283b715622c7c33985c9160e0b2434c83ad0a7d063e16c820f0d7206bc7568101077a0ee459c8ab10ce62a1457f843b1e2a1bfc3ec818f087e23520c7cab1041607f410286b516363ffc59184ad0942078434681e3031e12fc26541af835e3f642e48b1e835f066c0d7843f1fb216fc0028101156219cc58d81d3160d06be0cd8fd90b9216fc55980050202082c1dc81fd0d6a0edc1c5844f03c6063c276849d09f6142428384bf206603cc84c84d109962214361864513621d9c3e7867315aa3a34587881109bd040635786b9041e1a9c3b08e8f06220f1c0808ead096a06bc58f8b1b161e40cc26a8b1309422c8c33f866b01e506be25a820f0d720f1c75680051d1e1d8418983b9076e189c0648261152206bc84c42af94fe0bcc54841af8d5e1a9c2c78582801306bc157800882531734094432b8a92178a0b8c47500f1056e0b8815a810f10d404340ad98b610fc62a40878ac6021c76a8f8501590c1603189228437086c80642e98e6e1d2c2e887ae85bf0d7c50942c98abe00742cb84ff050216842cb82c905be0f64008800f1dd201b42af86390d9603442ad821109ae0e04257864f093618bc153820908c603ba16fc5a10cc60edc78286948593147c2af42b79dd20c3210bc537042d0a260018248846314dc3e080cd8e561f34396802f05f2173c0668a9882a3054411841d9802207620e9c43d0ae506a610181d2808b1ac402240838662020a08ac1150351099e789864884bb179c79e40538a8e014a11bc42b07b508be2a3833481ab105406a4229805a188a04ac427012a1082103c0db06dd07ce13189f4837f146c1748cbb037e343a07ec2391f9a2ce407e41ef85460a840ed416582ca29220f2c59b0b55069e0bb8922828b16dc2a3845a807b0b646088d3b0806339c01e8996826b03ac28c40999de62a8201ec2d9182200f4130842319e100f601e85c91a7a0b6460882a50b7e04d4645802519ce0264122872d0e521bf43e9902b087603b40db858b0cbe0a8c3188d20826b04d42e48d3d0aca00f416c8c110b7e0514645843b128a339a0a2c03d0b9234f42b282d9182216fc6738945023f10ac747403d85b2304401e8d1304ca339a01ec2d9182200f4678826119cd00f601e81a70846152412b831d003e0c3c7aa8017144e0514191823705b2304457a85c50b9610b467382b3005214dc12487250e960adc69a811f0ca607ba0d3c3cf1a79069606d825c8317099c2ba413584fa33da096c0ed08063b8a07ac8bd08da2792074c6d10c8102a67c481e507c1029e7118df1188636cc71082071c3902163238e291c4a19ac713407d831612c2038c01d025901ae0d383b9094a00c47ac4055883e0b22028c6a90d420fd40a240458d420c840394033854a108a00fc01f1b62358c0198c4104c2385c20189968067011423a8033000a125c88040459a06007c6d88d63008a0154706806b1882098401f80711d1e32c4076843100a101c600f8db11ac60984706854700e232c401c801d09b6156c06882a5066a189c1f78169004101c6215801f1b6200fc6b1826101da0142035c06b008901b62e490ec80ab011402a8c4100d711d4206405580aa10ac681801f1b62358c13083c7088210fc6588e1b1c3203b407a4055808a007c6d88d6316d2198c6208261007e0f1c1ec8cb1002603b41448e1b0a6e0e84771405187a600bc117808700ce1bd437b86fd0dae1bbc396806a808b007c6d88e07008a358c6818051088e310413083ff00aa1cb437980711c2d01566b185c91c3614dc02a405180a2381c2238c4107fe007c6d880451a06358c70b80710dda1bbc36c872713e61bc40368e0d08a214dc70d844121a501b66b18055a0b6340a028c01f1b62358c13084471881007e00f803d853a108a00fc01f05a2358c0368cb10502386c29b80a7188200a47aa854904fa0924182830b0e5234a41a587d3034a0a947a8401f9ac601b465882811c3614dc5138e071eaa014402a803d001a029c620854904ae08dc03e8f51014e31045138e0707fe17142e582370a92095c7aa800d007a0154028806d1962358c1408e1b0a6e01f41518e010cae) (q (ReplayFast.packedGroup 6 0x1be01f8c7f00de02a20aac0ab1a1e00fc63f84d50902101c74787611a22047c0aa85470aae0ebc0c4801d024d062653686711a0905560558d0d080e341c0c483fd15a2290a08fcd0d054a0b646018193080617844cb40ab807e0c4463f40a996620dfa037c03f023e31fa01fc03f00cf0b64601403f807e344466d80671a1210ec076809f003a3414141857d00de1cb437e8793015606fc21f842508a23434201847a80df14dc012822d1d9202a4674803d19f215243554067807e344466d843b01da009429b84df0efe16fc22990ed1a0d00fe07685c919b60eb421182c919d2055401f82611a1201bc218840b00cd0eb62018d0c87231e3c23c437f84fa33ca116c5370459073e27981cf11090c6e31b823306c10b9e18d82e70c410c6e60c902f17f9001e07685371ebe3b8c39680071fc906e630e86d10a920074026829d07620972041c37f0372172c18d83311d661fbc1c880830aba15140f184e509d23c6a1bfc1b91e9d0c6e0dc82a3067d06e62e285cb003a0cc42aa831b00ea0dfc14e83ad037206be2e2801d00ea172c13885eb035d0eb619882a3053a406c0d0437f86360cc41bf43a188660faa1bfc60301d10c6e198861d0c6e0a8c0d084c1056d0bfe00e85c906350a2600e86350a8e162211ac66b0469096617a85390b9e1eac26a87e50fda1e5c39782890919095e160830a84270a0400e8617222e187431c82ff04f2187a0dcc25704ba0dfa0b6c213061501fe368816d003a0f1c60684a1045e1e542aa81b880a70e84029807f0c061b4412c819d0032250212cc6d10aaa0d7c14f801d0c7201d412c816904261724141830b04e60e2a12cc5c907e6165404c407f854a01fc02b416d841617642d9854a80a70a9403f805300af100c1fe8bee80a70e842aa86d104b2015c02989410c360eb41198293094205b21d6c29f0da2007430d855506c205b61d6864080a70a7c75082a500fe1554368801d001a05b41ec8053009a0eb6151836e80af0a7c2aa85c90da2007481b83f3001a015c30d907107b20a5c24e8233089d0a7e00e8c0d0b6640dc02b83be84b30e842aa829f0b5e16cc12c85e520c90a7e1d0829d0c3a007403a85550a4a10441fc8017053d0e86151829d1e5a0eb4152807f0a7a1fbc1d043ad85460dcc26d908c8743136c20183fd1889076600e8ead013207640704293a0e212fc10487b682fb1a4c0be4021803a00820dcc20103f208243db81b88297052c329829284a705e412943859156154447040f581ea276a00cc019001a151c87684db07b21b44172819d00a601321c0c2fd0bfe0692161c01b058609ea1bdc1e30ab50de600e8c0c80ab01541594361841614ca19ac54700be06b218ac335062a007481143358b722d2c19a4315862a19ec0a84335a046156419a8532845b00a4116407d888215c41ec85c90026055428f807c8697078c2ae43358ade0542199c78d1f8d081624784f483bf19ac25c41d7989e10ec5f5417d9ece11820b0c223003a3d341bd413b8062075c1024071827605f40b08f25044601c40ef43238422185c074421b8d8e137410d4315803a01f2189c5a10c7a060c00e85c505b73fcc2ae82db089e1514023859485c30b8454041838c7a157a008c0110305062e008818a80fb004403e404b8022012a184c01108110b6e0088590822300440884133802204ca02ac01100a90b5600884ee855b004415642af802211a2049c01101250a7e00885a8852f0044271408980220222149c0110b2508ce00882328523004422c428580220c220f8c01103e10606008818083d700440f541bd802206f20dcc011037109c60088504848b0044280408d80220232109c01109d5083e00884c8841700442554205802212920fec01108cd078e008845683c30044216418f80220fda0c3c01107c5054600883c482170044085414b80220e02096c0110d9a193c22b410d932e22d423b89aa8203052c23240ef85aa03ba022c10d05f6011408081af2112004431f82fb07c61864328801105f6043402281510c321254277410180220bec08680450472061c080831f03c2063c0f187130bae1d8c1c383850702084c0968e9483c700442e286810859078617d81a50b960f34389869d0551040617d8101079a0dc20c3c3cb030e0dd20d7c0110b8a16a20c7c01104ea0a4c30c412d80760382080ce9d02a2171438940f992020ccc48540cf862a18b2066c377206102a616d8ece80a316cc7e0860c8013004400e80cd1a3e033c66e800900a2152407c8311181234746028f4f0a9a02a407986270cd6099401e863d1a0903e61e3800880a300241e38d1700120c4468e80cd1a3e10bc2b18ceb05b2301401f8cdd00520a7c29b8245128a1c9439487730fa61634335803d0942346c68c84030dca11bc77140099902002416c8c048013004402e80cd1a3e337407c906b053e099468283230012345414584db21da096405084090f2900260768cdd019a347c07c906b04ca341402e829f1eba00b40048cf500a2175468b40518a920144676400980820f4407680cd1a3e10ec66e80f920d609946828f5d05a2017414f802d0aca3cac138800906ee0a143428cfa80a300442a482911e7a2ce4028831d0caa0acc2168efc81f31cb437e80cd1a3e3c5467a8cdd1db2001c29b802d207e345c07c812d1a3503e602e8cdd003a) (ReplayFast.packedGroup 6 0x128c0018629004a324c64b8c950b9e100c08b84b31922018409a88d080c3009464a840300c2265a020c191004611d400e804101ca0ed403c4041803a066c02781d500f20abc02080a88337125c230419185b231ea0c4c9430d9618043548545092505ee2fc8f1302a105e6796800682e3076c49f819a82af0acc07a41418cd62952094c2a5099d02a605490b11d5a11748078f1281db002485582ed05ae3562054c3b503210166756861304cd012e131826500b202a462f82ef0a7203b4140804b095204a4017800881db02a462f853905de01645f6802d02523ba4076412998be12a40048c590c5605e434d82148153016425680a9094e03b65f68c5b087201f2054c4a70502012a02cc0a900b20bb4256800880b302a402c84a70152152419884ad084615740f38be50326316431285d30995016605484430a9a31642a480590aba314c30182468153317c17780a917da0014221844d08961a2462a854d18ba316c33589e708a6016462940a98a9200740548c5d0b923d4431481290b3102a629c8f5d0e561ca43e687d3046a316c21f860918a9012e62e8c5b086e14dc0258c5f0d1e0bbc33589e1000a2fb462c802d1e4218ac054404b895a0024176802f1ff6012a03ec1e717ca2592025c4ad0012316425088ef18ad01060258140800f001c16c8c4a800f01746258d6b0052069c876800704fa0a047118de71c86159429b80411c8a001416687b30cda1c9439582e90f9a37d40ad90c91c7901066b580070502390c29b827d1bce388c6258029094e390421b867109221f64397824905e605c2003c1a7197205ec020807d000e390a03ed0ed00fa034c0ab4007989635ac0c481ad000d01066258cb901da35ac0d390ed1c5a01040c48e45098a06b621185f6834f069c65c85c91c860a942df8c4b078e0c4401e8e35046e189c2b18d6b0bee00a4311829d1e9e3cf416881b8834f172472181a71c6a10d462580250b7e03b426f85371ad5069e2e48e43054a16fc0c48c4b01da10ec466843f1c82074c7114189989605ec00e8189197200941ff80ed1c5a43b426d85bf053e1724721829d0876289c6b585f70a6e07444a284df1bce158471a81f71671062662583ff007a38b47ec84db206e01fc00c417b854a03ac21190ed211217dc28c4171895a00fa0acc2df02d605640b4cf6f216d05562308366829314c47ec413f9e36078a09bc6cb038d01964508064826b0a94876405585a201540e5411f805e0bcc758411988e6265a08bc47f0999041609f906881bf3f042784005800a00f61e38039092e034c756822f09b6007401e400581a2001406f82a50c4d037e87681351fb1022e22d8ead045e00f60b480e0803f15140f040059d1e03041888761007a007c34782fb028604dc0a48005011615242118f4f053a34a2045c27d01a23a3c05c801d05b21d841e383110072037c045863906d2061c33a8a6903b2426405580f28117157c2ae82a30a8a1a2a01ec7611d1e0f1c18880390d1e170c05c803d0abe0a8c00f827d0616136c16c808a815735d43358f96811700741e48ff3200a15747a784af0a2e046418c826d1e2e0ecc7b39099211a370201ece8f0182007418883c7003e0d7c31c84af004e034403a86e30615009e2ad81451fb1007e18682d91d1e0f1c01c84a3028602e4060801d050e006406983e71fb2007c7a78f2d0bed007e10980e8800b00141868027132e009c055801f1d1e0f1c1ff803d0856157c26d85bf1b0a1844733403d803e0ffc2018027078e00e431c8e6f21da0a9414f81d90a81009e00f83c7004e100c1ff8d971cde09841458dd2804f007c002803d1d1e10ac1e380271b1604147a784db1a9e3614045827d1aa904161b581a71b2d009e0558005007a007c0138e8f08560f1c1688261020a0a2c8768dcf0b7e1972082c261004e10ac16880d3020a399c6e48563084616fc311410584c210ac020811706d6041422981a71cf9045e7a78dcf08a6157c2ae85bf0a760e443bb83e8820b0dac490817700c6374c01988ce8157007c3b083c71b363a04082826101563764145854d078239ca082c761003e02ac4cb40d3892e116a055c4031d11007e3b0800505b231e41e38c6d062231dc01e82d1184e00bc055400589460f1c0a18005003e31bc3b08c7918da0c4463b8e8f0856309c26a8c750a6e034c000800308261e143b987750fa2122476684b30b7e43b463440d385a202ae348867118bd007e1e3814309463a3c215876106220b44055802901a6007c1688e891cfa1a443388e5e803f00a4201801f020a045c725817b1245045e01482d10a6e158c34882490c4619c439685bf0de6108c04287531b8d041671d817b04ca23ca00fc2d105f6007c0828e791d02395c10b827d1bd9041608b8e851cc6041413e8dee822f14dc34882490ce21c9408b8e5a81a700a47438e8b1cfe100c29b85630c4609242df872508461b646eb89f321da39c2055cd990856362c6cd8d9104fa13546bc8d550ce208141d54005807200140da81708153148c2ee406f8f160a0a033c3150bf614aa01fc03f18fe019c1e38d0880cf3434037840300cd01be0aa8d0b094200f40558d0f007e31fc3b08d110cd6007408f806f08a2114c6838547035a155c25b82ad149101be0aa8d0b094200f40558d0f007e31fc3b08d110cd614d4037877301a5)))) (q (q (ReplayFast.packedGroup 6 0x10ac06080a3080212b42508e2b196a359c70e803f05e60312051c0070676038c2f984d113b60e944fa40918c6e011c211832d02ce05ac0fc806b06a218ec83b807f1dfe05a4154407f8536108c03f80e71fb101fe023842300fe180c0c2407f808e01ac14c84230c6e01fc7e58047000e01ac1a8806705320a6c2568303007e01940bb81cd01d901fe0238117095a0c0a03dc2d9032501ae16c804700b712b40c940478c7a157c03d863d0aba150c2a38f4f00fe129c03580910856011c18082fd05a20a8c2df817300b602cc0518d931c2634dc6e882e104c20b6463840b3804e00246ff8e5d1ae600bc07f8633204237a413e8cc6814705cc01380a319ca36540e181f50165028e06d801d02e6009c0518d390ce20b640be80f28147070c01781250e121c2c386874b0fa61cac05982491c2a1484066909880b701ec03582a3014641cc03f84a700f618f47f98289072615742a38f4f00d60244023830105fa0b6425083d71e4a3d9c02d8d74814718f42ae854700fe01ec7f982891e9e129c0358091008e0c0417e82d909420f5c7928f6713aa016e02d81b10481016e00e805b1d46046a048c63d00fe011c17e855d0a8e02442a1802701b6007407780df02fa29dc88040919fe6036c3d4901f084e05c2035c07b0c7a011c180807f01b6088c2ae82b100e201ac2e5813e80f71814023c07f0546036c00e863d066217a41b881630122176c18e839507120c841bc80030d9a063c14b804706c211142a3807b02fa291c4688fd714822584305821a812301fc151863d06e2058c17840878a6e106a03fc63d0abe028c043807f05fa18f42ae85471e9e00740138107053a0244141854f01de129c2274091854a02dc1e48091017205c205bc0c701dd028e31e8254810f060c31e855d0a8e14a47a7801d054614c4104810680ff18f42af863d090d019e051855d0a8e150c03f8067010e018402040a380fe019c043801280ff12b401f807f094e313405183c717d607044dd8960814701fc62380a309b6157462281450781028e03f8c47110e12842fc8059147a0cd42298c4480ff01fc00580a3089e167c0cd90ed017e2372051c00707fa31142a384db0c7618dc00e8233052901fe221844b019203040038c4d003a12841fe8c450a8e136c093807f0bfe028a043cc4f086e129c626400b894e2fac0058449087e31445f58c4f188e0e2c01f80871885002e1ec800b093a312204ac16d06e1000e00180950b920c44347400385b20254366817f1fe60074001834b0a8a151c32883c31d1e181425084bb016e0a8c1ba812c816f007405b82a3073905fe068801d21de155436681a902a2124a096c33f02f1025600e85c5035205fc0a88ff30aba06b40968547012a15742a382a502e1054600e90ef02a106b62e285c9003a0b6a0bfc5c914ba0bfc2e481ad003a17140d48ff30d9a071c00e80611dd20b6415b84db0396064c04a817f0bf906b600e85c50b920a447f981ad036a10a41ec800f0c0e0a0a0dac1ad0b8a00741488ff303521b341b0812d0a8e02542e28ff3003a0d842a380d381a603ba0d6c3130b922972095c907025506a6294852d03d64012071ca4901c624d20d3c3d506e505ee11d82d5060d009e0d3817b0b3e110401341a782f617240ed417b8542036c0bd8351054a11243b080431f9e023c2d084410b0243b484b813114520f0c52285a5147904c65148131074e05920bdc2a50592161203cc17b00f1000e2e5800281cf09d4073419ba1da034a033c5c900cd05d6513805080eb007431c8074821f05d410c40bf88ea0a0415082a501d642dc211856d21120b2408790e70f4e168c05f819182620c9428c8a2902ca0e9c4fa418181b60a94134417b854a07b20afc4f30fc20e9c7c840ab81562a2209bc65902bd02961d480a4826717fc09b4119806e06a208bc33105710406099904481f3058c2bf40cf85a20b4a054c2bb064d028e1c28a7b08ee421a03cc1191339019603288bb12ed012e0258c1a80db05dc01f406181de16cc030846101ca0a9400984f7069e0a8c4ab88f5000d018600984da80830184077401380261a8c36880ef03b604d43d3401387b2004c02084a10bf203bc0bd8f1300b215e418d88af0a8e01863d381da80b33c4c0a28058808307bc3318ee903260f64320819d0c3a130c00381010081015e01f82f31c4d010631680cf01f100962bb857b030d008e0c385b32015000e2e2836080030644256804108a2064400180230c52128c2548025005200b45fd8bf517e62fdc2e783d90856018402b854700022fc422a8441082e2fe43358a9f0fca1fac3f387970f7a1f4c24584f90922131c0db8be90472060488b8935068a161c2738bec8003000c00084d5091a3aac207406180460f64014802d17ea12a45fb84a317e6173c0018629110e045c2598bef0a8e018422081270a222fc2030c029005a128c5f98bf50b9e12a45fb86290006045c2598bef110e0e2c5fc84550cd6060452440258082064425480251846128c60f80610736151c8008191008200942518c1f0952308c030839b0a8e008c1ec8c2700da00740208be7032212a461184390946307c2e786290716309422a866b153e06043f588e10f7a028c27c406180460f646108c270b9e2f9c0018629022e12cc60e813511a2028c4b0850d149219bc60d40258322) (q (ReplayFast.packedGroup 6 0x10ec2e0404b8026012a02cc9610542287c1d1804b8066276a022c4fb014501061c080968027007400980c11471004e05880bb00160a8486183310d4a27443b487550856027c0358013008a0a6c4d985a7037a01040d581b307de01da022c06b1482011414d89b2808b169c35282a50856258400582a121860cc44e887690eaa087c04f802704fa06f40f6819902be292402c8a0100823d4c86a8651070208340d2404192c2002c15090c306621a944e8876d0e32087c50a8c67073210dc3f14013854a3a9c752829b148228044d9805903d9002e15290ed008a11d400980c10542010406d82a501d602fc06e8211000642241ee851907be01a4628800b0bbe43ec0b2404588ea004c06090b705420a94053804b0165004e02282a501b60a84020801308e224c423a807900d23a3c87680bf03ad011615280db05420104009847112620114862401380260a8402082a5218a036c039807d124e255c1ab800680fb0a840208471030201fc0034073854a294c2388a6e80d711d405e879880b30934039404586a607b2020c4b508ea007402082250152065a020c503026a007415280450d9615b486e80410f4e1384514806b222e3f8a022c05905363cf4019848501b6011403e8475000e07cc2f9407d88ea42dc887405988ea42dc152804b8846284a022c0db0066054a01dc003007631440418c26807736f402c402b82160112004cc1b0012009c62e40098006317c01580b717da000c62f843b0b0200242548c5b0d1e0502004cbed0006317c21d800900fa31641188214805702dc5f6843b0a6e00b401d80090f820be4396903f005602b201dc581016e012c621803b0bd216045f68c3b01220b8c21f8f5d18b6024c39540b78ec231740018c5f1d1e14dc215844b0886316c62a866b0b1a1f5c3ec87bd0e5e1f0400484a318ae13540cf402b80562fb2025cc1b009631642548c5b016e12b42518c5f18ae18ac33585cf048502de177800318bd02ae18880030b921a3a054c4750345028e20a847d01a900ce01980ab014602dc0548027050600740128532816f149c05580270506028c14d82a50a8e150c05b8b3904f6010400d8047004e0a9422784a906160b3c1af855e816f150c2a38475216e425402385270542036c00e81a704ee061c1c38287061502ae05182a108ea42dc0218101003a02ac29380030a92151c2a185bb0c3e02dc13f8f370f4e11d415280eb032102de05180030156149c00e8475216e15242dd861f0a8e4254186828304ee0a1a059c0db074102ae0548475003a00cc0ac80a30086000c30f8f9b0a6502a61528558814714a4800406b81b60a941ef80a300d616aa053c0db06b1028e15281e481271f340ef409198be317461d8bed18aa0b8c304408b854a03bc2d98035220100c6018812880f7007401288ae80a3287c523839f01b601ec4bf834706620d54313807909b601444c385b3003a3f04820846104060394097818d01f213841be82ab1336107449d405182c63b0405480a100a101ee5238355021901ce19e815c802f034403d82d909523d9c31f836506da0dac06d801d030e022c0398271002e0e1c534825b09b1022e03d801d01220a4400e807b030e02442aa865305b212a47b38f250126028c287849d07ae10fc04583348147088c0f880888127036c03d82d909523d9c023836b08c2055a048c2d909523d9c06d801d042243b40a4407b895201ea046c66d010d020e12f8c2e80ff0a9451780db054a29bc1ab893080db036c1528923143e26cc5228a3d051a2742035c349007d006600c84da80bf081c85b832e803343b400c85f501d101664cf85ee808b170c83f403b808a0a0a000c2a30076000402c863d06c60da402f81e90565017e02c836905420b1a02cd0ed00021b4c1508eff03f6000c0e5830d05ca055201dc2a30532127402c90ed07ca0da41b1863d004e0004150824f062215b48448283030e0f2c049838705660b1a000c4a900760a84127805906d2000408c85c303760534084803d05320f2c04640598da60a8477f82a303f6000c876846b08c23f62000c03b05b20a841278629004e18f41b183690d1e0a0c2518025008a0a8c14c83cb0d0e43b479e824503760f9411580fd0002017c165806500b225e461589af049a271202fc68f099617cc0718059075202aa02cc0650706308c61f838d18ed000e02c855f00b201ac02383510aba3d3c2a285470546017c7ad8329211a04b40bc82bb073e020c20c800309a60f0a02fc7ef210605e202cc603008e01fc03582a5053a18dc2aa809120360cac1a8801d0c76171411f84ad05460784329831b04160544250811700b2017c033806d0cca0192048c04700fe0a7400e863b0c6e17142aa823f06c2180c12e81ae80db011c036407f80d6028c150807f114624c423b892280ff01fc048806b014e0d041a6901c814f180c19b407f8c06011c003863b01463bfc0fc807f143a0a840488f3d0c6e01ac1a8855b00ce0a9c03284cb1f96011c003806b0be60d4407183a913e901b6033806d000d028e048806b0c2a18ec1bd809100fe0aa4051855b016e3cf430184750a8e011c03380b30c9e061416e84a1014d02de31b863b008e3f2c09f40a380fe0aa423a80911e7a18ec035804701a2156c1bd85470ca2180c0d0806701460102059c0470806001a051c00701d6) (ReplayFast.packedGroup 6 0x66149822e802f005403e80050b92037c14140158da20034001819d0192105c04c400f800a17242df8c7317ea31ac61085630451003600285c5002e00542e483d901a603bc006800f09b6117c01180751f020a0a00bc015000600640694015802e0a740ba8015002e022c2d9802b08c200942fb80788057151c26d80310031009604580151dd2064c1518061000a17241048079185a10ec557805300a2242416f8152802b005c00285c9002a02dc2ca4015802a005c04585b309b602f200ac2a3002e172c14e8175004a0dd400a80b704e5009600b80050b920a0c1398553016e0c5c1b94015802e16cc1ba836f004a155431c890f0182003c00a801b1282029a014c05d005d005e00284250391004e0e4800585b2005c01480470156004c14e8175144e0f0c00282a3001602cc1d280be80270a74151801700523cf400983651e9d004e0148331002e092c0ba802b012e02cc05686c302460c14009402b8156002a00bc2a3002d00961ba836f00ea0b141bc4017805202ac01280170056426401b803d015642640148047013e172404b800b0166258450a8a891f2e1b0c33590c0806f0024201803d1b82025a015c029004a005c055804509ce171403e85cb06e2125401584db078500ae05584e700520cc453d803d00dd0096014804300fa00a402186390aaa1b4405585c503c201b4022836f005600940c5890f008200dc2e18a650161010601480470156027c882822f00d203bc00580b3017e26c404082b30996056c020402b80da011c11085e5065e08040fc8209011200ac2308055017d01160228028808700a4023800506e900fe05187b6805300a401c86d1015617242aa85c3007a0f1c02680970b5e04dc151909903e500e6368829d1e7a187400186408053000c01482a304fa1724002833f0672018c039808f1e9e3d8a014c0ab0b920f1c0148d6d1c4e38e401c803f0086129c24e80071c9638fc12987de808717246b68057007e389c72381c30006009c2e48085061a252c7b98042807312a425184ad1c8e38fc12c8e4a8053009c13e85bf1bc600e46b48e1f0052016401f82f3010e023403340599c3e17242df84a9095a021471d82f5010d00e601c80b900ed00e602c803904fa17240bc84db018d016601c80ab0b9201dc05c844b00b206540fd87b70016016c0424077885e0182031c661016a030c02c4043920a010c031897a80cf19c471d84a71c6d00be16c802780ce31440138c4f00ee311c0178c4d0012306408f803f04b2128c62440778012031401f80a5088600bc6268beb038a009c627867100ee02a462884f90f7e1cbc3bc8c18814b00bc6268027189e0024338807700c212b434780a4818b00bc6268027189e002433880770152314434782f7018a110c00289e0818b002462882f7004e313c017868f189a04740f3830d022500be25384a9007e31440138c4f005e2fac24e8c49204e0022017c03f004e313c628853500ee112c0c9892704fa043c6188c1905ce19b40174077804e313c21b842f03ae313462384a7093a01cc03b8c51189206dc01f80090cda159c60c40b185d602c205bc5b300e902960528a548153011c033407186464012027c5c5061100c631d80c4802f19e40548031002e00c4111804f019a02dc03840cd827a089c01382231eb203340778283053a1262066c5090061013e0188509009d01be05f80cb016601a409c800a809f00c418880cd027a0a8c01382231eb20e5c28e8f8b009e02bc24f80d100de04aa068c22304a212f41fc85290221033607785b3027a03341cb8460819b00c409e8223007202dc0b04031871e04f40f389bb01de00c479240418a1212ba017c02f0081002e00580f280cb002c032401d803a05ea065c00b11bd032600e81fe818f007408240c5803a0c6a060c01d029502fe00580f4817b00740be40bb803a0cca05bc00b027502ce00590a281630074147404980160122056c00b043902a600581da814f00742f840a5801619da051c01d01c102860058102813b007414b40978016189a049c01d0b69024600e8290811f00741374083803a0f2203fc01d013901f600e8404809b0074026407780160772039c00b019501b600e865280d7002c8804069801640ca02fc00b1fb1016600e8ea28097002c1544043801622fa019c01d0a65004e468800b896a002c23a822501f6036400e90b7008607f40a386428017002c02380db054200cc1ba80050025010627e84908067004c0198045001500ce15284230016004c07880bb01b603dc150836f01620074752861d08ea04d41fd401388ea004c152821105420074019813507ba04c41e1403380961b2c02082a10536002c01380db00660dbc02c83810b5a0834107864d05860a0a02cc4750096002c06d82a100660dbc30e90b7054a108c197404188ea010c00580271e820104025c00b00660692009c2a500262912022c0470009004e009800b05420cc407780c1053601b413580270505004e00984750f320164005833101b60a840478a1f217e1d943ad876d0e32258449180270536012c1688121034a0dbc30e8045026617fc5218097132a285411e84ed1de23b7c15587a70142017a022c4750026002c06d82a100961e644b0892302420a6c4d985a700b20cc40478a1f217e1dac3ed876d0e321b240218a49014a290c0228a39039e))) (q (q (ReplayFast.packedGroup 4 0xfc25f80971e5a3702007c00d07ae000c1ad8015001e020c178400f801a0f5c0018015213a40142e582f10696003c04d8012801f003400285c9089e01fc28384fb0b8d0026001866700120c3c168800d085600142e485bf001e2fd46108c73003a00b431982bb04e630da00ec00d085600142e485bf001e2fd46108c73187a3d7401686230c661c942918c370e960ad41bb82728013000c1ae8015001a00142e48f2d02de3adc807860f00120d0c1f6841700650026001866706b6003400285c905fa0aec52e80091186426200bc01f0ab9002e1eb800d000a172422784170b6600841f880328007005426d800d0b92000c52e82a30b96000c00a855d0b623d3c16c90051fe6005c00e80cb017e025c059800b0bda0e94544401d801a00142e4809308c21054104801d0505006601a806a802f005405790050006033c05f82a3067200a42d98015004e136c032834f08c100562e28015000a172400b8019050615540c3806d0da200142e4807b0c960e2c1424019802a02fc2aa86d1002e061c03680910c72000c00285c900260b54325838b0565005e00186d100e2190430e8017019e02fa00bc09705b2172401c8c2d0076000c0388189001619b40f94015802e005400680050b92013c3074015802e005403e86390aaa16cc00c82730025) (ReplayFast.packedGroup 3 0x2ec06b4011801e0024003400f802a1a7a002c0051185002e00181430326002600285c9053a0a0c005801500120a8c1b980031fe6011c0a185cb0b8a09ec00d80948017011c14e80110b66006400780090006005415183730016050c185400b801a00242d98003002a0a8c1b982fb05820afc7b3800b08c1004600680050b920a74007844f05060054325865b002d003e00180050b920a0c13b82790546003400a800906e610fc0a183d70616095c0198083022a0afc0a2800f1ece09b2007c04900210026004800306ba199c1ad8015001a00142e4800f05fa0af418e8321063e0aec4618a5d01420f5c00982730c1e)) (q (ReplayFast.packedGroup 2 0x400340099f820022001c00321d90026001805e800f000c2af40058096000e0068003000a0a8c00580110012000c00a8007001e0d62008c0090006005414e853d1e5a003e16c8dba8017003c16c800a801f004400785c50b9600547f98009000600341a88179004e0a742708403013a136c0a7820908c2) (ReplayFast.packedGroup 0 0x2000c00480048003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23882 : (runProg 6 (evenMask 217) (s23882,get4 s23882 0) p23882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h40 h48 h82 h84 h86 h88 h94 h98 h100 h104 h106 h108 h112 h116
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u116 (R u113 (R u98 Z2570 98) 113) 116)
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s23882 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z747 79),(R (R (R Z5613 u48 48) u100 100) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1827,Z6735,Z1827,Z1827⟩,⟨Z3004,(R Z7587 u94 94),Z3004,Z3004⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R (R Z4538 u48 48) u112 112),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5959,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2083,(R Z6890 u94 94),Z2083,Z2083⟩,⟨Z3214,Z7817,Z3214,Z3214⟩⟩,⟨⟨(R u1 Z415 1),Z4970,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1330,(R Z6176 u82 82),Z1330,Z1330⟩,⟨Z2382,(R Z7102 u108 108),Z2382,Z2382⟩,Z3392⟩,⟨⟨Z593,(R (R (R Z5243 u48 48) u84 84) u112 112),Z593,Z593⟩,⟨Z1470,(R Z6512 u94 94),Z1470,Z1470⟩,⟨Z2753,(R Z7261 u82 82),Z2753,Z2753⟩,Z3663⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4006,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u15 Z766 15),(R Z5715 u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1918 u97 97),(R (R Z6759 u82 82) u108 108),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u127 Z3057 127),(R Z7637 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z256,Z4737,Z256,Z256⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z6011 u108 108),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u106 (R u98 Z2170 98) 106),Z6924,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,(R u127 Z3249 127)⟩,⟨⟨Z471,(R Z5013 u100 100),Z471,Z471⟩,⟨Z1371,(R Z6228 u82 82),Z1371,Z1371⟩,⟨(R u49 Z2511 49),(R Z7127 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3465⟩,⟨⟨(R u15 Z634 15),(R Z5287 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1510,Z6600,Z1510,Z1510⟩,⟨(R u86 Z2799 86),Z7299,(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4150 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z885 u22 22),(R (R (R Z5775 u48 48) u100 100) u112 112),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u98 Z1956 98),Z6817,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R Z3120 u108 108),(R Z7678 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u86 Z289 86),(R (R Z4834 u48 48) u112 112),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1268,(R Z6082 u108 108),Z1268,Z1268⟩,⟨(R Z2240 u108 108),(R Z6983 u94 94),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u106 Z500 106),Z5102,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1402,(R Z6276 u108 108),Z1402,Z1402⟩,⟨(R Z2619 u52 52),(R (R Z7177 u82 82) u94 94),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3536⟩,⟨⟨Z689,(R (R Z5517 u48 48) u112 112),Z689,Z689⟩,⟨(R Z1627 u24 24),Z6666,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2881 u24 24) u52 52),(R (R Z7348 u94 94) u108 108),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,Z3756⟩⟩,⟨⟨⟨Z153,Z4386,Z153,Z153⟩,⟨Z973,(R (R Z5853 u48 48) u112 112),Z973,Z973⟩,⟨(R Z2028 u104 104),Z6848,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3182,(R Z7729 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4900 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1296,Z6136,Z1296,Z1296⟩,⟨Z2341,(R Z7045 u82 82),Z2341,Z2341⟩,Z3323⟩,⟨⟨(R u79 Z543 79),(R (R (R Z5153 u48 48) u100 100) u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1426,(R Z6432 u108 108),Z1426,Z1426⟩,⟨Z2700,(R (R Z7222 u82 82) u108 108),Z2700,Z2700⟩,Z3602⟩,⟨⟨Z719,Z5558,Z719,Z719⟩,⟨Z1782,Z6711,Z1782,Z1782⟩,⟨(R u113 Z2955 113),Z7425,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3882,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z751 79),(R (R Z5643 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1873,Z6740,Z1873,Z1873⟩,⟨(R u63 Z3023 63),Z7606,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4606 u48 48) u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1142,Z5966,Z1142,Z1142⟩,⟨(R Z2105 u42 42),(R Z6896 u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3225 u94 94),(R Z7848 u108 108),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4981 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1338 u82 82),(R (R Z6192 u82 82) u94 94),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u106 Z2392 106),Z7110,(R u106 Z2392 106),(R u106 Z2392 106)⟩,Z3412⟩,⟨⟨Z605,(R Z5257 u84 84),Z605,Z605⟩,⟨Z1492,(R Z6528 u94 94),Z1492,Z1492⟩,⟨(R Z2776 u22 22),(R (R Z7267 u82 82) u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4038,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z789 79),(R (R Z5728 u48 48) u112 112),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1923 u97 97),(R Z6768 u94 94),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z3071,(R Z7642 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R Z270 u22 22),Z4757,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z6027,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u106 (R u98 Z2180 98) 106),(R Z6935 u94 94),(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z484 u42 42),Z5027,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1389,Z6234,Z1389,Z1389⟩,⟨(R u113 Z2531 113),Z7144,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3491⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5303 u48 48) u84 84) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1519,(R Z6611 u108 108),Z1519,Z1519⟩,⟨(R u63 Z2821 63),(R Z7321 u94 94),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4206 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z889 u22 22),(R (R (R Z5785 u48 48) u100 100) u112 112),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u98 Z1967 98),Z6823,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u63 Z3140 63),Z7684,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z4855 u48 48) u112 112),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1283,Z6088,Z1283,Z1283⟩,⟨Z2252,Z7003,Z2252,Z2252⟩,(R u63 Z3273 63)⟩,⟨⟨(R u106 Z504 106),(R (R Z5111 u48 48) u112 112),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1406,Z6288,Z1406,Z1406⟩,⟨(R u116 (R u113 Z2624 113) 116),(R (R Z7183 u82 82) u108 108),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3543⟩,⟨⟨Z693,(R Z5522 u100 100),Z693,Z693⟩,⟨(R Z1631 u24 24),(R Z6674 u108 108),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u116 (R u88 Z2898 88) 116),Z7369,(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩,Z3771⟩⟩,⟨⟨⟨Z161,Z4426,Z161,Z161⟩,⟨(R (R Z996 u24 24) u52 52),(R (R Z5863 u48 48) u112 112),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨(R u40 Z2034 40),Z6855,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z3192,Z7785,Z3192,Z3192⟩⟩,⟨⟨Z349,(R (R Z4917 u48 48) u112 112),Z349,Z349⟩,⟨Z1300,(R Z6150 u108 108),Z1300,Z1300⟩,⟨Z2345,Z7056,Z2345,Z2345⟩,Z3327⟩,⟨⟨(R u79 Z551 79),(R (R Z5179 u48 48) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1433,Z6446,Z1433,Z1433⟩,⟨(R u49 Z2717 49),(R Z7230 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3616⟩,⟨⟨(R Z723 u94 94),(R (R Z5573 u48 48) u112 112),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1788,Z6716,Z1788,Z1788⟩,⟨Z2965,(R (R Z7439 u94 94) u108 108),Z2965,Z2965⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z755 79),(R (R Z5659 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1894,Z6747,Z1894,Z1894⟩,⟨(R u63 Z3035 63),Z7622,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4678 u48 48) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1156 88),(R Z5986 u94 94),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2110 106),(R Z6908 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R Z3229 u94 94)⟩,⟨⟨(R u65 Z446 65),Z4991,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,(R Z6204 u82 82),Z1343,Z1343⟩,⟨Z2401,Z7116,Z2401,Z2401⟩,Z3420⟩,⟨⟨(R Z614 u108 108),(R Z5266 u84 84),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1496 u94 94),Z6572,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2781,(R Z7282 u82 82),Z2781,Z2781⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4078,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5748 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1928 40),Z6781,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R Z3095 u52 52),Z7658,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4773 u84 84),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1247,(R Z6034 u82 82),Z1247,Z1247⟩,⟨Z2189,Z6970,Z2189,Z2189⟩,(R u127 Z3257 127)⟩,⟨⟨(R u106 Z489 106),(R (R Z5051 u48 48) u112 112),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1394,Z6246,Z1394,Z1394⟩,⟨(R u113 Z2538 113),Z7151,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3498⟩,⟨⟨(R u79 Z659 79),Z5443,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6624,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2837 127),Z7331,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4238 u48 48) u84 84) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z935,(R (R Z5811 u48 48) u112 112),Z935,Z935⟩,⟨Z1977,Z6828,Z1977,Z1977⟩,⟨(R u127 Z3154 127),(R (R Z7707 u94 94) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4864 u48 48) u100 100) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1288,Z6099,Z1288,Z1288⟩,⟨(R Z2267 u48 48),Z7025,(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z518 15),Z5127,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1410,(R Z6330 u108 108),Z1410,Z1410⟩,⟨(R u113 Z2635 113),(R (R Z7191 u82 82) u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3561⟩,⟨⟨Z697,Z5533,Z697,Z697⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6686 u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2921 49),(R Z7388 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3810⟩⟩,⟨⟨⟨Z165,Z4470,Z165,Z165⟩,⟨(R Z1046 u22 22),(R (R Z5870 u48 48) u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u40 Z2042 40),(R Z6874 u108 108),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z3197,Z7793,Z3197,Z3197⟩⟩,⟨⟨(R u88 Z382 88),(R Z4926 u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1304,Z6162,Z1304,Z1304⟩,⟨Z2358,Z7067,Z2358,Z2358⟩,Z3353⟩,⟨⟨Z562,(R (R Z5189 u48 48) u112 112),Z562,Z562⟩,⟨(R Z1442 u84 84),Z6472,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2732 113),(R (R Z7239 u82 82) u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3620⟩,⟨⟨(R u15 Z735 15),(R (R Z5583 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1810,Z6723,Z1810,Z1810⟩,⟨Z2987,(R Z7567 u94 94),Z2987,Z2987⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3982 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z760 15),(R (R Z5676 u48 48) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1901,(R Z6752 u82 82),Z1901,Z1901⟩,⟨(R u127 Z3049 127),Z7629,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4710 u48 48) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z6000,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2121,Z6917,Z2121,Z2121⟩,(R u63 Z3238 63)⟩,⟨⟨(R u65 Z452 65),Z5003,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1364,(R (R Z6216 u82 82) u108 108),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7122 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3456⟩,⟨⟨Z618,(R (R Z5275 u84 84) u100 100),Z618,Z618⟩,⟨Z1503,Z6588,Z1503,Z1503⟩,⟨(R u86 Z2789 86),(R Z7289 u82 82),(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3701⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4122 u84 84),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5757 u48 48) u100 100) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z1939 40),Z6791,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u116 Z3106 116),Z7665,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u86 Z283 86),(R (R Z4809 u48 48) u112 112),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1260,Z6070,Z1260,Z1260⟩,⟨Z2235,(R Z6977 u108 108),Z2235,Z2235⟩,(R u127 Z3261 127)⟩,⟨⟨Z496,(R Z5062 u84 84),Z496,Z496⟩,⟨Z1398,Z6262,Z1398,Z1398⟩,⟨(R u49 Z2550 49),(R Z7165 u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3521⟩,⟨⟨Z676,Z5509,Z676,Z676⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6654 u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2850 127),Z7339,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4354 u48 48) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z966 u84 84),(R (R Z5828 u48 48) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2019,(R (R Z6834 u94 94) u108 108),Z2019,Z2019⟩,⟨(R u127 Z3165 127),(R (R Z7718 u94 94) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4890 u48 48) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1292,Z6106,Z1292,Z1292⟩,⟨Z2318,(R Z7040 u82 82),Z2318,Z2318⟩,Z3318⟩,⟨⟨(R u15 Z529 15),(R Z5138 u100 100),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1414,Z6404,Z1414,Z1414⟩,⟨(R u116 (R (R Z2695 u84 84) u114 114) 116),(R (R Z7216 u82 82) u94 94),(R u116 (R (R Z2695 u84 84) u114 114) 116),(R u116 (R (R Z2695 u84 84) u114 114) 116)⟩,Z3579⟩,⟨⟨Z708,(R Z5545 u100 100),Z708,Z708⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u114 114),Z6696,(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u114 114),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u114 114)⟩,⟨(R u113 Z2946 113),Z7397,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3817⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4510,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u86 Z1058 86),Z5954,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R u40 Z2051 40) u48 48),Z6883,(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,⟨Z3201,Z7807,Z3201,Z3201⟩⟩,⟨⟨(R u88 Z396 88),(R Z4935 u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1308,Z6168,Z1308,Z1308⟩,⟨(R (R Z2374 u42 42) u48 48),Z7095,(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,Z3375⟩,⟨⟨Z581,(R (R (R Z5231 u48 48) u84 84) u112 112),Z581,Z581⟩,⟨Z1452,(R Z6498 u94 94),Z1452,Z1452⟩,⟨(R u113 Z2743 113),(R (R Z7247 u82 82) u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3647⟩,⟨⟨(R u79 Z743 79),Z5599,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6729,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u106 Z2994 106),Z7577,(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z748 79),(R Z5615 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z1836 40),Z6736,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u106 Z3007 106),Z7597,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z194,Z4542,Z194,Z194⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z5960,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2096,Z6892,Z2096,Z2096⟩,⟨Z3215,(R Z7835 u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4975 u48 48) u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z6184 u82 82),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2383,Z7106,Z2383,Z2383⟩,Z3395⟩,⟨⟨Z599,(R Z5245 u84 84),Z599,Z599⟩,⟨Z1471,(R (R Z6514 u94 94) u108 108),Z1471,Z1471⟩,⟨Z2767,(R Z7263 u82 82),Z2767,Z2767⟩,Z3665⟩⟩,⟨⟨⟨Z35,Z4026,Z35,Z35⟩,⟨(R u79 Z785 79),(R Z5716 u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1919 u97 97),(R Z6760 u82 82),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u127 Z3061 127),(R (R Z7638 u94 94) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z258,(R (R Z4747 u48 48) u112 112),Z258,Z258⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z6012 u108 108),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u106 (R u98 Z2171 98) 106),Z6926,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,(R u127 Z3250 127)⟩,⟨⟨Z476,(R (R (R Z5017 u48 48) u100 100) u112 112),Z476,Z476⟩,⟨Z1375,(R Z6230 u82 82),Z1375,Z1375⟩,⟨(R u49 Z2518 49),Z7137,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3467⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5288 u48 48) u84 84) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1512,Z6606,Z1512,Z1512⟩,⟨(R Z2800 u114 114),Z7303,(R Z2800 u114 114),(R Z2800 u114 114)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4174 u48 48) u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z886 u22 22),(R (R (R Z5779 u48 48) u100 100) u112 112),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u98 Z1957 98),(R Z6818 u94 94),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z3124,(R Z7680 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u86 Z290 86),Z4838,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1273,(R Z6083 u108 108),Z1273,Z1273⟩,⟨Z2241,(R Z6984 u94 94),Z2241,Z2241⟩,(R u63 Z3268 63)⟩,⟨⟨(R u106 Z501 106),Z5103,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1403,Z6278,Z1403,Z1403⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z7179 u82 82),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3539⟩,⟨⟨Z690,Z5518,Z690,Z690⟩,⟨(R Z1628 u24 24),Z6668,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u116 Z2886 116),(R Z7349 u94 94),(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z3763⟩⟩,⟨⟨⟨Z158,(R (R Z4406 u48 48) u112 112),Z158,Z158⟩,⟨Z978,(R (R Z5857 u48 48) u112 112),Z978,Z978⟩,⟨Z2029,(R Z6851 u108 108),Z2029,Z2029⟩,⟨Z3186,(R Z7732 u94 94),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z343 79),Z4908,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1297,Z6138,Z1297,Z1297⟩,⟨Z2342,(R Z7047 u82 82),Z2342,Z2342⟩,Z3324⟩,⟨⟨(R u79 Z544 79),(R Z5156 u100 100),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1427,Z6436,Z1427,Z1427⟩,⟨(R u49 Z2706 49),(R Z7226 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3613⟩,⟨⟨(R Z720 u94 94),Z5561,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1785,Z6712,Z1785,Z1785⟩,⟨(R u113 Z2956 113),Z7426,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z752 79),(R (R Z5647 u48 48) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1879,(R Z6743 u108 108),Z1879,Z1879⟩,⟨(R u63 Z3024 63),(R Z7607 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4614,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1151 u24 24),Z5968,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2107 u42 42),Z6900,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3226 u94 94),Z7851,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u65 Z437 65),Z4982,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z6198 u82 82),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u106 Z2393 106),Z7112,(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3415⟩,⟨⟨Z608,(R (R Z5258 u84 84) u100 100),Z608,Z608⟩,⟨Z1493,(R Z6530 u94 94),Z1493,Z1493⟩,⟨(R Z2777 u22 22),(R Z7271 u82 82),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4042,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z790 79),(R (R Z5739 u48 48) u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1924,(R Z6774 u108 108),Z1924,Z1924⟩,⟨Z3087,Z7654,Z3087,Z3087⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4764 u48 48) u112 112),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1235,Z6028,Z1235,Z1235⟩,⟨(R u106 Z2181 106),(R Z6960 u94 94),(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z485 u42 42),(R (R Z5032 u48 48) u112 112),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1390,Z6242,Z1390,Z1390⟩,⟨(R u113 Z2533 113),Z7146,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3493⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5307 u48 48) u84 84) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1522 u22 22),(R Z6612 u108 108),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u63 Z2824 63),Z7324,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4210 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z917,(R (R Z5792 u48 48) u112 112),Z917,Z917⟩,⟨(R u98 Z1968 98),(R Z6824 u108 108),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u127 Z3151 127),Z7687,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z295,Z4858,Z295,Z295⟩,⟨Z1285,Z6094,Z1285,Z1285⟩,⟨Z2262,Z7007,Z2262,Z2262⟩,(R u127 Z3291 127)⟩,⟨⟨(R u106 Z505 106),Z5114,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1407,Z6290,Z1407,Z1407⟩,⟨(R u113 Z2632 113),(R Z7184 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3553⟩,⟨⟨Z694,(R (R Z5528 u48 48) u112 112),Z694,Z694⟩,⟨(R u88 Z1649 88),(R Z6676 u108 108),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u116 (R u88 Z2903 88) 116),Z7373,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩,Z3773⟩⟩,⟨⟨⟨Z162,Z4450,Z162,Z162⟩,⟨Z1023,(R (R Z5864 u48 48) u112 112),Z1023,Z1023⟩,⟨(R u40 Z2036 40),(R Z6858 u108 108),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z3194,Z7786,Z3194,Z3194⟩⟩,⟨⟨Z353,Z4920,Z353,Z353⟩,⟨Z1301,(R Z6151 u108 108),Z1301,Z1301⟩,⟨Z2347,(R Z7057 u94 94),Z2347,Z2347⟩,Z3345⟩,⟨⟨(R u79 Z555 79),(R (R Z5183 u48 48) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1436,Z6447,Z1436,Z1436⟩,⟨(R u49 Z2719 49),(R (R Z7233 u82 82) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3617⟩,⟨⟨(R u15 Z726 15),(R (R Z5577 u48 48) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1789,Z6719,Z1789,Z1789⟩,⟨Z2972,(R Z7442 u94 94),Z2972,Z2972⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3959 u48 48) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z757 79),Z5662,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1896,(R Z6748 u82 82),Z1896,Z1896⟩,⟨(R u63 Z3036 63),(R Z7623 u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4682,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1159 88),Z5995,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2112 106),(R Z6911 u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u65 Z447 65),(R (R Z4998 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1345,(R Z6210 u82 82),Z1345,Z1345⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7117,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3434⟩,⟨⟨(R Z615 u108 108),(R Z5267 u84 84),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1497 u94 94),Z6580,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2782,(R (R Z7283 u82 82) u108 108),Z2782,Z2782⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4106 u48 48) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5749 u48 48) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1932,(R Z6782 u94 94),Z1932,Z1932⟩,⟨(R Z3096 u52 52),Z7659,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z277,(R (R Z4774 u84 84) u100 100),Z277,Z277⟩,⟨Z1248,Z6038,Z1248,Z1248⟩,⟨Z2191,(R Z6971 u94 94),Z2191,Z2191⟩,(R u127 Z3258 127)⟩,⟨⟨Z491,(R (R Z5052 u48 48) u112 112),Z491,Z491⟩,⟨Z1395,Z6248,Z1395,Z1395⟩,⟨(R (R u113 (R Z2540 u97 97) 113) u114 114),Z7161,(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R u113 (R Z2540 u97 97) 113) u114 114)⟩,Z3510⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5469 u48 48) u100 100) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6626,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2840 127),(R Z7332 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4242 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z936,(R (R Z5812 u48 48) u112 112),Z936,Z936⟩,⟨(R u40 Z1978 40),(R Z6830 u94 94),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z3162 127),(R Z7708 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4867 u100 100),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1289,Z6100,Z1289,Z1289⟩,⟨Z2295,(R Z7027 u108 108),Z2295,Z2295⟩,(R u127 Z3297 127)⟩,⟨⟨(R u15 Z519 15),(R Z5128 u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1411,(R Z6332 u108 108),Z1411,Z1411⟩,⟨(R u113 Z2636 113),(R Z7193 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3572⟩,⟨⟨Z702,(R (R Z5538 u48 48) u112 112),Z702,Z702⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6687 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2932 49),(R Z7391 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3813⟩⟩,⟨⟨⟨Z172,Z4478,Z172,Z172⟩,⟨(R Z1048 u22 22),(R (R Z5871 u48 48) u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u40 Z2043 40),(R Z6876 u108 108),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z3198,Z7796,Z3198,Z3198⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4927 u84 84) u100 100),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1305,Z6164,Z1305,Z1305⟩,⟨Z2368,Z7070,Z2368,Z2368⟩,Z3357⟩,⟨⟨Z565,(R Z5222 u84 84),Z565,Z565⟩,⟨(R Z1445 u84 84),(R Z6474 u108 108),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2733 113),(R (R (R Z7243 u82 82) u94 94) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3642⟩,⟨⟨(R u15 Z737 15),Z5587,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1812 u97 97) u100 100),Z6725,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R Z2989 u42 42),Z7569,(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3994,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z761 15),(R (R Z5698 u48 48) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1905,(R (R Z6753 u82 82) u94 94),Z1905,Z1905⟩,⟨(R u127 Z3050 127),Z7632,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4714 u48 48) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z6006,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2135 u97 97),Z6919,(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u63 Z3242 63)⟩,⟨⟨Z455,(R (R Z5008 u48 48) u112 112),Z455,Z455⟩,⟨Z1366,(R Z6218 u82 82),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7123 u94 94) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3458⟩,⟨⟨(R u15 Z621 15),(R (R Z5276 u84 84) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1504,Z6594,Z1504,Z1504⟩,⟨Z2793,(R Z7292 u82 82),Z2793,Z2793⟩,Z3703⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4138,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5762 u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1940 40),(R Z6807 u94 94),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u116 Z3108 116),Z7666,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4816 u100 100),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1262,Z6072,Z1262,Z1262⟩,⟨(R Z2236 u108 108),Z6978,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3263 127)⟩,⟨⟨Z497,(R (R Z5063 u84 84) u100 100),Z497,Z497⟩,⟨Z1399,Z6270,Z1399,Z1399⟩,⟨Z2594,(R Z7166 u108 108),Z2594,Z2594⟩,Z3522⟩,⟨⟨Z682,Z5510,Z682,Z682⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6655 u108 108),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2852 127),Z7341,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3746⟩⟩,⟨⟨⟨Z139,Z4370,Z139,Z139⟩,⟨(R Z967 u84 84),(R (R Z5832 u48 48) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2024 u104 104),(R Z6835 u94 94),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3166 127),(R Z7722 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4894 u48 48) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1293,Z6120,Z1293,Z1293⟩,⟨Z2319,(R Z7041 u82 82),Z2319,Z2319⟩,Z3320⟩,⟨⟨(R u15 Z530 15),(R (R Z5144 u48 48) u112 112),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1421,Z6416,Z1421,Z1421⟩,⟨(R u116 (R (R (R Z2696 u84 84) u100 100) u114 114) 116),(R Z7218 u82 82),(R u116 (R (R (R Z2696 u84 84) u100 100) u114 114) 116),(R u116 (R (R (R Z2696 u84 84) u100 100) u114 114) 116)⟩,Z3589⟩,⟨⟨Z710,(R (R (R Z5547 u48 48) u100 100) u112 112),Z710,Z710⟩,⟨Z1765,Z6699,Z1765,Z1765⟩,⟨(R u113 Z2947 113),Z7411,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4518,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1075,Z5955,Z1075,Z1075⟩,⟨(R (R u40 Z2052 40) u48 48),(R Z6884 u82 82),(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨Z3208,(R Z7810 u108 108),Z3208,Z3208⟩⟩,⟨⟨(R Z401 u104 104),Z4966,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1317,(R Z6170 u82 82),Z1317,Z1317⟩,⟨(R u106 Z2379 106),(R Z7096 u94 94),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3376⟩,⟨⟨Z585,(R Z5234 u84 84),Z585,Z585⟩,⟨Z1455,(R Z6500 u94 94),Z1455,Z1455⟩,⟨(R u113 Z2744 113),(R Z7257 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3649⟩,⟨⟨(R u79 Z744 79),(R (R Z5604 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1817 u97 97),Z6730,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u106 Z2997 106),(R Z7579 u94 94),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3878,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z749 79),(R (R Z5621 u48 48) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1842 u34 34) u52 52),(R Z6737 u94 94),(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,⟨(R u106 Z3010 106),Z7599,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u1 Z200 1),Z4550,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1129,(R Z5962 u82 82),Z1129,Z1129⟩,⟨Z2099,Z6893,Z2099,Z2099⟩,⟨Z3217,Z7842,Z3217,Z3217⟩⟩,⟨⟨(R u1 Z426 1),Z4978,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z6188 u82 82),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2384,(R Z7107 u94 94),Z2384,Z2384⟩,Z3397⟩,⟨⟨Z602,(R Z5247 u84 84),Z602,Z602⟩,⟨Z1490,(R (R Z6516 u94 94) u108 108),Z1490,Z1490⟩,⟨Z2774,(R Z7264 u82 82),Z2774,Z2774⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4030,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z786 79),(R (R Z5721 u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1920 u97 97),(R Z6762 u82 82),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u127 Z3062 127),(R Z7639 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z262,(R Z4751 u84 84),Z262,Z262⟩,⟨(R u88 (R u86 Z1224 86) 88),Z6016,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u106 Z2172 106),Z6928,(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u127 Z3251 127)⟩,⟨⟨(R Z482 u42 42),(R Z5019 u100 100),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1376,(R Z6231 u82 82),Z1376,Z1376⟩,⟨(R u49 Z2524 49),Z7139,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3488⟩,⟨⟨(R u79 Z646 79),(R Z5298 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1513,Z6608,Z1513,Z1513⟩,⟨(R u63 Z2814 63),Z7305,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4186,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z887 u22 22),(R (R (R Z5783 u48 48) u100 100) u112 112),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1958,Z6820,Z1958,Z1958⟩,⟨(R u63 Z3127 63),(R Z7681 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z291,Z4848,Z291,Z291⟩,⟨Z1274,(R Z6084 u108 108),Z1274,Z1274⟩,⟨Z2250,(R Z6986 u94 94),Z2250,Z2250⟩,(R u63 Z3269 63)⟩,⟨⟨Z502,Z5104,Z502,Z502⟩,⟨Z1404,Z6280,Z1404,Z1404⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z7180 u82 82),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3540⟩,⟨⟨Z691,Z5520,Z691,Z691⟩,⟨Z1629,Z6671,Z1629,Z1629⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z7351 u94 94),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,Z3765⟩⟩,⟨⟨⟨Z159,Z4410,Z159,Z159⟩,⟨Z984,(R (R Z5858 u48 48) u112 112),Z984,Z984⟩,⟨(R u40 Z2031 40),Z6852,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z3188,Z7774,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z344 79),Z4909,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1298,Z6146,Z1298,Z1298⟩,⟨Z2343,(R (R Z7048 u82 82) u108 108),Z2343,Z2343⟩,Z3325⟩,⟨⟨(R u79 Z545 79),(R (R Z5161 u48 48) u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1430,Z6442,Z1430,Z1430⟩,⟨(R u49 Z2707 49),(R (R Z7227 u82 82) u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3614⟩,⟨⟨(R Z721 u94 94),(R (R Z5562 u48 48) u112 112),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1786,Z6713,Z1786,Z1786⟩,⟨(R u113 Z2958 113),Z7428,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z753 79),(R (R Z5648 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1892,Z6744,Z1892,Z1892⟩,⟨(R u63 Z3025 63),Z7611,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4634 u48 48) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1153 u24 24),Z5980,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2108 u42 42),(R Z6901 u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R Z3227 u94 94)⟩,⟨⟨(R u65 Z440 65),(R (R Z4987 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z6200 u82 82),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2394,(R Z7113 u108 108),Z2394,Z2394⟩,Z3417⟩,⟨⟨Z612,(R Z5259 u84 84),Z612,Z612⟩,⟨(R Z1494 u94 94),(R Z6531 u94 94),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2778 u22 22),(R (R Z7278 u82 82) u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4054 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z811,(R (R Z5743 u48 48) u112 112),Z811,Z811⟩,⟨(R u40 Z1926 40),Z6777,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R Z3093 u52 52),(R Z7655 u108 108),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R Z272 u22 22),Z4767,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1236,Z6030,Z1236,Z1236⟩,⟨(R u106 (R u98 Z2182 98) 106),Z6962,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,(R u127 Z3255 127)⟩,⟨⟨Z486,(R (R Z5043 u48 48) u112 112),Z486,Z486⟩,⟨Z1392,Z6243,Z1392,Z1392⟩,⟨(R u113 Z2534 113),(R Z7147 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3495⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5308 u48 48) u84 84) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1553,Z6616,Z1553,Z1553⟩,⟨(R u63 Z2826 63),Z7328,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4218 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z922,(R (R Z5803 u48 48) u112 112),Z922,Z922⟩,⟨(R u98 Z1969 98),Z6825,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u127 Z3152 127),(R (R Z7700 u94 94) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4859 u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1286,Z6096,Z1286,Z1286⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z7011 u108 108),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,(R u127 Z3292 127)⟩,⟨⟨Z506,Z5115,Z506,Z506⟩,⟨Z1408,Z6291,Z1408,Z1408⟩,⟨(R u113 Z2633 113),(R Z7186 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3557⟩,⟨⟨Z695,Z5531,Z695,Z695⟩,⟨(R u88 Z1650 88),(R Z6682 u108 108),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2912,Z7375,Z2912,Z2912⟩,Z3774⟩⟩,⟨⟨⟨Z163,(R (R Z4454 u48 48) u112 112),Z163,Z163⟩,⟨Z1037,(R (R Z5865 u48 48) u112 112),Z1037,Z1037⟩,⟨(R u40 Z2037 40),Z6862,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z3195,(R Z7789 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u40 Z366 40),(R Z4923 u84 84),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1302,(R Z6152 u108 108),Z1302,Z1302⟩,⟨Z2348,Z7064,Z2348,Z2348⟩,Z3351⟩,⟨⟨(R u79 Z556 79),(R (R Z5187 u48 48) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1439,Z6448,Z1439,Z1439⟩,⟨(R u113 Z2727 113),(R Z7236 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3618⟩,⟨⟨(R u15 Z727 15),(R (R Z5581 u48 48) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1808,(R Z6720 u94 94),Z1808,Z1808⟩,⟨Z2978,Z7467,Z2978,Z2978⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3974,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z758,(R (R (R Z5668 u48 48) u100 100) u112 112),Z758,Z758⟩,⟨Z1899,(R Z6749 u82 82),Z1899,Z1899⟩,⟨(R u63 Z3037 63),(R Z7625 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4694 u48 48) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1162 88),Z5996,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2113 106),(R (R Z6912 u82 82) u108 108),(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u65 Z449 65),Z5001,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1362,(R Z6212 u82 82),Z1362,Z1362⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7119 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3437⟩,⟨⟨(R Z616 u108 108),(R (R Z5269 u84 84) u100 100),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1499,(R Z6583 u108 108),Z1499,Z1499⟩,⟨Z2787,(R (R Z7285 u82 82) u108 108),Z2787,Z2787⟩,Z3696⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4110,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5752,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1934,Z6784,Z1934,Z1934⟩,⟨(R Z3097 u52 52),(R Z7662 u108 108),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u86 Z281 86),(R (R (R Z4780 u48 48) u84 84) u112 112),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1257,(R Z6058 u94 94),Z1257,Z1257⟩,⟨Z2214,Z6973,Z2214,Z2214⟩,(R u127 Z3259 127)⟩,⟨⟨(R u106 Z492 106),(R (R Z5053 u48 48) u112 112),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1396,(R Z6250 u94 94),Z1396,Z1396⟩,⟨(R u49 Z2546 49),Z7162,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3512⟩,⟨⟨Z669,(R (R Z5477 u48 48) u112 112),Z669,Z669⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6627,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2846 127),Z7334,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4246 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z941,(R (R Z5813 u48 48) u112 112),Z941,Z941⟩,⟨Z2015,(R Z6831 u94 94),Z2015,Z2015⟩,⟨(R u127 Z3163 127),(R Z7710 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4872 u48 48) u112 112),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1290,(R Z6102 u82 82),Z1290,Z1290⟩,⟨Z2300,(R Z7029 u108 108),Z2300,Z2300⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z524 15),(R (R Z5134 u48 48) u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1412,Z6336,Z1412,Z1412⟩,⟨(R u116 Z2678 116),(R Z7201 u82 82),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3575⟩,⟨⟨Z704,Z5541,Z704,Z704⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6688 u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2940 113),Z7393,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3814⟩⟩,⟨⟨⟨Z178,(R (R Z4498 u48 48) u112 112),Z178,Z178⟩,⟨(R u86 Z1051 86),Z5891,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u40 Z2046 40),(R Z6877 u108 108),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z3199,(R Z7803 u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u88 Z391 88),(R Z4928 u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1306,Z6166,Z1306,Z1306⟩,⟨(R (R Z2369 u42 42) u48 48),(R Z7071 u94 94),(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,Z3372⟩,⟨⟨Z579,(R Z5224 u84 84),Z579,Z579⟩,⟨(R Z1446 u84 84),(R Z6476 u108 108),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u113 Z2738 113),(R (R Z7244 u82 82) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3644⟩,⟨⟨(R u15 Z741 15),(R (R Z5594 u48 48) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z6726 u108 108),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R Z2990 u42 42),(R Z7573 u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3998,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z763 15),(R (R Z5704 u48 48) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1906,(R Z6755 u82 82),Z1906,Z1906⟩,⟨(R u127 Z3051 127),(R Z7634 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z244,(R (R Z4718 u48 48) u112 112),Z244,Z244⟩,⟨(R u88 (R u86 Z1212 86) 88),Z6008,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 (R u98 Z2167 98) 106),Z6920,(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,(R u63 Z3247 63)⟩,⟨⟨Z459,Z5010,Z459,Z459⟩,⟨Z1369,(R Z6220 u82 82),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7124 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3460⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5281 u48 48) u84 84) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1506,Z6596,Z1506,Z1506⟩,⟨(R u86 Z2794 86),Z7294,(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3704⟩⟩,⟨⟨⟨Z88,Z4142,Z88,Z88⟩,⟨Z878,(R (R (R Z5764 u48 48) u100 100) u112 112),Z878,Z878⟩,⟨Z1944,(R Z6813 u108 108),Z1944,Z1944⟩,⟨(R u116 Z3112 116),(R Z7673 u108 108),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z4822 u48 48) u112 112),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1264,Z6078,Z1264,Z1264⟩,⟨(R Z2237 u108 108),Z6980,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3264⟩,⟨⟨(R u106 Z498 106),(R Z5072 u84 84),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1400,Z6272,Z1400,Z1400⟩,⟨(R u49 Z2608 49),Z7172,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3524⟩,⟨⟨Z685,Z5512,Z685,Z685⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6656 u108 108),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2855,Z7342,Z2855,Z2855⟩,Z3747⟩⟩,⟨⟨⟨Z141,Z4374,Z141,Z141⟩,⟨Z969,(R (R Z5833 u48 48) u112 112),Z969,Z969⟩,⟨(R Z2025 u104 104),(R Z6837 u94 94),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3175,(R (R Z7725 u94 94) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4898 u48 48) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1294,Z6124,Z1294,Z1294⟩,⟨Z2338,(R (R Z7042 u82 82) u94 94),Z2338,Z2338⟩,Z3321⟩,⟨⟨(R u15 Z531 15),Z5147,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1423,Z6428,Z1423,Z1423⟩,⟨(R u116 (R (R (R Z2697 u84 84) u100 100) u114 114) 116),(R Z7219 u82 82),(R u116 (R (R (R Z2697 u84 84) u100 100) u114 114) 116),(R u116 (R (R (R Z2697 u84 84) u100 100) u114 114) 116)⟩,Z3591⟩,⟨⟨Z715,(R Z5550 u100 100),Z715,Z715⟩,⟨Z1770,Z6700,Z1770,Z1770⟩,⟨(R u113 Z2952 113),(R Z7412 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4522,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5957,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u40 Z2053 40),Z6885,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z3209,(R Z7811 u108 108),Z3209,Z3209⟩⟩,⟨⟨Z406,Z4968,Z406,Z406⟩,⟨Z1318,(R Z6172 u82 82),Z1318,Z1318⟩,⟨(R u106 Z2380 106),Z7098,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3378⟩,⟨⟨Z588,(R Z5236 u84 84),Z588,Z588⟩,⟨Z1456,(R Z6502 u94 94),Z1456,Z1456⟩,⟨(R u113 Z2745 113),(R Z7259 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3652⟩,⟨⟨(R u79 Z745 79),Z5606,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 Z1823 40),(R Z6731 u82 82),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u106 Z3001 106),(R Z7582 u94 94),(R u106 Z3001 106),(R u106 Z3001 106)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3881,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z750 79),(R (R Z5628 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1871,Z6739,Z1871,Z1871⟩,⟨(R Z3013 u114 114),Z7604,(R Z3013 u114 114),(R Z3013 u114 114)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4574 u48 48) u100 100) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1141,(R Z5964 u82 82),Z1141,Z1141⟩,⟨(R Z2104 u42 42),Z6895,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3224,(R Z7845 u108 108),Z3224,Z3224⟩⟩,⟨⟨Z429,Z4980,Z429,Z429⟩,⟨(R Z1337 u94 94),(R (R Z6190 u82 82) u94 94),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u106 Z2391 106),Z7109,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3405⟩,⟨⟨Z603,(R (R Z5248 u84 84) u100 100),Z603,Z603⟩,⟨Z1491,(R Z6519 u94 94),Z1491,Z1491⟩,⟨(R Z2775 u22 22),(R Z7266 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4034 u48 48) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z787 79),Z5723,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1922 u97 97),(R Z6763 u82 82),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u127 Z3063 127),(R Z7641 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z269,Z4756,Z269,Z269⟩,⟨(R u88 Z1228 88),Z6022,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u106 (R u98 Z2179 98) 106),Z6934,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,(R u127 Z3252 127)⟩,⟨⟨(R Z483 u42 42),(R (R Z5025 u48 48) u112 112),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1388,(R Z6232 u82 82),Z1388,Z1388⟩,⟨(R u113 Z2530 113),Z7143,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3489⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5299 u48 48) u84 84) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1516,(R Z6610 u108 108),Z1516,Z1516⟩,⟨(R u63 Z2815 63),Z7306,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3725⟩⟩,⟨⟨⟨Z113,(R Z4198 u84 84),Z113,Z113⟩,⟨Z888,(R (R (R Z5784 u48 48) u100 100) u112 112),Z888,Z888⟩,⟨Z1959,Z6821,Z1959,Z1959⟩,⟨(R u63 Z3128 63),Z7683,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4849 u100 100),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1282,Z6086,Z1282,Z1282⟩,⟨Z2251,(R (R Z6987 u94 94) u108 108),Z2251,Z2251⟩,(R u63 Z3271 63)⟩,⟨⟨(R u106 Z503 106),(R Z5105 u100 100),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1405,Z6286,Z1405,Z1405⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z7182 u82 82),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3542⟩,⟨⟨Z692,Z5521,Z692,Z692⟩,⟨(R Z1630 u24 24),Z6672,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u116 Z2896 116),(R Z7352 u94 94),(R u116 Z2896 116),(R u116 Z2896 116)⟩,Z3769⟩⟩,⟨⟨⟨Z160,Z4419,Z160,Z160⟩,⟨(R (R Z995 u24 24) u52 52),(R (R Z5859 u48 48) u112 112),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R u40 Z2033 40),Z6854,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z3190,Z7775,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z346 79),Z4910,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1299,Z6148,Z1299,Z1299⟩,⟨Z2344,(R Z7052 u82 82),Z2344,Z2344⟩,Z3326⟩,⟨⟨(R u79 Z550 79),(R (R Z5168 u48 48) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1432,Z6444,Z1432,Z1432⟩,⟨(R u49 Z2712 49),(R Z7229 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3615⟩,⟨⟨(R Z722 u94 94),Z5565,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1787,(R Z6714 u82 82),Z1787,Z1787⟩,⟨Z2961,(R Z7429 u108 108),Z2961,Z2961⟩,Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z754 79),(R Z5653 u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1893,Z6746,Z1893,Z1893⟩,⟨(R u63 Z3031 63),Z7621,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4674,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1154 u24 24),Z5984,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2109,(R Z6905 u82 82),Z2109,Z2109⟩,(R Z3228 u94 94)⟩,⟨⟨(R u65 Z441 65),Z4989,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1341,(R Z6202 u82 82),Z1341,Z1341⟩,⟨(R Z2398 u112 112),Z7114,(R Z2398 u112 112),(R Z2398 u112 112)⟩,Z3418⟩,⟨⟨(R Z613 u108 108),(R (R (R Z5264 u48 48) u84 84) u112 112),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1495 u94 94),(R Z6532 u94 94),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2779 u22 22),(R Z7281 u82 82),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4070,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5747 u48 48) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z1927 40),Z6778,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z3094,Z7656,Z3094,Z3094⟩⟩,⟨⟨(R Z273 u22 22),(R Z4770 u84 84),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1241,Z6031,Z1241,Z1241⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6966 u108 108),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,(R u127 Z3256 127)⟩,⟨⟨Z488,(R (R Z5047 u48 48) u112 112),Z488,Z488⟩,⟨Z1393,Z6244,Z1393,Z1393⟩,⟨(R u113 Z2536 113),Z7150,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3496⟩,⟨⟨(R u79 Z658 79),Z5430,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6622,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2834 127),Z7330,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4234 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z934,(R (R Z5807 u48 48) u112 112),Z934,Z934⟩,⟨(R Z1974 u104 104),Z6827,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z3153 127),(R Z7704 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4860 u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1287,Z6098,Z1287,Z1287⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z7022 u108 108),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,(R u127 Z3294 127)⟩,⟨⟨Z512,(R (R Z5123 u48 48) u112 112),Z512,Z512⟩,⟨Z1409,Z6316,Z1409,Z1409⟩,⟨(R u113 Z2634 113),(R Z7187 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3559⟩,⟨⟨Z696,(R Z5532 u100 100),Z696,Z696⟩,⟨(R Z1655 u94 94),(R Z6684 u108 108),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2920 49),Z7376,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3792⟩⟩,⟨⟨⟨Z164,Z4458,Z164,Z164⟩,⟨Z1038,(R (R Z5869 u48 48) u112 112),Z1038,Z1038⟩,⟨(R u40 Z2040 40),Z6873,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3196,(R Z7790 u108 108),Z3196,Z3196⟩⟩,⟨⟨(R Z374 u24 24),(R Z4924 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1303,Z6156,Z1303,Z1303⟩,⟨Z2357,Z7066,Z2357,Z2357⟩,Z3352⟩,⟨⟨(R u79 Z557 79),(R (R Z5188 u48 48) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1441 u84 84),Z6460,(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u113 Z2731 113),(R Z7237 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3619⟩,⟨⟨(R u15 Z730 15),(R (R Z5582 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1809,Z6722,Z1809,Z1809⟩,⟨(R Z2986 u42 42),Z7488,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3978,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z759 15),(R Z5671 u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1900,(R Z6751 u82 82),Z1900,Z1900⟩,⟨(R u127 Z3045 127),(R Z7626 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4698,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1181,Z5998,Z1181,Z1181⟩,⟨(R u106 Z2115 106),(R Z6916 u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u65 Z450 65),(R Z5002 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1363,(R (R Z6214 u82 82) u108 108),Z1363,Z1363⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7120 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3451⟩,⟨⟨(R Z617 u108 108),(R (R (R (R Z5273 u48 48) u84 84) u100 100) u112 112),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1501,(R Z6584 u108 108),Z1501,Z1501⟩,⟨(R u86 Z2788 86),(R (R Z7286 u82 82) u108 108),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4114,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5753 u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1938 40),(R Z6788 u108 108),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u116 Z3099 116),Z7663,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z282,(R Z4783 u84 84),Z282,Z282⟩,⟨Z1259,Z6068,Z1259,Z1259⟩,⟨Z2229,Z6976,Z2229,Z2229⟩,(R u127 Z3260 127)⟩,⟨⟨(R u106 Z495 106),(R Z5061 u84 84),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1397,Z6260,Z1397,Z1397⟩,⟨(R u49 Z2548 49),(R Z7163 u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3517⟩,⟨⟨Z671,(R (R Z5484 u48 48) u112 112),Z671,Z671⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6628,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z2849 127),(R Z7338 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4250 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z965 u84 84),(R (R Z5824 u48 48) u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2016,(R Z6833 u94 94),Z2016,Z2016⟩,⟨(R u127 Z3164 127),(R Z7711 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4879 u48 48) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1291,(R Z6104 u82 82),Z1291,Z1291⟩,⟨Z2313,(R Z7030 u108 108),Z2313,Z2313⟩,Z3317⟩,⟨⟨(R u15 Z525 15),Z5137,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1413,Z6342,Z1413,Z1413⟩,⟨(R u116 (R (R Z2694 u100 100) u114 114) 116),(R Z7215 u82 82),(R u116 (R (R Z2694 u100 100) u114 114) 116),(R u116 (R (R Z2694 u100 100) u114 114) 116)⟩,Z3577⟩,⟨⟨Z706,(R Z5543 u100 100),Z706,Z706⟩,⟨(R u106 (R u98 Z1756 98) 106),Z6694,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R u113 Z2943 113),Z7394,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3816⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4502,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u86 Z1057 86),Z5938,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u40 Z2049 40),Z6880,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z3200,Z7806,Z3200,Z3200⟩⟩,⟨⟨(R u88 Z393 88),(R (R (R Z4933 u48 48) u84 84) u112 112),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1307,Z6167,Z1307,Z1307⟩,⟨(R (R Z2370 u42 42) u48 48),Z7081,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,Z3373⟩,⟨⟨Z580,(R (R Z5225 u84 84) u100 100),Z580,Z580⟩,⟨Z1447,Z6491,Z1447,Z1447⟩,⟨(R u113 Z2739 113),(R (R Z7246 u82 82) u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3645⟩,⟨⟨(R u79 Z742 79),(R Z5598 u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6727,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R Z2991 u42 42),Z7576,(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4002,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z764 15),(R (R (R Z5713 u48 48) u100 100) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1911,(R Z6758 u82 82),Z1911,Z1911⟩,⟨(R u127 Z3056 127),(R Z7635 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z247,Z4722,Z247,Z247⟩,⟨(R u88 Z1218 88),(R Z6009 u108 108),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2168 106),(R Z6921 u94 94),(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R u127 Z3248 127)⟩,⟨⟨Z462,Z5011,Z462,Z462⟩,⟨Z1370,(R Z6226 u82 82),Z1370,Z1370⟩,⟨(R u49 Z2510 49),(R Z7126 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3463⟩,⟨⟨(R u15 Z630 15),(R Z5283 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1507,Z6599,Z1507,Z1507⟩,⟨(R u86 Z2795 86),(R Z7296 u94 94),(R u86 Z2795 86),(R u86 Z2795 86)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4146,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z879,(R Z5767 u100 100),Z879,Z879⟩,⟨(R u98 Z1955 98),Z6814,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u116 Z3115 116),Z7676,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z288,Z4825,Z288,Z288⟩,⟨Z1267,Z6080,Z1267,Z1267⟩,⟨(R Z2238 u108 108),Z6981,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3265 63)⟩,⟨⟨Z499,Z5090,Z499,Z499⟩,⟨Z1401,(R Z6274 u108 108),Z1401,Z1401⟩,⟨(R u49 Z2610 49),(R Z7175 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3525⟩,⟨⟨Z688,Z5513,Z688,Z688⟩,⟨Z1606,Z6660,Z1606,Z1606⟩,⟨Z2859,(R Z7345 u94 94),Z2859,Z2859⟩,Z3749⟩⟩,⟨⟨⟨Z147,Z4378,Z147,Z147⟩,⟨Z972,(R (R Z5834 u48 48) u112 112),Z972,Z972⟩,⟨(R Z2027 u104 104),(R Z6838 u94 94),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3177,(R (R Z7726 u94 94) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4899 u48 48) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1295,(R Z6128 u94 94),Z1295,Z1295⟩,⟨Z2340,(R Z7044 u82 82),Z2340,Z2340⟩,Z3322⟩,⟨⟨(R u79 Z539 79),(R Z5149 u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1424,(R Z6430 u108 108),Z1424,Z1424⟩,⟨(R u116 (R (R (R Z2699 u84 84) u100 100) u114 114) 116),(R Z7221 u82 82),(R u116 (R (R (R Z2699 u84 84) u100 100) u114 114) 116),(R u116 (R (R (R Z2699 u84 84) u100 100) u114 114) 116)⟩,Z3593⟩,⟨⟨(R Z718 u94 94),(R (R Z5555 u48 48) u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1773,Z6710,Z1773,Z1773⟩,⟨(R u113 Z2953 113),Z7422,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4534,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5958,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R (R u40 Z2054 40) u48 48),Z6889,(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,⟨Z3211,Z7814,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z414 1),(R Z4969 u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1324,(R Z6174 u82 82),Z1324,Z1324⟩,⟨(R u106 Z2381 106),Z7099,(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3380⟩,⟨⟨Z590,(R (R Z5237 u84 84) u100 100),Z590,Z590⟩,⟨Z1465,(R Z6510 u94 94),Z1465,Z1465⟩,⟨Z2750,(R (R Z7260 u82 82) u108 108),Z2750,Z2750⟩,Z3661⟩,⟨⟨(R u79 Z746 79),Z5607,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 Z1825 40),Z6733,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u106 Z3003 106),(R (R Z7583 u94 94) u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23882 ok23882)
