import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s35129 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440955) (lf 909808493555646484) (lf 90117)) (node (lf 88255274414894044026257412) (lf 8043537106642709839900) (lf 7674728343549600366652) (lf 88255274414894044026257412)) (node (lf 7047094341) (lf 9150593986731289870426) (lf 7047094341) (lf 7047094341)) (node (lf 13429788193594314408036) (lf 107759388057668) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11342520453) (lf 3211625) (lf 1098959680724369428) (lf 11342520453)) (node (lf 8633913991695749628042) (lf 117659019165736) (lf 114356457898064) (lf 8633913991695749628042)) (node (lf 15101206673) (lf 122606955347980) (lf 15101206673) (lf 15101206673)) (node (lf 112434676543674628493180980) (lf 120953527591004) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14161240211) (lf 11275624488) (lf 1098992666072973348) (lf 14161240211)) (node (lf 31339638579237) (lf 9150666019036560490540) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510733373595) (lf 122605479493652) (lf 121510733373595) (lf 121510733373595)) (node (lf 70926889558125) (lf 7453313342881852227592) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 51129237020685) (lf 1080987066810892384) (lf 7305793456577180106802) (lf 51129237020685)) (node (lf 7010609527555859234970) (lf 7896134307331279798330) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892581) (lf 105014769811498) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 6979616780) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335431) (lf 3162443) (lf 7674647256766074994708) (lf 1335431)) (node (lf 8486322021408760414342) (lf 117658213859356) (lf 990895279094595644) (lf 8486322021408760414342)) (node (lf 13893197963) (lf 115461539487826) (lf 13893197963) (lf 13893197963)) (node (lf 16040911055) (lf 122608834904134) (lf 16040911055) (lf 16040911055))) (node (node (lf 24740957921293) (lf 3252619) (lf 93465736462372) (lf 24740957921293)) (node (lf 33538124849165) (lf 1134999473396285480) (lf 33538124849165) (lf 33538124849165)) (node (lf 133605361344659) (lf 122609103093772) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130803) (lf 882780298318807048) (lf 16712130803) (lf 16712130803))) (node (node (lf 3691175943) (lf 1335348) (lf 7748461264554416341030) (lf 3691175943)) (node (lf 64325524299813) (lf 136351119769646) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725987057749) (lf 122608834625572) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664395965) (lf 7674728314962298044424) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 990895282853224596) (lf 94567664025616) (lf 9002947954557074407474) (lf 990895282853224596)) (node (lf 95509714816837451367415836) (lf 16643981396) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7852597349) (lf 105015306682418) (lf 7852597349) (lf 7852597349)) (node (lf 3293453) (lf 97863514603532) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483200005) (lf 3293523) (lf 7453331363877431509012) (lf 2483200005)) (node (lf 31338833158153) (lf 9298140883638609985564) (lf 9002956971651933814852) (lf 31338833158153)) (node (lf 114912858300615) (lf 891817738707189768) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175186128) (lf 122609103339594) (lf 16175186128) (lf 16175186128))) (node (node (lf 11745222791) (lf 3359103) (lf 945857082320945188) (lf 11745222791)) (node (lf 131403384938639) (lf 11543150636) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308438262509879364) (lf 134148203995148) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13872528070710259515496) (lf 666607518621007880) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10805747849) (lf 102265520816186) (lf 1098969576328986662) (lf 10805747849)) (node (lf 101717107957911) (lf 15033172020) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218653) (lf 12818677796) (lf 139103322218653) (lf 139103322218653)) (node (lf 909407) (lf 8117504215927661133832) (lf 909407) (lf 909407))) (node (node (lf 1826977) (lf 100065222246416) (lf 7748515317645549535288) (lf 1826977)) (node (lf 1564847) (lf 138555109113976) (lf 1564847) (lf 1564847)) (node (lf 108203214782563847118569510) (lf 105015709335608) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3178789) (lf 103361072824332) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3277149) (lf 909808495569223700) (lf 11208302727)) (node (lf 32438747488267) (lf 927833887449972776) (lf 9003002008747719229510) (lf 32438747488267)) (node (lf 7583965263) (lf 122604674154504) (lf 7583965263) (lf 7583965263)) (node (lf 16846315699) (lf 114356457824336) (lf 16846315699) (lf 16846315699))) (node (node (lf 114358941237384) (lf 981874338628845584) (lf 107759119400996) (lf 114358941237384)) (node (lf 1369155862459154472) (lf 131952938975276) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 1843415) (lf 1004410478975811604) (lf 1843415) (lf 1843415)) (node (lf 8389615675) (lf 747672312182259720) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107389979) (lf 16912449571) (lf 936842188229836842) (lf 6107389979)) (node (lf 16711622839) (lf 113261912113206) (lf 16711622839) (lf 16711622839)) (node (lf 106390194929471084095471648) (lf 936853736994242598) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1827007) (lf 882786895388639244) (lf 1827007) (lf 1827007))) (node (node (lf 15100813469) (lf 1080943082922999824) (lf 7748569360841078079544) (lf 15100813469)) (node (lf 5839118407) (lf 1008923970718318676) (lf 5839118407) (lf 5839118407)) (node (lf 7449976939) (lf 891820491177246788) (lf 7449976939) (lf 7449976939)) (node (lf 3359023) (lf 114356457701388) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 90119) (lf 3350935) (lf 81370840072212) (lf 90119)) (node (lf 88859811120685952419553314) (lf 94568469331996) (lf 8117459208518689669180) (lf 88859811120685952419553314)) (node (lf 1477237857751449668) (lf 9150666047623862812768) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 13429788193594314358828) (lf 1099000917779185732) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1006739467) (lf 3260781) (lf 882796790993436708) (lf 1006739467)) (node (lf 3020251149) (lf 136350717116456) (lf 9003002015344788996178) (lf 3020251149)) (node (lf 1728595) (lf 105015708942348) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863588) (lf 12818677864) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 29139004465171) (lf 1116985077504344104) (lf 120953527566372) (lf 29139004465171)) (node (lf 33538661834773) (lf 95663149187118) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956933029675210) (lf 122606686879780) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68726792364093) (lf 828737105475076104) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663781805736280076) (lf 702640712344371216) (lf 9002893911361545863218) (lf 85837127663781805736280076)) (node (lf 9224227823600260169882) (lf 8855419042361449857082) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876131) (lf 860288695843356722) (lf 1876131) (lf 1876131)) (node (lf 3252619) (lf 91266444738572) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 3342667) (lf 6936804515414115024916) (lf 1597579)) (node (lf 31338833174565) (lf 136349911810076) (lf 1098981670956892220) (lf 31338833174565)) (node (lf 14027415749) (lf 74773166129160) (lf 14027415749) (lf 14027415749)) (node (lf 1974385) (lf 1098987168514957382) (lf 1974385) (lf 1974385))) (node (node (lf 9887652997286160605188) (lf 3449251) (lf 891810587452260388) (lf 9887652997286160605188)) (node (lf 12617883818) (lf 9298122875837170237480) (lf 12617883818) (lf 12617883818)) (node (lf 1089990970752647314) (lf 115455096930316) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880279) (lf 74773770108936) (lf 16577880279) (lf 16577880279))) (node (node (lf 1499287) (lf 123156241842228) (lf 846767996390572070) (lf 1499287)) (node (lf 93091568025198314593337364) (lf 1008901980485746734) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12839492374438441861204) (lf 114362027737124) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1153060609606779068) (lf 882780301003620360) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 778273) (lf 8855211853688846254096) (lf 1098976173398786098) (lf 778273)) (node (lf 139100906021021) (lf 131955757547606) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693637) (lf 1098976173398417458) (lf 7315693637) (lf 7315693637)) (node (lf 3227925) (lf 882806686598234124) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221568645) (lf 3490133) (lf 846758100785922068) (lf 13221568645)) (node (lf 7046897705) (lf 774711498374479912) (lf 1098986069003403332) (lf 7046897705)) (node (lf 114912858267791) (lf 909801897895477256) (lf 114912858267791) (lf 114912858267791)) (node (lf 1990771) (lf 1098989372571549770) (lf 1990771) (lf 1990771))) (node (node (lf 1187857) (lf 3473791) (lf 1098979471933243428) (lf 1187857)) (node (lf 1071961176664227982) (lf 1008900880973856812) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248672326) (lf 122605478903828) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13872528070710125199416) (lf 801715503818375176) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1220745) (lf 1135009371618508858) (lf 7674674290458467172394) (lf 1220745)) (node (lf 135801968418967) (lf 113255335444532) (lf 135801968418967) (lf 135801968418967)) (node (lf 794719) (lf 134155384815652) (lf 794719) (lf 794719)) (node (lf 2105583) (lf 8117513223126915891208) (lf 2105583) (lf 2105583))) (node (node (lf 1826971) (lf 113259361976336) (lf 9002893914660080746552) (lf 1826971)) (node (lf 614467) (lf 1080977167783460942) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 1099000916973879352) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 936856480001851404) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 936830093333495828) (lf 11208417415)) (node (lf 90068884532266470469812234) (lf 1008898681950601256) (lf 936859780147445834) (lf 90068884532266470469812234)) (node (lf 62127843434513) (lf 1098983321566609416) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528306159669) (lf 990907373118521426) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1204243) (lf 819744752848519196) (lf 990900775847247908) (lf 1204243)) (node (lf 92484965266054652776169490) (lf 1008900880974118956) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1794139) (lf 1004413777510744084) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 765686710423339016) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698127515) (lf 113260637093966) (lf 1098971775352274986) (lf 14698127515)) (node (lf 33539064487979) (lf 131953610063926) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101304993) (lf 1004423674323501094) (lf 15101304993) (lf 15101304993)) (node (lf 8658067569) (lf 81370839941132) (lf 8658067569) (lf 8658067569))) (node (node (lf 303139) (lf 8855401004873196158992) (lf 9002947957855609290808) (lf 303139)) (node (lf 127008023109831) (lf 1135026961187029076) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449960523) (lf 909834883244310596) (lf 7449960523) (lf 7449960523)) (node (lf 3211569) (lf 120953259130892) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286739) (lf 3260741) (lf 6936723450620822208532) (lf 286739)) (node (lf 96218610196615) (lf 95667980976156) (lf 909830485801779260) (lf 96218610196615)) (node (lf 58829979639883) (lf 122605479125012) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584210991) (lf 936857580520210502) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033517067) (lf 3441009) (lf 91266444738596) (lf 5033517067)) (node (lf 59927477723179) (lf 8855364989270316662824) (lf 1098999263142969436) (lf 59927477723179)) (node (lf 102158438020456222141603906) (lf 107764957872140) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 138554908754148) (lf 134148204068959) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10182981046450943836164) (lf 11543273516) (lf 134148204101668) (lf 10182981046450943836164)) (node (lf 64324987412501) (lf 102266258800686) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956382669815962) (lf 105015708942372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852565098911132447113276) (lf 7453331357280361742344) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 103914654638229) (lf 6862945479326081286160) (lf 9002902918560800620594) (lf 103914654638229)) (node (lf 68723570860085) (lf 123159127523406) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892515) (lf 1004410480989077554) (lf 1892515) (lf 1892515)) (node (lf 3326211) (lf 990885382684229644) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3457359) (lf 7674674278363839266836) (lf 1089541)) (node (lf 2751782921) (lf 8855364982673246896156) (lf 891820485338775620) (lf 2751782921)) (node (lf 13960298692) (lf 105012487553032) (lf 13960298692) (lf 13960298692)) (node (lf 62129722695761) (lf 1004417079669555274) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5301739535) (lf 3219847) (lf 97863514603556) (lf 5301739535)) (node (lf 12617883818) (lf 9150593959243499175976) (lf 12617883818) (lf 12617883818)) (node (lf 51132995624981) (lf 122610311200780) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577650871) (lf 6567707497755597504520) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159239) (lf 12214362166) (lf 891803992664358950) (lf 12282159239)) (node (lf 1499191) (lf 100061195714612) (lf 1499191) (lf 1499191)) (node (lf 15101305051) (lf 115455096930340) (lf 15101305051) (lf 15101305051)) (node (lf 1056887) (lf 8117459179931387346952) (lf 1056887) (lf 1056887))) (node (node (lf 778267) (lf 7895990169053459496976) (lf 7674692312553558081592) (lf 778267)) (node (lf 138551150198940) (lf 131956025983066) (lf 138551150198940) (lf 138551150198940)) (node (lf 6778560549) (lf 882810542673657912) (lf 6778560549) (lf 6778560549)) (node (lf 3375389) (lf 945857082320945164) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3490135) (lf 7674728321559367811092) (lf 2617319431)) (node (lf 101166412513416) (lf 8855211866882985787432) (lf 7748569368537659473990) (lf 101166412513416)) (node (lf 131405532684431) (lf 945830694914506760) (lf 131405532684431) (lf 131405532684431)) (node (lf 111830139851395719213236274) (lf 1004418179583852624) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 2214731789) (lf 774708755769425936) (lf 990895278289027108) (lf 2214731789)) (node (lf 7583686701) (lf 8264961094718503436332) (lf 7583686701) (lf 7583686701)) (node (lf 16577650899) (lf 860285395295158292) (lf 16577650899) (lf 16577650899)) (node (lf 17249018101) (lf 891787497707962376) (lf 17249018101) (lf 17249018101))) (node (node (lf 1515681) (lf 14362894422) (lf 9002857878166480322602) (lf 1515681)) (node (lf 9076653869361651826838) (lf 131948912214068) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843423) (lf 1004403883113906214) (lf 1843423) (lf 1843423)) (node (lf 2056431) (lf 9003001974662858768392) (lf 2056431) (lf 2056431))) (node (node (lf 1564815) (lf 123154966773776) (lf 891813888537444408) (lf 1564815)) (node (lf 1663171) (lf 8855401038958056620110) (lf 1663171) (lf 1663171)) (node (lf 8121032807) (lf 936852081955299388) (lf 8121032807) (lf 8121032807)) (node (lf 3227943) (lf 1098986069003108364) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 3490145) (lf 945837292588253204) (lf 1122313)) (node (lf 102815948431499) (lf 819747496795750440) (lf 1098989367538319434) (lf 102815948431499)) (node (lf 62128917192721) (lf 81370235961356) (lf 62128917192721) (lf 62128917192721)) (node (lf 66528306045013) (lf 115455969452114) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5570453523) (lf 927831143905607708) (lf 936859778536783908) (lf 5570453523)) (node (lf 133603213631667) (lf 8265105209906579554348) (lf 133603213631667) (lf 133603213631667)) (node (lf 50033349713947) (lf 1004418175557320724) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980598971) (lf 7231925392399170682888) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111115) (lf 1080977171206242382) (lf 7674674294856513683506) (lf 14698111115)) (node (lf 94905178124557991190806554) (lf 8265123229802647207990) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 843877) (lf 1099000915765919782) (lf 843877) (lf 843877)) (node (lf 8657969249) (lf 93461307228172) (lf 8657969249) (lf 8657969249))) (node (node (lf 1368227) (lf 9150593946049359642640) (lf 9002956965054864048184) (lf 1368227)) (node (lf 1035945575395639430) (lf 1117024657037197396) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943787) (lf 945863680263340100) (lf 16040943787) (lf 16040943787)) (node (lf 3506485) (lf 134148204068876) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204357) (lf 3375433) (lf 6789203541226405904404) (lf 1204357)) (node (lf 100617059360903) (lf 102265050841116) (lf 936852083566051388) (lf 100617059360903)) (node (lf 12175328519691862294538) (lf 105015306608690) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194319) (lf 990900776048754758) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624369291) (lf 3424627) (lf 891806189405683748) (lf 13624369291)) (node (lf 7315234853) (lf 981877083783987240) (lf 7315234853) (lf 7315234853)) (node (lf 102158438020456222074355730) (lf 108858027065356) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147495) (lf 666607512983797768) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537312389) (lf 1135001675037114412) (lf 6936804525309719674918) (lf 10537312389)) (node (lf 31339638464533) (lf 117659421818926) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332555816989) (lf 107758515421220) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067049149) (lf 846751503716155400) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 846764701413228692) (lf 8264898028930557345808) (lf 7748569357542543196210) (lf 846764701413228692)) (node (lf 33538661785629) (lf 14362001492) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990819) (lf 909824987639660594) (lf 1990819) (lf 1990819)) (node (lf 3260681) (lf 828760191729549324) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630585349) (lf 3293521) (lf 828743702544842772) (lf 4630585349)) (node (lf 57727112241161) (lf 8043744272225569259548) (lf 936856481880997956) (lf 57727112241161)) (node (lf 1695823) (lf 1004393985495842824) (lf 1695823) (lf 1695823)) (node (lf 7584161873) (lf 990902975072010314) (lf 7584161873) (lf 7584161873))) (node (node (lf 11745239183) (lf 3441021) (lf 882806686598234148) (lf 11745239183)) (node (lf 91277957943849737030778894) (lf 783720896652492844) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327672045637) (lf 12818677772) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440295481) (lf 7305577260705321746440) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1237141) (lf 981884785264377910) (lf 936839988938145830) (lf 1237141)) (node (lf 93696104730989123407855654) (lf 13825065012) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832853149) (lf 122610311200804) (lf 14832853149) (lf 14832853149)) (node (lf 1007711) (lf 7674755336560062316552) (lf 1007711) (lf 1007711))) (node (node (lf 1319067) (lf 981863889644191760) (lf 9002857885863061717048) (lf 1319067)) (node (lf 516151) (lf 136354475212896) (lf 516151) (lf 516151)) (node (lf 7986815079) (lf 1004411580903374904) (lf 7986815079) (lf 7986815079)) (node (lf 3359007) (lf 1098979471933243404) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3490139) (lf 9002893894868871446548) (lf 4765048839)) (node (lf 101166412513416) (lf 8264925063722461151272) (lf 9002947965552190685254) (lf 101166412513416)) (node (lf 8781650092566125265038) (lf 1004423672310235144) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662515) (lf 114362027933776) (lf 16443662515) (lf 16443662515))) (node (node (lf 114908697059465) (lf 13087408144) (lf 891820483057057828) (lf 114908697059465)) (node (lf 3020234769) (lf 11543412780) (lf 3020234769) (lf 3020234769)) (node (lf 118211661586583) (lf 1004403881905946644) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315284664) (lf 74774038741000) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1946378259) (lf 16107462768) (lf 9002893906963499352106) (lf 1946378259)) (node (lf 66524279136309) (lf 1080987063388209204) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843297) (lf 1004410480183771174) (lf 1843297) (lf 1843297)) (node (lf 2023647) (lf 81366276538380) (lf 2023647) (lf 2023647))) (node (node (lf 6509830173) (lf 8265069165716397735952) (lf 8117477220718175928376) (lf 6509830173)) (node (lf 11953940565910645915652) (lf 8855446074954330406990) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584161833) (lf 103361073111100) (lf 7584161833) (lf 7584161833)) (node (lf 3195179) (lf 936859778536783884) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740061023700435124228) (lf 3228003) (lf 990873289130475540) (lf 9740061023700435124228)) (node (lf 6862972516324592599178) (lf 8264979106917989695528) (lf 9002956978249003581520) (lf 6862972516324592599178)) (node (lf 14027448465) (lf 14965571596) (lf 14027448465) (lf 14027448465)) (node (lf 112434676557187077582389332) (lf 120959097700444) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161191059) (lf 1008892084880695324) (lf 945870276460675108) (lf 14161191059)) (node (lf 1089971177395601554) (lf 9298140892434703007788) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510733439179) (lf 81370840555540) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 9002812823478508863496) (lf 16846119099) (lf 16846119099))) (node (node (lf 15944730714125) (lf 981902377450422358) (lf 9002839868166017318962) (lf 15944730714125)) (node (lf 103916399583387) (lf 123157785346106) (lf 103916399583387) (lf 103916399583387)) (node (lf 942183) (lf 891817740988891178) (lf 942183) (lf 942183)) (node (lf 17249018097) (lf 107756703219724) (lf 17249018097) (lf 17249018097))) (node (node (lf 88253503491431971867082756) (lf 6862945485923151052828) (lf 101162318364728) (lf 88253503491431971867082756)) (node (lf 4765294601) (lf 9298140915524447191126) (lf 4765294601) (lf 4765294601)) (node (lf 1126030764498567338) (lf 107764958167108) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3506487) (lf 828743699055018004) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 936830091722522644) (lf 155653)) (node (lf 1368103) (lf 8264898035527627112476) (lf 882808888037507132) (lf 1368103)) (node (lf 5436383241) (lf 9298167939321234718810) (lf 5436383241) (lf 5436383241)) (node (lf 13429734148749317144620) (lf 122608700719172) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11342585993) (lf 3309929) (lf 801731996492808228) (lf 11342585993)) (node (lf 1417261) (lf 119858042454056) (lf 1098992666073170000) (lf 1417261)) (node (lf 16174948497) (lf 105015306240012) (lf 16174948497) (lf 16174948497)) (node (lf 112434676557187076642734132) (lf 122610311331932) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14161436819) (lf 11274838056) (lf 990907372917112868) (lf 14161436819)) (node (lf 31339638579221) (lf 9298239971626505338924) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003407855819) (lf 1098959680724262932) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366109) (lf 7674674271766769500168) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51131384569877) (lf 1135030262339436640) (lf 7674728338052042227762) (lf 51131384569877)) (node (lf 9224227824150620029098) (lf 8265069188806141919290) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925349) (lf 122606955855914) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 7248052236) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597575) (lf 3244363) (lf 801722104512135188) (lf 1597575)) (node (lf 8486322024707295297670) (lf 119857237147676) (lf 990895279363031100) (lf 8486322024707295297670)) (node (lf 14698504331) (lf 120959097626716) (lf 14698504331) (lf 14698504331)) (node (lf 16040911023) (lf 108864469827654) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887652990688889487364) (lf 3375481) (lf 828760191729549348) (lf 9887652990688889487364)) (node (lf 59927477723173) (lf 8265105207707556298792) (lf 59927477723173) (lf 59927477723173)) (node (lf 1089990970954113218) (lf 114355585286156) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130791) (lf 891787497707765768) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838921751) (lf 548916) (lf 8117396146029278461990) (lf 5838921751)) (node (lf 64325524299797) (lf 138550143057966) (lf 64325524299797) (lf 64325524299797)) (node (lf 53332555767837) (lf 111063492804644) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609606975708) (lf 7748515291257270468616) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 270363) (lf 7600833256674315042832) (lf 990889781536456754) (lf 270363)) (node (lf 11658900734476825231388) (lf 16912449620) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 7047258181) (lf 97863514972210) (lf 7047258181) (lf 7047258181)) (node (lf 3326221) (lf 97863783038988) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630683653) (lf 3342675) (lf 7674692292762348781588) (lf 4630683653)) (node (lf 57728185999397) (lf 8855446047466539712540) (lf 990899677141106756) (lf 57728185999397)) (node (lf 131405666967755) (lf 891787499385962504) (lf 131405666967755) (lf 131405666967755)) (node (lf 140753663541456) (lf 111063493083210) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 13892706439) (lf 3383707) (lf 990893079265738788) (lf 13892706439)) (node (lf 855780147877691534) (lf 927836086473228332) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12544308438262509879316) (lf 134155384815628) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13872528070710259515448) (lf 9002677715489687502856) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12416458901) (lf 963872585778118714) (lf 1098969576329019430) (lf 12416458901)) (node (lf 135802102669491) (lf 16107044916) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980353181) (lf 7248535588) (lf 16980353181) (lf 16980353181)) (node (lf 115457138689183988937637950) (lf 936823496263729160) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269911) (lf 8264961079325340647440) (lf 8117450199120411656248) (lf 1269911)) (node (lf 1597507) (lf 963883575726997582) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 101162049855544) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 103361341259788) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3293533) (lf 9002920916466635718676) (lf 13355786375)) (node (lf 90067113590792198824411146) (lf 92364614303784) (lf 108858899759174) (lf 90067113590792198824411146)) (node (lf 5436465169) (lf 105012488142856) (lf 5436465169) (lf 5436465169)) (node (lf 16309182643) (lf 122609506025552) (lf 16309182643) (lf 16309182643))) (node (node (lf 114359947894926) (lf 1008895936393117712) (lf 107759387836452) (lf 114359947894926)) (node (lf 11216124825265393434640) (lf 136350985551916) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 2040023) (lf 891794096455729172) (lf 2040023) (lf 2040023)) (node (lf 8255332443) (lf 9002758780282980319240) (lf 8255332443) (lf 8255332443))) (node (node (lf 10537361555) (lf 16912769148) (lf 9002947950159027896362) (lf 10537361555)) (node (lf 16711622825) (lf 12214501430) (lf 16711622825) (lf 16711622825)) (node (lf 12987084341976450596896) (lf 945860936248999974) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 9445859000902036996286) (lf 936830091722391564) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319057) (lf 1116971880478834704) (lf 8117504242315940200504) (lf 1319057)) (node (lf 6912860231) (lf 1080981565829988436) (lf 6912860231) (lf 6912860231)) (node (lf 8255283307) (lf 891820484734795844) (lf 8255283307) (lf 8255283307)) (node (lf 3408175) (lf 1098992666072973324) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 155655) (lf 3547567) (lf 81371108507668) (lf 155655)) (node (lf 88859811084653856798556166) (lf 8043555121041219354652) (lf 891816087292264508) (lf 88859811084653856798556166)) (node (lf 1477237857751449608) (lf 9298240000213807661152) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 1957999) (lf 909835989198389318) (lf 1957999) (lf 1957999))) (node (node (lf 2885787659) (lf 3309933) (lf 909818389160312868) (lf 2885787659)) (node (lf 7315234859) (lf 138549740404776) (lf 1098993765584797778) (lf 7315234859)) (node (lf 50033618231379) (lf 101161445556236) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982863588) (lf 7248609375) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 46731190509573) (lf 819749701120606252) (lf 1098999263142838308) (lf 46731190509573)) (node (lf 64325524299827) (lf 1080959575597154350) (lf 64325524299827) (lf 64325524299827)) (node (lf 8191345281055680184474) (lf 105014769303588) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658419804) (lf 9002839845076273135624) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 103914386186389) (lf 8264843985735028801552) (lf 7674737345251296985138) (lf 103914386186389)) (node (lf 1548349) (lf 9298167921729048674362) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 1004403883919212594) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 91266713174028) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 3359055) (lf 7231952420594004721684) (lf 1335443)) (node (lf 22542605918217) (lf 138548935098396) (lf 1098981670956924988) (lf 22542605918217)) (node (lf 14832771275) (lf 122604673400840) (lf 14832771275) (lf 14832771275)) (node (lf 62129856946281) (lf 1099000917913403462) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1171471) (lf 3473785) (lf 909824986230177828) (lf 1171471)) (node (lf 12617883818) (lf 8265123222106065813544) (lf 12617883818) (lf 12617883818)) (node (lf 8929206034056095482002) (lf 122609640030220) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 74774038544392) (lf 16577880247) (lf 16577880247))) (node (node (lf 1761431) (lf 837769597188259894) (lf 846767996659007526) (lf 1761431)) (node (lf 93091568007182266614972436) (lf 1116988373153251374) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12839366271999406669852) (lf 114355585286180) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1139548161054572732) (lf 9002893888271801679880) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 221207) (lf 9150359758868735950864) (lf 7231970454783723536440) (lf 221207)) (node (lf 139100905906333) (lf 136353804124246) (lf 139100905906333) (lf 139100905906333)) (node (lf 7315693605) (lf 1098976173398679602) (lf 7315693605) (lf 7315693605)) (node (lf 3277077) (lf 891813885987192844) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 846758101054357524) (lf 13221666949)) (node (lf 7046766601) (lf 94569274638376) (lf 1098986069003436100) (lf 7046766601)) (node (lf 131405666967695) (lf 1004413776705437704) (lf 131405666967695) (lf 131405666967695)) (node (lf 7852679251) (lf 1098989367538212938) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140973577) (lf 3506559) (lf 882808885621522468) (lf 1140973577)) (node (lf 8781505959233624260750) (lf 1080958476085526572) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104422856248672278) (lf 860278798225293332) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130805) (lf 828737101985251336) (lf 16712130805) (lf 16712130805))) (node (node (lf 1515669) (lf 13826023502) (lf 7748461266753439596586) (lf 1515669)) (node (lf 7010591510958326464662) (lf 1008919572671742004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778331) (lf 860285396503117862) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 945830695518486536) (lf 2105567) (lf 2105567))) (node (node (lf 1237135) (lf 9664364560) (lf 7674737348549831868472) (lf 1237135)) (node (lf 680003) (lf 1135020364117213262) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 882808887433527356) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 945863679390810124) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355901063) (lf 3408225) (lf 936830093601931284) (lf 13355901063)) (node (lf 102816082665643) (lf 1080956277062271016) (lf 936859780415881290) (lf 102816082665643)) (node (lf 7584096337) (lf 1098953083654496264) (lf 7584096337) (lf 7584096337)) (node (lf 68727597867109) (lf 1004423677276291154) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1543675923) (lf 837759151358033948) (lf 108858631045156) (lf 1543675923)) (node (lf 92487031301390908245950482) (lf 1080958476085788716) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51133398278219) (lf 936830092729516052) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599027) (lf 765686710691774472) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627475) (lf 981897979403911246) (lf 6936804531906789441586) (lf 12550627475)) (node (lf 94902964506261946789871642) (lf 136351656640566) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 17248821457) (lf 105014501376038) (lf 17248821457) (lf 17248821457)) (node (lf 8658067553) (lf 81371108376588) (lf 8658067553) (lf 8658067553))) (node (node (lf 319523) (lf 8265123208911926280208) (lf 8117513249515194957880) (lf 319523)) (node (lf 1035945575865442498) (lf 1080987063388209236) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8255266891) (lf 1004413780731969604) (lf 8255266891) (lf 8255266891)) (node (lf 3244337) (lf 120953527566348) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 747678908983590932) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 8855220867485170778140) (lf 9002920938456868274236) (lf 127005338443943)) (node (lf 12175328519692063694914) (lf 105013293342740) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449731119) (lf 1004417079401119814) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 3457393) (lf 91266713174052) (lf 11476787339)) (node (lf 59926403964941) (lf 9150512894450206359592) (lf 134148204101736) (lf 59926403964941)) (node (lf 102157552558725185994768402) (lf 107758515421196) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 138555110105316) (lf 134155384815720) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 10182981059645083369476) (lf 13087637548) (lf 6936741474914936373286) (lf 10182981059645083369476)) (node (lf 33538930286629) (lf 8855274920576303972398) (lf 33538930286629) (lf 33538930286629)) (node (lf 1810525) (lf 122607894986788) (lf 1810525) (lf 1810525)) (node (lf 114852675792886373586534460) (lf 7674692286165279014920) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506840682645) (lf 92368640737296) (lf 909824988243640370) (lf 121506840682645)) (node (lf 33539064438813) (lf 131955220676686) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990891) (lf 891817741525762098) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 93465468026892) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3490127) (lf 7748461254658811691028) (lf 872488965)) (node (lf 7046766631) (lf 981870486714220572) (lf 891820485607211076) (lf 7046766631)) (node (lf 14765654218) (lf 74773166325768) (lf 14765654218) (lf 14765654218)) (node (lf 7584194665) (lf 945866978798223434) (lf 7584194665) (lf 7584194665))) (node (node (lf 5301985295) (lf 3375485) (lf 97863783039012) (lf 5301985295)) (node (lf 1540269) (lf 9298167911833444024360) (lf 1540269) (lf 1540269)) (node (lf 64327135158341) (lf 12818645004) (lf 64327135158341) (lf 64327135158341)) (node (lf 9150697582724241866934) (lf 6789068426640514777096) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429905047) (lf 13087719478) (lf 7674755353052736733222) (lf 14429905047)) (node (lf 31339772796967) (lf 12482723892) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103322218715) (lf 122609640030244) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056863) (lf 891787499989942280) (lf 1056863) (lf 1056863))) (node (node (lf 188431) (lf 8855220860888101011472) (lf 8117414170323392626744) (lf 188431)) (node (lf 1135011022429847708) (lf 136354072559706) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16443547845) (lf 882806688410271800) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 990893079265738764) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3539287) (lf 7748515297854340235284) (lf 4764803079)) (node (lf 12349415590) (lf 783718697629237288) (lf 8117504250012521594950) (lf 12349415590)) (node (lf 8781650092566125297862) (lf 1004418174752014344) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577896691) (lf 990906273606893648) (lf 16577896691) (lf 16577896691))) (node (node (lf 5435957261) (lf 819744752043212816) (lf 103361072824356) (lf 5435957261)) (node (lf 3154452497) (lf 102266124582956) (lf 3154452497) (lf 3154452497)) (node (lf 14430134423) (lf 801722103908155412) (lf 14430134423) (lf 14430134423)) (node (lf 141303956283577) (lf 936823494652755976) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1515657) (lf 14631329882) (lf 7305793452179133595690) (lf 1515657)) (node (lf 9076653868811560468630) (lf 138546787287092) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 860290894061338662) (lf 1827035) (lf 1827035)) (node (lf 2056415) (lf 74774039298056) (lf 2056415) (lf 2056415))) (node (node (lf 1826959) (lf 131951059927056) (lf 9002902921859335503928) (lf 1826959)) (node (lf 1728707) (lf 9150548944137946316878) (lf 1728707) (lf 1728707)) (node (lf 7047274537) (lf 945859282216828988) (lf 7047274537) (lf 7047274537)) (node (lf 3309863) (lf 936857579513495564) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1140924423) (lf 3514795) (lf 945837292856688660) (lf 1140924423)) (node (lf 129205167038635) (lf 8264961092519480180776) (lf 8117513262709334491216) (lf 129205167038635)) (node (lf 12396716473473078771728) (lf 122605478772748) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 66528306044981) (lf 122609640243282) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10134659219) (lf 89620667334684) (lf 111057654333476) (lf 10134659219)) (node (lf 133602945163411) (lf 8855401020266358947884) (lf 133602945163411) (lf 133602945163411)) (node (lf 104575551798932480008470554) (lf 990873288258060308) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846315739) (lf 7305712368694143107080) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698373275) (lf 117658683621460) (lf 8117396152626348228658) (lf 14698373275)) (node (lf 103916399648939) (lf 12482936890) (lf 103916399648939) (lf 103916399648939)) (node (lf 876645) (lf 882810541734133802) (lf 876645) (lf 876645)) (node (lf 17249050873) (lf 97859890610188) (lf 17249050873) (lf 17249050873))) (node (node (lf 1400995) (lf 9298167898639304491024) (lf 990893080071340088) (lf 1400995)) (node (lf 8486466157489704943750) (lf 8265123247394833252438) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 1004418178778546244) (lf 16846250187) (lf 16846250187)) (node (lf 3359031) (lf 134148204101644) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3424585) (lf 6936777493816350752788) (lf 1335429)) (node (lf 6715398561535624495238) (lf 8264979100320919928860) (lf 936852083834486844) (lf 6715398561535624495238)) (node (lf 99740291233317385788735498) (lf 105015709261880) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194287) (lf 1004423676470984774) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624500363) (lf 3178869) (lf 936842186350477348) (lf 13624500363)) (node (lf 4094009357) (lf 1008898681950863400) (lf 4094009357) (lf 4094009357)) (node (lf 133605361377491) (lf 122608834625548) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147479) (lf 74769206706184) (lf 8121147479) (lf 8121147479))) (node (node (lf 85771907383428) (lf 11678277678) (lf 7231952430489609371686) (lf 85771907383428)) (node (lf 64325255864357) (lf 119858445107246) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725718605909) (lf 122608700391460) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224719069) (lf 846751503984590856) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 990879889489084564) (lf 8855193839290336739344) (lf 8117504239017405317170) (lf 990879889489084564)) (node (lf 68723570810925) (lf 14630469716) (lf 68723570810925) (lf 68723570810925)) (node (lf 8929278100447367282850) (lf 936853737799548978) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 846774590507466764) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3162451) (lf 9002839851673342902292) (lf 1409392645)) (node (lf 3825541157) (lf 8265105201110486532124) (lf 9002947964452679057476) (lf 3825541157)) (node (lf 44535523139655) (lf 882810539452432392) (lf 44535523139655) (lf 44535523139655)) (node (lf 111225898279995991999184976) (lf 1004423676739420234) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 13892722831) (lf 3473789) (lf 891813885987192868) (lf 13892722831)) (node (lf 96218744414351) (lf 95669054717996) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995510293) (lf 7248535564) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926621122665) (lf 7674512142180183867400) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12416376969) (lf 12483584058) (lf 936839989206581286) (lf 12416376969)) (node (lf 93696104730989123407855638) (lf 688180) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103053766813) (lf 12818645028) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007679) (lf 909801898767892488) (lf 1007679) (lf 1007679))) (node (node (lf 1319063) (lf 1008885487811067920) (lf 7305793459875714990136) (lf 1319063)) (node (lf 516143) (lf 138553498501216) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 936849882932043832) (lf 7047274567) (lf 7047274567)) (node (lf 3473695) (lf 891816085010481164) (lf 3473695) (lf 3473695)))) (node (node (node (lf 79187223900077411688054791) (lf 3539291) (lf 7674737328758622568468) (lf 79187223900077411688054791)) (node (lf 12349415560) (lf 9297942731852075089960) (lf 8117513257211776352326) (lf 12349415560)) (node (lf 8781650092016033906830) (lf 74773770526728) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 114356189388880) (lf 16577880275) (lf 16577880275))) (node (node (lf 114909770817673) (lf 927831143100301328) (lf 936856480001851428) (lf 114909770817673)) (node (lf 7583670313) (lf 117659287601196) (lf 7583670313) (lf 7583670313)) (node (lf 135804116066455) (lf 846758100181942292) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056315) (lf 1098953083654012936) (lf 2056315) (lf 2056315))) (node (node (lf 1946378251) (lf 16107724912) (lf 891806191687614506) (lf 1946378251)) (node (lf 66524279136297) (lf 1135030259721961524) (lf 66524279136297) (lf 66524279136297)) (node (lf 12987084341976450695248) (lf 891817740720455718) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2023615) (lf 801722100888010764) (lf 2023615) (lf 2023615))) (node (node (lf 6509830161) (lf 8855364976076177129488) (lf 909828286778523704) (lf 6509830161)) (node (lf 15369543813) (lf 9150593980134220103758) (lf 15369543813) (lf 15369543813)) (node (lf 8121032745) (lf 122608163815484) (lf 8121032745) (lf 8121032745)) (node (lf 3244331) (lf 945870276460675084) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9731907719) (lf 3309923) (lf 9003001981259928535060) (lf 9731907719)) (node (lf 8633913991695816810658) (lf 8855274917277769089064) (lf 990906274210873424) (lf 8633913991695816810658)) (node (lf 132506252353743) (lf 105014500835340) (lf 132506252353743) (lf 132506252353743)) (node (lf 112434676557187077582389300) (lf 120953259155548) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12013723795) (lf 1134996726765027356) (lf 990906273405468708) (lf 12013723795)) (node (lf 1089973376418857106) (lf 8855446056262632734764) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003542139091) (lf 122605479460884) (lf 138003542139091) (lf 138003542139091)) (node (lf 9298289549712696230074) (lf 6936804508817045258248) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 18143888187405) (lf 1080981569252753494) (lf 8117414167024857743410) (lf 18143888187405)) (node (lf 138001394393259) (lf 131953878499386) (lf 138001394393259) (lf 138001394393259)) (node (lf 942187) (lf 936853737262678058) (lf 942187) (lf 942187)) (node (lf 17249018081) (lf 108856349065228) (lf 17249018081) (lf 17249018081))) (node (node (lf 88255274414894044227608610) (lf 92369446043676) (lf 1098979471933636664) (lf 88255274414894044227608610)) (node (lf 7047094343) (lf 8855446079352376918102) (lf 7047094343) (lf 7047094343)) (node (lf 68727060930667) (lf 107759119622212) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522871) (lf 846758097832935444) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 286725) (lf 3522875) (lf 945837291111481364) (lf 286725)) (node (lf 30239724216359) (lf 9297915703657241051164) (lf 9002893916859104002108) (lf 30239724216359)) (node (lf 7046995977) (lf 9150666044325327929434) (lf 7046995977) (lf 7046995977)) (node (lf 13429788193594314407980) (lf 1098986074036666436) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 756683911430455428) (lf 3178861) (lf 828753594659684388) (lf 756683911430455428)) (node (lf 3020251173) (lf 123156577386536) (lf 1098992666073202768) (lf 3020251173)) (node (lf 132506252353681) (lf 97862910623756) (lf 132506252353681) (lf 132506252353681)) (node (lf 139104933028083) (lf 1098999263142862940) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7748434236364146507923) (lf 13087604776) (lf 1098993765584617508) (lf 7748434236364146507923)) (node (lf 64325255864371) (lf 9298276000423524368428) (lf 64325255864371) (lf 64325255864371)) (node (lf 120410684874907) (lf 1099000914557960212) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366077) (lf 8117396129536604045320) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51131384569869) (lf 6420169578360718196752) (lf 8117450195821876772914) (lf 51131384569869)) (node (lf 9224227824150620029082) (lf 1008908577555513402) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990885) (lf 105014769844266) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 134148203511820) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204363) (lf 3260747) (lf 801722104780570644) (lf 1204363)) (node (lf 1384489) (lf 123155772080156) (lf 9003002003250161090620) (lf 1384489)) (node (lf 15772246155) (lf 14966128703) (lf 15772246155) (lf 15772246155)) (node (lf 16040714415) (lf 108858899685446) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887652997286160605194) (lf 3408249) (lf 846774590507466788) (lf 9887652997286160605194)) (node (lf 59926403915789) (lf 8855401018067335692328) (lf 59926403915789) (lf 59926403915789)) (node (lf 981902380672499858) (lf 122609505796108) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130775) (lf 936823494652559368) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237139) (lf 1597492) (lf 828753597881057318) (lf 1237139)) (node (lf 64324987297813) (lf 8265069182209072152622) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725987057693) (lf 111057050353700) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606975676) (lf 8117450172732132589576) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 270359) (lf 7895981161854204739600) (lf 97863783481394) (lf 270359)) (node (lf 103916399599773) (lf 119861129461846) (lf 103916399599773) (lf 103916399599773)) (node (lf 7047258149) (lf 122607492726834) (lf 7047258149) (lf 7047258149)) (node (lf 3457297) (lf 1098976173398310924) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630814725) (lf 3375445) (lf 7748479269057321205780) (lf 4630814725)) (node (lf 57727112224777) (lf 9298167905236374257692) (lf 9003002007648207601732) (lf 57727112224777)) (node (lf 114912858300559) (lf 1004411577682149384) (lf 114912858300559) (lf 114912858300559)) (node (lf 140753663541456) (lf 111057922941002) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 13892968591) (lf 3408255) (lf 101162049536036) (lf 13892968591)) (node (lf 1071961176664260774) (lf 94563637559340) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544308438262509764628) (lf 105013292859412) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 13872496543863466164280) (lf 747672307484622856) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1319061) (lf 981886984287633466) (lf 7231952432688632627242) (lf 1319061)) (node (lf 100617327796375) (lf 16643981364) (lf 100617327796375) (lf 100617327796375)) (node (lf 1135030266232520860) (lf 14966161444) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105595) (lf 936823496532164616) (lf 2105595) (lf 2105595))) (node (node (lf 1269903) (lf 102264245534736) (lf 882806689014251576) (lf 1269903)) (node (lf 565315) (lf 981897974504915022) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 122607895380024) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 1098981670956531724) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208351879) (lf 3342685) (lf 7748569341049868779540) (lf 11208351879)) (node (lf 90068884532267570048622626) (lf 963862685005807656) (lf 1098987168515031110) (lf 90068884532267570048622626)) (node (lf 62128917192783) (lf 74774039224328) (lf 62128917192783) (lf 62128917192783)) (node (lf 9224480056519836713138) (lf 1098992666073096272) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 936836693155233928) (lf 1080953530431176720) (lf 1098986069003108388) (lf 936836693155233928)) (node (lf 1466419) (lf 138550008840236) (lf 1466419) (lf 1466419)) (node (lf 2040033) (lf 1004411578487455764) (lf 2040033) (lf 2040033)) (node (lf 8255332411) (lf 7231889363602151653384) (lf 8255332411) (lf 8255332411))) (node (node (lf 10537361547) (lf 16912449603) (lf 990885383758381098) (lf 10537361547)) (node (lf 136351858475176) (lf 117659958689846) (lf 136351858475176) (lf 136351858475176)) (node (lf 15101305041) (lf 1004418176765280294) (lf 15101305041) (lf 15101305041)) (node (lf 2105473) (lf 945837291111350284) (lf 2105473) (lf 2105473))) (node (node (lf 1843361) (lf 8043744265628499492880) (lf 936849884542795832) (lf 1843361)) (node (lf 5302181895) (lf 1008926169741606996) (lf 5302181895) (lf 5302181895)) (node (lf 7315742795) (lf 1004411581708681284) (lf 7315742795) (lf 7315742795)) (node (lf 3457327) (lf 990907372917112844) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 155659) (lf 3178821) (lf 1098959680723779604) (lf 155659)) (node (lf 88859811120682653817520134) (lf 8264916049926136627228) (lf 891816087560699964) (lf 88859811120682653817520134)) (node (lf 1477237857751433224) (lf 9298276029010826690656) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 7584211047) (lf 909835982755938374) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033271307) (lf 3342701) (lf 936839987327189028) (lf 5033271307)) (node (lf 24741897609229) (lf 927833887852838952) (lf 1098993765584830546) (lf 24741897609229)) (node (lf 63228026200147) (lf 122607894986764) (lf 63228026200147) (lf 63228026200147)) (node (lf 138555110105330) (lf 14966161512) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 46732801187861) (lf 11543085091) (lf 7248609316) (lf 46732801187861)) (node (lf 29140480991253) (lf 100067235512366) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029675162) (lf 122606955348004) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658288700) (lf 7231970428395444469768) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506572230805) (lf 8855139796094808195088) (lf 8117459203021131530290) (lf 121506572230805)) (node (lf 33539064504365) (lf 13825114190) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990887) (lf 1004406082942500914) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 828755793682972684) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3408207) (lf 7305739396888977145876) (lf 1597587)) (node (lf 57727112241189) (lf 7896134290838605381660) (lf 7674737355146901635140) (lf 57727112241189)) (node (lf 14832722117) (lf 666607518017028104) (lf 14832722117) (lf 14832722117)) (node (lf 7584211053) (lf 936859785985917002) (lf 7584211053) (lf 7584211053))) (node (node (lf 1140973575) (lf 3506553) (lf 936846584397053988) (lf 1140973575)) (node (lf 1417386) (lf 8855419032465845207080) (lf 1417386) (lf 1417386)) (node (lf 51132995625029) (lf 120959097602060) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781975) (lf 666607514057605128) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159251) (lf 12214255651) (lf 882796793409601574) (lf 12282159251)) (node (lf 93091568025196665124454420) (lf 8265123225404600696878) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12839492374438441861148) (lf 122609505796132) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153060609204125884) (lf 7674737322161552801800) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 221199) (lf 9297933711458680799248) (lf 7305757431078695960632) (lf 221199)) (node (lf 103916332482716) (lf 138552827412566) (lf 103916332482716) (lf 103916332482716)) (node (lf 7852564549) (lf 1099000916571226162) (lf 7852564549) (lf 7852564549)) (node (lf 3293461) (lf 909828284765110284) (lf 3293461) (lf 3293461)))) (node (node (node (lf 107762072748165) (lf 3408215) (lf 9002857866071852417044) (lf 107762072748165)) (node (lf 57728185999369) (lf 7600833269868454576168) (lf 7674755370644922777670) (lf 57728185999369)) (node (lf 131405532717255) (lf 936823495659749384) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679219) (lf 1099000918181838922) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140957193) (lf 3539327) (lf 891816085010481188) (lf 1140957193)) (node (lf 3154485289) (lf 1135001672419278892) (lf 3154485289) (lf 3154485289)) (node (lf 12618104422856248573974) (lf 1004393986301149204) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775554745) (lf 846751500763168776) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12416458889) (lf 1597524) (lf 828755797172748330) (lf 12416458889)) (node (lf 9076653869361651925158) (lf 1080977167783411764) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 1004400584578973734) (lf 778327) (lf 778327)) (node (lf 2105535) (lf 9002956938666584981512) (lf 2105535) (lf 2105535))) (node (node (lf 1564823) (lf 117657408552976) (lf 8117459206319666413624) (lf 1564823)) (node (lf 1614019) (lf 8043744299713359953998) (lf 1614019) (lf 1614019)) (node (lf 1108016365720617126) (lf 1004411581171810364) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162407) (lf 107759119400972) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 9002947938064399990804) (lf 13356032135)) (node (lf 96218878664843) (lf 1134999473396023336) (lf 9002947967751213940810) (lf 96218878664843)) (node (lf 6510223377) (lf 1099000913752653832) (lf 6510223377) (lf 6510223377)) (node (lf 68727597867093) (lf 115455701016658) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3422724115) (lf 10940022812) (lf 108858899480612) (lf 3422724115)) (node (lf 92487031319405306755432466) (lf 1116987273641623596) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 67626206978123) (lf 1004417076045676564) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599019) (lf 9002776794681489833992) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111123) (lf 1008919577168183374) (lf 7231952437086679138354) (lf 14698111123)) (node (lf 94905178124558541550665754) (lf 138550679928886) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101206689) (lf 1098983323579875366) (lf 15101206689) (lf 15101206689)) (node (lf 8658034801) (lf 1098959680723648524) (lf 8658034801) (lf 8658034801))) (node (node (lf 352291) (lf 8855419019271705673744) (lf 945857083797553208) (lf 352291)) (node (lf 963883583311200390) (lf 1117015860944044116) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7181262891) (lf 936856481008582724) (lf 7181262891) (lf 7181262891)) (node (lf 3162419) (lf 1098999263142838284) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 9002758786880050085908) (lf 1106053)) (node (lf 100616656707719) (lf 10469408796) (lf 7748569363040101335100) (lf 100616656707719)) (node (lf 12175256455500754599946) (lf 122606687084582) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194347) (lf 945864779774967878) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624270987) (lf 3482023) (lf 1098969576328445988) (lf 13624270987)) (node (lf 4094009381) (lf 9298086847040151207976) (lf 4094009381) (lf 4094009381)) (node (lf 102158438002440724053245970) (lf 122608700391436) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023543) (lf 134148204101727) (lf 2023543) (lf 2023543))) (node (node (lf 83418980840616371454885892) (lf 94568939421740) (lf 7674647266661679644710) (lf 83418980840616371454885892)) (node (lf 33538930286613) (lf 113261375242286) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332555817045) (lf 122608163455012) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067245789) (lf 7748479262460251439112) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121508719763613) (lf 7600815242275805528080) (lf 909824988512075826) (lf 121508719763613)) (node (lf 68723570860077) (lf 136353267253326) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925283) (lf 1004411580500721714) (lf 1925283) (lf 1925283)) (node (lf 3457287) (lf 93465736462348) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1409359877) (lf 3539279) (lf 8117396136133673811988) (lf 1409359877)) (node (lf 31338833174537) (lf 1008892084881096732) (lf 9002902928456405270596) (lf 31338833174537)) (node (lf 14765605060) (lf 122604673597448) (lf 14765605060) (lf 14765605060)) (node (lf 8657969261) (lf 1004418179181199434) (lf 8657969261) (lf 8657969261))) (node (node (lf 9731956875) (lf 3391869) (lf 1098976173398310948) (lf 9731956875)) (node (lf 1433647) (lf 9150666016837537234984) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 6980100108) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 6936642379230459625480) (lf 2039929) (lf 2039929))) (node (node (lf 10134659209) (lf 927841589735833654) (lf 909818391173873702) (lf 10134659209)) (node (lf 31339772796951) (lf 102260219002932) (lf 31339772796951) (lf 31339772796951)) (node (lf 123709890977949) (lf 120959097602084) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007735) (lf 891787500258377736) (lf 1007735) (lf 1007735))) (node (node (lf 778263) (lf 9664102416) (lf 846777891995222072) (lf 778263)) (node (lf 138551150084252) (lf 138553095848026) (lf 138551150084252) (lf 138551150084252)) (node (lf 16376438980) (lf 1004410481391730744) (lf 16376438980) (lf 16376438980)) (node (lf 3490077) (lf 101162049536012) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617368583) (lf 3359067) (lf 8117450179329202356244) (lf 2617368583)) (node (lf 11342758024) (lf 95668786282536) (lf 936857581124190278) (lf 11342758024)) (node (lf 8191291231262545068174) (lf 990896930509520904) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846332147) (lf 1004423677142073424) (lf 16846332147) (lf 16846332147))) (node (node (lf 5435957257) (lf 837759150552727568) (lf 103361341259812) (lf 5435957257)) (node (lf 7583686697) (lf 8264979109117012951084) (lf 7583686697) (lf 7583686697)) (node (lf 16577650887) (lf 1004400583371014164) (lf 16577650887) (lf 16577650887)) (node (lf 16712114361) (lf 990866690986508296) (lf 16712114361) (lf 16712114361))) (node (node (lf 828750302433935496) (lf 15033720928) (lf 882798992432857130) (lf 828750302433935496)) (node (lf 1515577) (lf 1008923970718318644) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 882810541465698342) (lf 1827031) (lf 1827031)) (node (lf 2056383) (lf 1098953083654569992) (lf 2056383) (lf 2056383))) (node (node (lf 8191210140627507527822) (lf 136349106503696) (lf 7674755362948341383224) (lf 8191210140627507527822)) (node (lf 1613893) (lf 9298122896727891165262) (lf 1613893) (lf 1613893)) (node (lf 8121098345) (lf 1004418178241675324) (lf 8121098345) (lf 8121098345)) (node (lf 3326247) (lf 108858631045132) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1140924421) (lf 3539297) (lf 9002956945263654748180) (lf 1140924421)) (node (lf 102816082649227) (lf 8855256902879259574312) (lf 945870277937086544) (lf 102816082649227)) (node (lf 15101206735) (lf 12818087948) (lf 15101206735) (lf 15101206735)) (node (lf 66528305913909) (lf 1098993765584724050) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10403094675) (lf 963859940924637212) (lf 111057922768932) (lf 10403094675)) (node (lf 837769598262853778) (lf 8265123224305089069100) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825608357357961242) (lf 1004423673115541524) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 8117369107938839773192) (lf 16846250203) (lf 16846250203))) (node (node (lf 8043618171440365453450) (lf 123156241842260) (lf 828760194950823986) (lf 8043618171440365453450)) (node (lf 103916399648923) (lf 117660227125306) (lf 103916399648923) (lf 103916399648923)) (node (lf 942181) (lf 882798991828877354) (lf 942181) (lf 942181)) (node (lf 17249050865) (lf 101158828146700) (lf 17249050865) (lf 17249050865))) (node (node (lf 1466531) (lf 756690502795198492) (lf 990893080339775544) (lf 1466531)) (node (lf 5436399685) (lf 8855419057754612645974) (lf 5436399685) (lf 5436399685)) (node (lf 16846250155) (lf 990899676537126980) (lf 16846250155) (lf 16846250155)) (node (lf 3408183) (lf 747678904554389524) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138823) (lf 3457353) (lf 7231925398996240449556) (lf 1138823)) (node (lf 8486322024707362447522) (lf 113260167282716) (lf 9002947960054632546364) (lf 8486322024707362447522)) (node (lf 14698537163) (lf 107764958093380) (lf 14698537163) (lf 14698537163)) (node (lf 16040943823) (lf 108864469794886) (lf 16040943823) (lf 16040943823))) (node (node (lf 15944059559947) (lf 3277173) (lf 990885382684229668) (lf 15944059559947)) (node (lf 7315365933) (lf 1080956277062533160) (lf 7315365933) (lf 7315365933)) (node (lf 120410953375891) (lf 111063492804620) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147447) (lf 828737101985054728) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 13087653934) (lf 7305739406784581795878) (lf 1237015)) (node (lf 64325255864341) (lf 123156980039726) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398294557) (lf 108864469516324) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224719037) (lf 9002857859474782650376) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 990895282853224602) (lf 9150341744470226436112) (lf 936846586007912498) (lf 990895282853224602)) (node (lf 68723570810909) (lf 15033172052) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876069) (lf 990889780932476978) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 882803388063301644) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483134469) (lf 3227987) (lf 7231970434992514236436) (lf 2483134469)) (node (lf 2751766537) (lf 8265123215508996046876) (lf 8117513256112264724548) (lf 2751766537)) (node (lf 100949364644900102929465358) (lf 882780300131205128) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753663541456) (lf 111063493050442) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 11745222795) (lf 3506557) (lf 909828284765110308) (lf 11745222795)) (node (lf 131403384971431) (lf 8264925065921484406828) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045589) (lf 14966161420) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306077753) (lf 7748299118475156291592) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1237129) (lf 13087752250) (lf 990883184466690086) (lf 1237129)) (node (lf 93696104730989123407757334) (lf 14362001460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980386013) (lf 6980100132) (lf 16980386013) (lf 16980386013)) (node (lf 974959) (lf 9002920909869565952008) (lf 974959) (lf 974959))) (node (node (lf 1319055) (lf 1080943082922737680) (lf 7453367412465659838520) (lf 1319055)) (node (lf 1564859) (lf 136355548954736) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 945857083193573432) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 936852081955274764) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3178845) (lf 891794097059708948) (lf 9597689991)) (node (lf 1400875) (lf 819747494782468136) (lf 945864780378947654) (lf 1400875)) (node (lf 1712209) (lf 105012488110088) (lf 1712209) (lf 1712209)) (node (lf 16577880243) (lf 122609505992784) (lf 16577880243) (lf 16577880243))) (node (node (lf 87970662170760) (lf 89619862028304) (lf 945863679390810148) (lf 87970662170760)) (node (lf 7583670289) (lf 119858310889516) (lf 7583670289) (lf 7583670289)) (node (lf 9076798001593970114710) (lf 1004406080929234964) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615731) (lf 6789149491433807593480) (lf 8389615731) (lf 8389615731))) (node (node (lf 3959660571) (lf 16644333688) (lf 891806191956049962) (lf 3959660571)) (node (lf 66524279119913) (lf 1135039055815114804) (lf 66524279119913) (lf 66524279119913)) (node (lf 12986944728738600452128) (lf 1004411579695415334) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1958111) (lf 828743699054886924) (lf 1958111) (lf 1958111))) (node (node (lf 1319069) (lf 9150512881256066826256) (lf 909828287046959160) (lf 1319069)) (node (lf 125357547602052) (lf 9298167932724164952142) (lf 125357547602052) (lf 125357547602052)) (node (lf 108807751488355205487820840) (lf 103361341546556) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3309867) (lf 990906273405468684) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11342520455) (lf 3342691) (lf 81371109064724) (lf 11342520455)) (node (lf 8633859947400709554314) (lf 113260972589096) (lf 990906274479308880) (lf 8633859947400709554314)) (node (lf 123709085573265) (lf 122606686879756) (lf 123709085573265) (lf 123709085573265)) (node (lf 112434676557187077582258228) (lf 122610311299164) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14161207443) (lf 92369915904040) (lf 114356189265956) (lf 14161207443)) (node (lf 8929061901273685835922) (lf 9150593961442522431532) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439131) (lf 105013293449236) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 7231952413996934955016) (lf 2072701) (lf 2072701))) (node (node (lf 51129505521677) (lf 1135024764781297750) (lf 846774593460338738) (lf 51129505521677)) (node (lf 102816351084699) (lf 136351925076026) (lf 102816351084699) (lf 102816351084699)) (node (lf 876611) (lf 990885382885965866) (lf 876611) (lf 876611)) (node (lf 17248952545) (lf 114354578292748) (lf 17248952545) (lf 17248952545))) (node (node (lf 88255274378863047984037892) (lf 756690504942682140) (lf 1098979471933669432) (lf 88255274378863047984037892)) (node (lf 5436399625) (lf 9298167937122211463254) (lf 5436399625) (lf 5436399625)) (node (lf 68727060930661) (lf 122608700686404) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359035) (lf 882786895388770324) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 548869) (lf 3277117) (lf 990873288056274964) (lf 548869)) (node (lf 30239724199943) (lf 774704901304713244) (lf 7674737350748855124028) (lf 30239724199943)) (node (lf 7047094281) (lf 9298239996915272777818) (lf 7047094281) (lf 7047094281)) (node (lf 13429788191944845590572) (lf 1098986069003329604) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1138699) (lf 3244397) (lf 846767993437601828) (lf 1138699)) (node (lf 4094009387) (lf 131952670539816) (lf 990907373722501202) (lf 4094009387)) (node (lf 1080987069898670224) (lf 122607492284428) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 139104933028069) (lf 1099000919389798492) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1220629) (lf 1080956280485314600) (lf 120953259130916) (lf 1220629)) (node (lf 33538661834789) (lf 11677368366) (lf 33538661834789) (lf 33538661834789)) (node (lf 138003407790235) (lf 105014500835364) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329235005) (lf 828737105206640648) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736280084) (lf 85771570872336) (lf 882803390479368242) (lf 85837127663781805736280084)) (node (lf 9224227824150619963546) (lf 8265123232001670463546) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876163) (lf 122606955888682) (lf 1876163) (lf 1876163)) (node (lf 3227907) (lf 936839987327189004) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335435) (lf 3293515) (lf 9002812830075578630164) (lf 1335435)) (node (lf 2751782949) (lf 131951865233436) (lf 103361341620284) (lf 2751782949)) (node (lf 8634058124478159274122) (lf 105012487356424) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855513644349823500462) (lf 122608834936902) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887652997285959254020) (lf 3424633) (lf 882803388063301668) (lf 9887652997285959254020)) (node (lf 59927477723149) (lf 9150548923247225389096) (lf 59927477723149) (lf 59927477723149)) (node (lf 1089988771729391762) (lf 115461539381260) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130743) (lf 990866690986311688) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237127) (lf 117658683621428) (lf 9002839861568947552294) (lf 1237127)) (node (lf 93091568025198314593337380) (lf 9150512897748741242926) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 68725718556701) (lf 122609103093796) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345000124) (lf 882780300735184904) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270351) (lf 8264916043329066860560) (lf 1098976173398753330) (lf 270351)) (node (lf 139100906021037) (lf 123159664394326) (lf 139100906021037) (lf 139100906021037)) (node (lf 7852630117) (lf 105015306715186) (lf 7852630117) (lf 7852630117)) (node (lf 3178773) (lf 846777889042399244) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000343173) (lf 3424597) (lf 8117414150532183326740) (lf 10000343173)) (node (lf 3825541129) (lf 9298239962830412316700) (lf 107759388131396) (lf 3825541129)) (node (lf 131405666967751) (lf 909832137216704520) (lf 131405666967751) (lf 131405666967751)) (node (lf 17181843664) (lf 122609103372362) (lf 17181843664) (lf 17181843664))) (node (node (lf 7600842263877932630150) (lf 3441023) (lf 101162317971492) (lf 7600842263877932630150)) (node (lf 1071961176664260750) (lf 963864884029063212) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 81370236092436) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259417144) (lf 765686706262540296) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12416360585) (lf 1080966176089964602) (lf 7453313361573549899818) (lf 12416360585)) (node (lf 135801968418983) (lf 16912449588) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826911) (lf 134148203995172) (lf 1826911) (lf 1826911)) (node (lf 2105591) (lf 9002947931467330224136) (lf 2105591) (lf 2105591))) (node (node (lf 1564827) (lf 8264979093723850162192) (lf 882806689282687032) (lf 1564827)) (node (lf 581699) (lf 1008919572671791182) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 1098983324787834936) (lf 16577781959) (lf 16577781959)) (node (lf 3260709) (lf 891820483057057804) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 8117504222524730900500) (lf 13355835527)) (node (lf 90068884478223274941366282) (lf 981877083783725096) (lf 1098987168515063878) (lf 90068884478223274941366282)) (node (lf 53331750412305) (lf 122604674187272) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007157) (lf 1099000918584492112) (lf 2007157) (lf 2007157))) (node (node (lf 114359947894920) (lf 1134996725959720976) (lf 936857579513495588) (lf 114359947894920)) (node (lf 32439284441139) (lf 8265069181109560524844) (lf 32439284441139) (lf 32439284441139)) (node (lf 16644833494) (lf 909808494965243924) (lf 16644833494) (lf 16644833494)) (node (lf 8255266875) (lf 7305676339897124077576) (lf 8255266875) (lf 8255266875))) (node (node (lf 12550643867) (lf 16913031292) (lf 93465736970282) (lf 12550643867)) (node (lf 1531963) (lf 123157516910646) (lf 1531963) (lf 1531963)) (node (lf 17248821469) (lf 990896932522786854) (lf 17248821469) (lf 17248821469)) (node (lf 8658067577) (lf 990873288056143884) (lf 8658067577) (lf 8658067577))) (node (node (lf 15100813457) (lf 8265105194513416765456) (lf 936849884811231288) (lf 15100813457)) (node (lf 98531217821735768159698950) (lf 1080983764853276756) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742763) (lf 909834889686761540) (lf 7315742763) (lf 7315742763)) (node (lf 3506479) (lf 1098993765584617484) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 548875) (lf 3227973) (lf 6789149498030877360148) (lf 548875)) (node (lf 100617059377319) (lf 9297933718055750565916) (lf 7674755365147364638780) (lf 100617059377319)) (node (lf 1663051) (lf 9298276037806919712880) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 1004413780866187334) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885804043) (lf 3285391) (lf 990883183660941348) (lf 2885804043)) (node (lf 59926403964965) (lf 8265069178910537269288) (lf 1098999263142936668) (lf 59926403964965)) (node (lf 63228026216531) (lf 105015977410572) (lf 63228026216531) (lf 63228026216531)) (node (lf 136355885498596) (lf 134153237332072) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10182836931262867980292) (lf 11544059948) (lf 134148204068900) (lf 10182836931262867980292)) (node (lf 64324987412517) (lf 8855256906177794457646) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956933029609626) (lf 122607492284452) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672121417788) (lf 7305757404690416893960) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121508719730843) (lf 6715371526736136437776) (lf 891810589734125618) (lf 121508719730843)) (node (lf 33539064504349) (lf 117661569302606) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892547) (lf 882810542271004722) (lf 1892547) (lf 1892547)) (node (lf 3318163) (lf 846770192460890124) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3440975) (lf 7453313349478921994260) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 8265069172313467502620) (lf 8117459212916736180292) (lf 3825541159)) (node (lf 14832771269) (lf 1004384089891045384) (lf 14832771269) (lf 14832771269)) (node (lf 70926084186217) (lf 936859779543466058) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3154255887) (lf 3187075) (lf 990889780730806308) (lf 3154255887)) (node (lf 12617883818) (lf 8855446054063609479208) (lf 12617883818) (lf 12617883818)) (node (lf 64327672045651) (lf 120952655151116) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781943) (lf 6124985639985762959368) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642899) (lf 12215148598) (lf 9002893904764476096550) (lf 14429642899)) (node (lf 93091568025198314593222676) (lf 12214255668) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12839492374438441811996) (lf 115461539381284) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1056891) (lf 7748524298456525225992) (lf 1056891) (lf 1056891))) (node (node (lf 516123) (lf 95667175669776) (lf 7453331383668640809016) (lf 516123)) (node (lf 138551150198956) (lf 123159932829786) (lf 138551150198956) (lf 138551150198956)) (node (lf 7852564517) (lf 1004406083345154104) (lf 7852564517) (lf 7852564517)) (node (lf 3326229) (lf 936849882931986444) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3424599) (lf 7305793440084505690132) (lf 1105927)) (node (lf 101716168335497) (lf 7895981175048344272936) (lf 909835983359918150) (lf 101716168335497)) (node (lf 113813078204559) (lf 1004417075240370184) (lf 113813078204559) (lf 113813078204559)) (node (lf 7718199347) (lf 945870277333106768) (lf 7718199347) (lf 7718199347))) (node (node (lf 44531361882121) (lf 1597475) (lf 936852081955274788) (lf 44531361882121)) (node (lf 3154485265) (lf 100067101294636) (lf 3154485265) (lf 3154485265)) (node (lf 14430134471) (lf 1004396185324437524) (lf 14430134471) (lf 14430134471)) (node (lf 16712130745) (lf 882780298319003656) (lf 16712130745) (lf 16712130745))) (node (node (lf 1319049) (lf 14362632278) (lf 846770195682263082) (lf 1319049)) (node (lf 9076653869361651925142) (lf 117653516222516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 860288695038050342) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 990866691792273416) (lf 2056439) (lf 2056439))) (node (node (lf 1826967) (lf 119856431841296) (lf 891813888269008952) (lf 1826967)) (node (lf 1630403) (lf 8265105228598277226574) (lf 1630403) (lf 1630403)) (node (lf 7584161895) (lf 909830485197799484) (lf 7584161895) (lf 7584161895)) (node (lf 3211559) (lf 107759387836428) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7305658333200028598407) (lf 3473761) (lf 8117513229723985657876) (lf 7305658333200028598407)) (node (lf 129204361732267) (lf 100066832859176) (lf 1098989367538286666) (lf 129204361732267)) (node (lf 7583965201) (lf 105013292728332) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867061) (lf 122609640210514) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5570207763) (lf 13087506460) (lf 1098987168514752548) (lf 5570207763)) (node (lf 102816619585683) (lf 1135001672419541036) (lf 102816619585683) (lf 102816619585683)) (node (lf 67626072694859) (lf 945837291984273428) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599003) (lf 6789203534629336137736) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627467) (lf 1008919579315667022) (lf 7453313365971596410930) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 8265069186607118663734) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9445746397716005126304) (lf 1098969576328912934) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 8658034785) (lf 91262015537164) (lf 8658034785) (lf 8658034785))) (node (node (lf 417827) (lf 8855446040869469945872) (lf 945857084065988664) (lf 417827)) (node (lf 1035941177349128326) (lf 1135030259721961556) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943819) (lf 1004417079266902084) (lf 16040943819) (lf 16040943819)) (node (lf 3424565) (lf 7248609292) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 9002776801278559600660) (lf 1138821)) (node (lf 127005875314855) (lf 100066027552796) (lf 8117504244514963456060) (lf 127005875314855)) (node (lf 12175328513094792527882) (lf 105014769737770) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194343) (lf 1004418178912763974) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476885643) (lf 3506545) (lf 846770192460890148) (lf 11476885643)) (node (lf 3020201997) (lf 963862685006069800) (lf 3020201997) (lf 3020201997)) (node (lf 102158438020455122562727954) (lf 108864469516300) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147507) (lf 134155384815724) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537312403) (lf 981879287706239020) (lf 9002812839971183280166) (lf 10537312403)) (node (lf 64325524332597) (lf 11677630510) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725987057755) (lf 107764957872164) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245757) (lf 8117414143935113560072) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121508719730837) (lf 756683907872915472) (lf 9002920932959310135346) (lf 121508719730837)) (node (lf 68723570860061) (lf 138552290541646) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990851) (lf 909832140035276850) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 1098971775351734284) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3260753) (lf 828743702276407316) (lf 2483101701)) (node (lf 57728185999399) (lf 1134992876326518812) (lf 936856481612562500) (lf 57728185999399)) (node (lf 14765654212) (lf 860278797419986952) (lf 14765654212) (lf 14765654212)) (node (lf 7584194641) (lf 990902981514461258) (lf 7584194641) (lf 7584194641))) (node (node (lf 9731956871) (lf 3416479) (lf 846777889042399268) (lf 9731956871)) (node (lf 3154468903) (lf 9298275998224501112872) (lf 3154468903) (lf 3154468903)) (node (lf 64327135158293) (lf 14966128652) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440393833) (lf 7231790284410349322248) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12416376981) (lf 100066497560630) (lf 8117504232420335550502) (lf 12416376981)) (node (lf 30239992635415) (lf 1008908577555300404) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980353243) (lf 120952655151140) (lf 16980353243) (lf 16980353243)) (node (lf 1007727) (lf 9002902895471056437256) (lf 1007727) (lf 1007727))) (node (node (lf 86441664369572614215221262) (lf 79170474770448) (lf 846777892263657528) (lf 86441664369572614215221262)) (node (lf 516155) (lf 131956428636256) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 891817741928415288) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 101162317971468) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764917767) (lf 3391835) (lf 882786897804951572) (lf 4764917767)) (node (lf 101166412513416) (lf 783718699776720936) (lf 936857581392625734) (lf 101166412513416)) (node (lf 8781650092566125297806) (lf 990866691188293640) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662547) (lf 114356189265983) (lf 16443662547) (lf 16443662547))) (node (node (lf 82209907356971112272592904) (lf 10939924496) (lf 1098981670956531748) (lf 82209907356971112272592904)) (node (lf 7583686673) (lf 113261241024556) (lf 7583686673) (lf 7583686673)) (node (lf 14430036119) (lf 860288693830090772) (lf 14430036119) (lf 14430036119)) (node (lf 17249018041) (lf 74773770305544) (lf 17249018041) (lf 17249018041))) (node (node (lf 1269787) (lf 15033983072) (lf 882798992701292586) (lf 1269787)) (node (lf 31339772813353) (lf 1008926169741606964) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827023) (lf 882796792805621798) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 1098953083654602760) (lf 2023663) (lf 2023663))) (node (node (lf 2214830097) (lf 138548129792016) (lf 7748542339243313807416) (lf 2214830097)) (node (lf 6778691653) (lf 8265123242996786741326) (lf 6778691653) (lf 6778691653)) (node (lf 66528037642281) (lf 990895278490615868) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162411) (lf 108858899480588) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2751602697) (lf 3162467) (lf 990873288862040084) (lf 2751602697)) (node (lf 129205167055019) (lf 102265856147496) (lf 945870278205522000) (lf 129205167055019)) (node (lf 16174948559) (lf 6375637004) (lf 16174948559) (lf 16174948559)) (node (lf 68727329169461) (lf 1099000918718709842) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013707411) (lf 981874339434151964) (lf 1098989367538040868) (lf 12013707411)) (node (lf 1089973376620322978) (lf 8855419034664868462636) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 104576584825608357357895706) (lf 105013293416468) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 801715507442368520) (lf 16846250171) (lf 16846250171))) (node (node (lf 1286173) (lf 123158389325908) (lf 828760195219259442) (lf 1286173)) (node (lf 138001394393267) (lf 119859250413626) (lf 138001394393267) (lf 138001394393267)) (node (lf 876647) (lf 1004410480452206634) (lf 876647) (lf 876647)) (node (lf 17249050849) (lf 103358119837708) (lf 17249050849) (lf 17249050849))) (node (node (lf 29140078370853) (lf 6715371533333206204444) (lf 9003002001051137835064) (lf 29140078370853)) (node (lf 7047012421) (lf 9150566962934502342742) (lf 7047012421) (lf 7047012421)) (node (lf 15772246187) (lf 1004423676336767044) (lf 15772246187) (lf 15772246187)) (node (lf 3424567) (lf 801722100888141844) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3490121) (lf 7305712375291212873748) (lf 1204359)) (node (lf 8486285992611741450374) (lf 10469670940) (lf 9002956967253887303740) (lf 8486285992611741450374)) (node (lf 15772278987) (lf 122608834625599) (lf 15772278987) (lf 15772278987)) (node (lf 16040943791) (lf 108858631249990) (lf 16040943791) (lf 16040943791))) (node (node (lf 15944059559941) (lf 3309941) (lf 93465468026916) (lf 15944059559941)) (node (lf 7315234829) (lf 1116985074618368040) (lf 7315234829) (lf 7315234829)) (node (lf 133605092909203) (lf 111057050353676) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986667575) (lf 846751500762972168) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691175955) (lf 426019) (lf 7674674288259443916838) (lf 3691175955)) (node (lf 33538661720085) (lf 131953073193006) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725718605853) (lf 108858027065380) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224522429) (lf 7305793433487435923464) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 990895282651873428) (lf 774698304234946576) (lf 936846586276347954) (lf 990895282651873428)) (node (lf 68723570745373) (lf 16107044948) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315726437) (lf 1004423675128807474) (lf 7315726437) (lf 7315726437)) (node (lf 3244301) (lf 936846584397053964) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3277139) (lf 7305757411287486660628) (lf 4630618117)) (node (lf 7046766629) (lf 8855419025868775440412) (lf 945863680867319876) (lf 7046766629)) (node (lf 100949364644900102929432590) (lf 1004410478170505224) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17181843694) (lf 111057654505546) (lf 17181843694) (lf 17181843694))) (node (node (lf 13892706443) (lf 3539325) (lf 936849882931986468) (lf 13892706443)) (node (lf 131403384971407) (lf 819749693805723692) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135043605) (lf 134153237331980) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926621024313) (lf 8117233999950018412552) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1515671) (lf 927843788759089210) (lf 91266713714726) (lf 1515671)) (node (lf 101717107957927) (lf 14630469684) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101304989) (lf 14966128676) (lf 15101304989) (lf 15101304989)) (node (lf 974943) (lf 7748569334452799012872) (lf 974943) (lf 974943))) (node (node (lf 1564833) (lf 1134986279256490000) (lf 7674728341350577111096) (lf 1564833)) (node (lf 1564855) (lf 138554572243056) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 1004418177973239864) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 945859281344233484) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3244381) (lf 9002902902068126203924) (lf 10134560903)) (node (lf 32438747504683) (lf 11274715176) (lf 990900776652734534) (lf 32438747504683)) (node (lf 6510223439) (lf 74773770788872) (lf 6510223439) (lf 6510223439)) (node (lf 16846315731) (lf 114362027966544) (lf 16846315731) (lf 16846315731))) (node (node (lf 936836693155233928) (lf 963859940119330832) (lf 990899676335603748) (lf 936836693155233928)) (node (lf 7583637521) (lf 123156845821996) (lf 7583637521) (lf 7583637521)) (node (lf 16711950551) (lf 882786897200971796) (lf 16711950551) (lf 16711950551)) (node (lf 8389615707) (lf 747672311913824264) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107144219) (lf 16644595832) (lf 936842187961401386) (lf 6107144219)) (node (lf 12416639145) (lf 102266795671606) (lf 12416639145) (lf 12416639145)) (node (lf 12987084341976450695200) (lf 936839987327393830) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958079) (lf 846758097832804364) (lf 1958079) (lf 1958079))) (node (node (lf 10805813393) (lf 1008885487811330064) (lf 9002920936257845018680) (lf 10805813393)) (node (lf 1630279) (lf 981902372551442516) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 1099000917242314812) (lf 1925227) (lf 1925227)) (node (lf 3326251) (lf 114356189265932) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9731907717) (lf 3457383) (lf 1098959680724336660) (lf 9731907717)) (node (lf 8633913990596238000266) (lf 11274977320) (lf 9003002014245277368400) (lf 8633913990596238000266)) (node (lf 16175079633) (lf 105014769303564) (lf 16175079633) (lf 16175079633)) (node (lf 112434528969722038816768052) (lf 120959097733212) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12013756563) (lf 819747502097350696) (lf 114356457701412) (lf 12013756563)) (node (lf 33538930286643) (lf 9298167914032467279916) (lf 33538930286643) (lf 33538930286643)) (node (lf 138003542139083) (lf 81371108990996) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732084845) (lf 7305739390291907379208) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 33537050976269) (lf 1008926174237950042) (lf 9002857882564526833714) (lf 33537050976269)) (node (lf 138001260109979) (lf 138550948364346) (lf 138001260109979) (lf 138001260109979)) (node (lf 106994141370981130044981282) (lf 1004423674591936554) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157563659344281824) (lf 120952453365772) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 88255274414891845003001860) (lf 7895963154052764991516) (lf 7305793462074738245692) (lf 88255274414891845003001860)) (node (lf 7047012361) (lf 8855446081551400173658) (lf 7047012361) (lf 7047012361)) (node (lf 68727060930605) (lf 107764958199876) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391803) (lf 891794094777729044) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p35129 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7cc13f42f583ea0bd217cc1f505f112ae1e984aa894b0f4c252421b83e2086a1f8c3cf07e113762aa84dc86970efc1a5434f877e0d3a17ec1f505f90bde0fa82f685f707d417d428183e60a021f9c3cf07e50fbe1e783ee87d70f3c1f543ed879e0fb2254c3d3095114462a985108a1b154c286450b8aa6142a287c5530a1d15be2a8856ea75b0f3c9d653ab86c24eaa9bbc3d326ed4d860f99360a63307d498c52f5877e4bd29dec0e500ca087a163c21b0442171416353bb8b1a1a2a3fcc7f910a321cc42847f791521fda9dcc61b0c7d4ede0b38198a76b1eb444f53b380ca163c10f53b18b921b629d7c763058207529d6c06d0b960fca2c7c0c1017a00ba011c58f0046087a9d5c3bf0d4e04a41a753a985b20b6c4e944a787a6129a9d3c3c101724b5a91ec4b724794e9625f84b7247d4e8e0b880b503a94e863b78523271e4e7e0ec8875030e1ede40587b6a73b0584374848b09e94dae3788382a1bf4dac86e8ffd0962437a2b1c5490ac50f7602483dca73715542a884e6a733185c30a859aa72f0efc094834aa72b15243b7855f27271b049c8c86d114f22a4453538f8a920764291855ea71b2e7c5d4848b17613a669c6938f0306061474c538f9d7e05fc753538d9d6a3a7c0c08f16a48b41ec92284b525114e2e3a3874f0e45129e33184a6a7131dd439244a78206129a9c3c77526364dd42cd44f382be122c2794385877a0e129c2c1b9038605529c1c5e7011615fc133887d0fbf20243ef53818382073c0aa537f81f212a29bed37526f14dee3a48728a6f3018411053778aa6155425153758b9217143b1537384d60e0a175c1ef05d54dc60ee8154a6df0b5c590536d87a603e4253536ba6d640142569006a6d712ec25a9102a6371dd498d536987a6129a3cdc8670f354d9e0948350870f0ef41c35365877a1bc41c3536382ce06729b0c5f7013609fa9afc7670cde1c329aec1df01c50b261e082c89f2b3e547c7828b1f853e5614e82871f294ab614d92ac84c707b40458262a6b70b149acc6230c3e166a134c1ed011609a23ebc2930fad4d5e2138443086d4d56966879ca6a71da43865351807e4d329a7c1ed012209a29a6c5a907b11f5e2d485e7078a07b4045803f04d21f5c1ec481390ce204a9a5c0ef00820c9425b92e926934b8c08947ad90ce1eb29a3c7210d191ebe40487aea68b07843a9874508ea14fc2b74f499e9212f42588f4c9e933d2425b8f50a687162c2c686faa56b172c95a5341821a061a99fc0b901c54cf62a4877108e2158299dc08b110d4b262d392c8a6734b343e05337a6461dcc3b15335879e155c2aa83f2a643079c99047ed8122099a073c8af0fd9038607381bd01c14cce16a89aea663078c997c0bb01bd4cb62d785ab24954cae87185a721c94ca608184aa86770ee419d42f3805e4aec179834e8fc3230c3f0532790d64c9645b87b2a6471bb4375859aa64302e4072531f8bde189a10fc1f1043d4ad60f892b488af155c062845690e321cc438531d8dd205841b646f7877a1bdc98dc6150ec54c66331810305f10686329859b0d461a3a0cfc19f03720682982c57f260a181a98bc5a503fd1e5e3e188b10f2d4c5630d8642a6270c841518200a6231bc43b1530fa5e61f12986c6ef0e454c2e12281fca6131c0c30348878066033c05147898f12221c30153078b0e16041f75305910a22bc43b52f1a5e21f12981c703097a1a02980c1e9007a0a9410052ff854a4bf631887ab8bca180a3c5c8110f161eac08852fb901e4bce45088868faf4bcc3eb52f9847e07f297bc78b113a1a0297ac6b102660d3a410c82125e722bc40652f18f12221c977c6330c05050641088af0f8104d60a0813503a94bb62d68043097e0f62975c4b701de0452974c5af064a0802973c1d9036e157c3dc88c310d14b9608a92e38f8e223c3d552e1814e4b7e41088af0f394b760c080a8a5b711dc96cc6190c854b5e30d82c89d371bbc28646098c120a6414b8eaa8c133a6c14f8ed88c0b18242b986048287050c323c13703a9190632087490c8d4b562f28606a5a7166c31386550ec54b4607a80f303a9115e3128456a59f0f04163472d8aae189422d472b8e561d1439652a783ea4a9a3eac55708ad1e4e3c987d4904f209c3eb4817915e20823c1c783102d4b3645787d6a597001400085e704cd4b263828606910304ac0ea483f8f1620fa3c2c78511011f763c787dca58f181c962c821104f22bc44242c387820b0a3c7c78f104d1f3e3e788b10fb11f3645787cca5870f341ee47db91421f6a960c0f902354afe43787a5912a1e9295ec1df03354aee098812d005d4ae60938125005d4ade37781690a194ad60368220a5671ff446188b28d2703dc17c468d8d2616143464b6ba5662dac1ab8a88a5670d641ae8a6ea5630a6414b82851f294abe888829f1f094ab614f92ab8512453a954c6390c6e47e2953c0f70cb20be2952c74b0e920f3c1e8845aa54706f40e2819c83fb07a40fe529f83e216341788222a53b4a7c94e92a321ae0c048bf529fa53e0c5c17f831321694a8e182831b21494a864ad88d905ae247294ed29d253f4a7c185832121454a7e864830722f14a7685b916b061e46e294dc6370c72489a94cc74d0e964a5e032806903a94a5694a9297006600dc7ac5297a52a3ab401e8e98a52b00d401d80411d35) (ReplayFast.packedGroup 6 0x1c32a3ec54d076e1a7c173833b28f71fec43f4b27816202bc59353678ed64d9aa3cc58f059151de1e983d10a1551d606282c8a8e71a7c19d547188ae4d849c3546f884605c4287546b883a51aaa0bd417105d20d63ca8834a8db05b40ea546b8e8a1d242879469838a1f52a2ec7470e925172a33c7b510051ece29287b2a8cb09b49675463876e1ff43c8836d023a0b941a75461838a143aa16c43f087a16eca168418a8bf10ac288545d841e0b24a2dc1cb06a151662e5806d07e1515e1359387818a4e1aa00c7a31029042608494008f0f10644118786a8ab1174320405f808e017c0175453a6b64efaa28c1c501c9513e2e383f0a7b31bbc9ec544d82d214d40ce544b816a038aa24c5830b261a3aa20c2712881511e7de829f2435511642b886aa7bf1ddc9ef54438ea24fbaa20c2ef005d50860ae9420a87f058c0b2802ea8430e5ca10543d80f600ba9b2c16726c950ee3a3874f0e5150e63d1888ca86f1dd431f54358eee1bc439454338c2610f2a18c65d0ec550be3c287c2a84b059ca12542d8f1e1eeaa15c6ef0a661ca2a14c525284f1dac2b0542584d64fbca11c751070d5086370836ea83f16cc96148818aaa2202a0ec77d26ad506e40e886ea833046408b802ea82f213c266541582d24f62a09c7770a7a4f12a08c4830c81503e16182c90c3e09faa06c1c51d35502e0e58154a81311fc98a53e38eea4f8aa03d2bb06a15016059843ea8071be4288540182b2061a9ffc08301c14ff61f093fb8d3e048c26653f981724fde04193f583c603729f9c129069d4fc623f8640a793183c9e453ef84d64b3a9f6c1730a1d22fe21384308f6f1edc45f53eb82c21ba41b744f782c213da9f4c28105594d7605c935ca7cf078c07153e580c2087a9b3d3670ac14f8e23f853d27c307942b753df83c215042b753dd8a7a15ba9abc1e126ad4f6e0b4850ea7b3107428753d78b560a9498093d5a61e181a9e9d3cb08794f460b986f90a1d4f3e05d80e2a79b02e496753cb881e10d29e4c0b108794f1e30783e1087d4f160f384810add4f0e1f0840aa75f07749d753b380be02129d7c48126ad4e8e0af86df091613d29cec53109454e1e31292cea70708cc76b537d907e20429b9c6df09e94d9e387935b913221aa9abc53f0add1f7e3ef87bca69b21dc434534b8f2221a202fc05d00be075299dc1b710f54cce30d82c4a637201443a53178ffa0db2984c1030cc60bea981c015003e046a974c1f1270d4b9e1e093aea5bb07b49c148cd87a24d5a179c3bf05e5232e2a492e6858f07c416348c9877e4d9a463c3c126b523160f8937c918707c49d944f38a9613ca2afc76f0abd230601d92dc916f169c98148b58b4e4c22458c553274522be2a5939c91531bb498d48a187824dca44ec2df266522560f4934a90e70f149a647ed8bda1fb2433c2932675216602092e8901707a498b42e983de0ba20fcc1e903f109960f6826484cf07b4133441b8792106a2b0c5490ac10cf61dc833c841b07ac106420983d60822105c1eb0415105e1e4841686730ee419c42b987760ae20ffc1e903fd07ee0f481fa840307a410042ed83de0bb21ecc3c507b112561e5849487cf0f1c1f344918796124224cc3cb0931124e1e5849289ef152c27b443d8a9e10f23cac80b0f29201640588048ff7202c3fd41b790e606da424c87310911ed643987b4906721cc419481f90e62162404c873103d004e40480128f9720243e547a390121e8a3c6c8670f19218e43388629073219c41c47a190ce1e82420c8671081170644a85c080b7225402d4893912a224a418c8951061207644a881c8fcb22543f2465191521942423c8a9108d1fbe45487ee909f22a4427481b9152206a44cc8b71169215e45b88568fff22dc3ff4877918621da3c8c8c30f21215646188549097230c425482b918620aa3fec8c30ff91fce46187f2911f223c44e4861911e2182403c88f100d217e450885e9047228441147eb91421faa3cfc8a10f3d1fa645887e88f7f22bc3df4781915e1e0241dc8af10751d0e464874290ff23343a1487d918a1d0a43dc8cb0e8521e6463874290ef23043a14651913219422e0c87f0b8115fe43c857e8f7f21dc2bf47bd90fa15fa3ddc87b0afd06de3de81b68f731eec0db47958f7e06da3c8c7b9036d016e3ca805a80271e44009478d8f1a004a3c3c78700251e063c080128f6707642a4856110d622dc3d9815d030e22d4370870d10d2230c3fe831106d94f062138441086d4c4e0f485a726250dc61db837086d70edc1b5436d876e0db21b7c3b706dd13d62a584f48993153426444cb8a9a132a266c54d099910fe2a7843e882b0f2420a441987921062209c3c90825125e1e58496a77f15242af455b8a92156a2aec5490ab94dae1de936a87bb0f341ee4e9b8aa63a6a9bdc75126f54de60f89378a6ff0f4c9bf533d83b64cf29a7c5ed269d4ca63319328a5db0f1497653018b564c02983c063260d4c761db931ca5af0f0496b52b78a764ada162c3c105890b2e1e082ca88b7155c22d427983e609e213ec1f304f909ee0f9827a8a13154c284442787a2109a349c1f50d2511562ab845488a7155c22944598aae11621a6c3bf06990d461df835086a70efc1a944a387a6128a1c4c3bd07110e0e1de838287030ef41c0422183e2088210ec1f10439088e0f8822284ff)) (q (ReplayFast.packedGroup 6 0x309a634cc31006e01140188301061e334461d941f18d1334661887f92a5636c466895011b8d32ce618803d110e1f149798d411971317661888870b4a37fc97785e70bca4d3a443cc5d1d12342c61885ab19661fe444394ef044a07ec3e292f30c0e1bf41df83c100c2088c2db81e92a3238741e387c10f7e16342c095291b4219343488e8e99671fe4443952b1b8230c4180953898bb1fe46188283050a3172443c8871d113176a898d80910f32cc6188c5d006e16ac1528d0b2a7a38f40468cf70f821f243e288170f424bcc20c80a7110e181c28f8e591cf210bc6c28df899ef30c415285ab0ff200dc0fe9301044a0904a8d8dc11b420c340a58cf6aa7b30c465982a50b56317401b95231b0254f411e81fcaa7b022c3e487a11aa9342e2f385e51b02548c71e4c318ff230c41df83c100c2088c6858c75007e345c2c083dc9863342c618803318e9350668e85e70bca34a269ac2cf163d34a663f9523193934762cf87f90c66180c141828b053e544c63f4d0b8ebe1d3469d8c751a8234746858293055a18fc691c63315c1347669d86332a7a345c69d87f92a323474a8982832a46348c2f283fb1a5210bc69a808d0b3e180c44587a1014e06041ff8cc5029230c26f0cc3b07fe3782a9ec7f92a3234ec1fb8d1c9b0b1fe4a8c840507f2387266bc7f90506544c1428d8499a354a46688cd7061a3622668c31919a154ee32b936899a30c04a948cd0a69f35cca918de68fbf0c6c0ff45ed8bda1f7c9a7436986d22b4a620c3f7080a3102a9cd5291b41544e1de83bf078209eca898278aa6f54dc2d285a31a2d54de6fc85b11a751e163c285dcaa6b0b5c58b553389f2128aa98c6d92a5f1af45a2468b8b261a2aa96c65726d954ae12794eea85f50bc2ee5525aa4a179ca918d78aa370ef41df83c10436087400f951aaa530ef41df83c105ee0bd42c6801f044538161de83bf1c0a358c6c755278116028aa92d51907ee382a978c5e5008a4bc41005523877a0f04a90c5f701360a02a8fc037061e202a45bd4f1116d54763c087c103fd546e2c682fc98f703b41868c7aaa330efc1e095178b9601b4111551580820c6463d55138b16007411154ab811a52ac05355118f821f243e288170f424bcc20b80a308d2180aa87c08d29e554363188602aa17133ca84c06307e1541604885ed083153fe04680a6a9f7204c1ec54f38f921e84053467b8f8e223c33d53b5877a0efc081866305f935b666580a29ad7044c9da867e9a0f120c07147f98ff2341a0e6c1cd037e05526b3c59f25dd358e32c82f69ac350e40534d5b8116029a6aac0cd0145352e1b485e704d1332e3cf87c48ff353fc6a587f9061a332c18094f29aa7012ca0f47f9aa0a35ac3fc94fb1aa9353e2ea8b44986f1f0c3c287c525e6169414c8633186d31ee08992e3101530de30185770bb91fe66b595050ff208941b18153186e00dc40587c90f5a353c6b685b30d1a1a3c96186570096358c6658c7b01de043c0bf81811aa61c846b34d4f9ad61fe41b18153186e052c6658d4f022612f425b8d671ac6356c27385651ac1356e26783ff1ab535866b584071ac1541e02094f6aa0b094c3fc5503899e4db2a80c047283d53fe3fc8225077a0efc17b82f52632520c32c80e91ac6332c6b684b7064a01042d794f7a69207faa78c88f0f8d1fe668394f1077e1fe459754f580964b0aa64c5b307b9353e1de83bf01d203b417a8d4a8ff3353c1aa8d0729ee53d40a984e31ad630dc12283ff14ca1a7c09194c90ff21332a7ec65726fd353ea7a8d4f1a0e35ac1218a5ea9f7054c2028c36a9f31d343ad86d8a9ef53d41df8b4506ca353c1ad8a5ea9eb53c468354f38296353aa78d4f11a960efc180830f1a9e35b436a8364a9e30ef41df82f7290619646658d6d064a341aa77c3bf078253b6030821aa9d70edc3708876a9d306f40e28198893f16341f7849ea9cf07cc0f882c4893f127c26e54e58ef218faa18c66128610ce634e82e706b20ce2387c6e10e1d538e81891e9064a42faa32c02f0b1e5192a70c04103f1537e34d86c0a86702cca1954dd8e8e1d5c31f54db812a10c2a47c1db0162523c2b154d983be0672a6bc1730df21432a40c76b2901535605a80b7005d534e0b28163287b01fca1e54d183ca4f763bb93dca99f0574370836ca99b1abc1a952998e924a6416454cb83b611b42b154c98d3e048c19e48018fee2002a63c7cb0f7953162928aa0a9874d6c38954c1a982092c11e90c4a9833c1c11f8ecaa97f147c28e8bee946311ac22f8a30a97b1a7419e54bb853e0a647c054b9853e0a647ba54b79f6e0a5c8634af9a21a0a5c7f74a0b94162be428c8a0e9417145c2928a0aa96b04cc26e53678dbe4d9aa59d2af05320a5491554b18d361b0aa57c163033152b608080fd03a92e2637086df171152ae28f8418a9530ef40b381d4a94f059c1c354a58e8a190aa51c625018a1162a39c12328e55286a41929ca6cb0ea49b244f78dd213da4eec46d08be2772a4fc5430e51527632c868ea93715040f09362a933057c28e9340a92f030410c82c8a92352440b682f4a8eb1894a3a54958586072c1a95491a632524417b54938bea09faa48c6610a19523e21e948d906221baa45c3a526c552261a586ab05f5521e00480a6a90b0b9c98e547d824651f2a41c0f705e952069df947fa6b6) (q (ReplayFast.packedGroup 6 0x65c0538e7d0f461e8444687c90c0e22d40fe86fd1d261a3436a8dc5048205246304989807a3a3415285ab276a360c04585e713121e743d187a1259a22343e482670c060b540fe53b58aa6155c6d0c09b0bee109a4c4c03d0a5e33ec74682a52a4e26246fe814918c2033c2148e5c93130f2c2a88553131212b42598e7d1d2628c639085449313022c2f3803d054a16ac9a8880d102a4b343e58da104cd1ea632c82fa8a5f3a3401d80ef020e4ed49dd8dfd13123a4c25b81110f52217c2168e930eba1d2c0e081c90aae39f40cd87030a5e10a472e863d1461262608381d303820724a648c61085a10a473e819b1cba037c25880cf13114eee01d80ef079612d43c59350a76b060473e934f885a10ac6fe8e5d184a0fd471052f1a54e0e12744d2c71cdd33de2aa85531d1130962aa85530aae0fac1f6858b003a109a5e8c04519ed28e60c08cb686730ce43ae874b0aa215542a98c2525e239f451c8bf3269e4b1c73784eb095a39046fe842917a14d3e67d9381097a12ec74994c91bf928e62aa8e7d0a2a154c2918a39038207240cd92c7023239bc25684af1bfa507c74952f1a5e237f46128ba519f64d3c5d5814903a615440e0855701ba121a9a7c75d0e962f42978c75d0e9610bc5e8ce5d0c7a2f449784c258aaa2e6219cc33917571d743a5863e974b12fc25a8e931d9239ba19cc555269e0ce45d44b7587561ca219cc555184a0ce45ba81d3038227340a980dc96eb0b7c5404339a76a1dc43ae81d30aaa151c2a9855706c60d7c9fb93bb05ae2c645c78ba517562cf45b282c927de183c34e820306722dd29ddc55513990ce619c86e928f54ed62a88555174d4d3e9a78e8d053234fa9a7c55515b54d260d28562a6230b7456d52f18aa215542ab8bcf08c22fea5e8c46b0aaa155c22f8bd0a58f15542a98e8e9d93195c9bb4e8f81f21292744c3d3265139fe19281fe98fb326c9d68c7c9cf3018c1f64e5f8ed61c4a72cca371467145c5194cfd8b5233f2724c47f2839390e0f882528abf1524290866d0abe38f69c886c29c6f1dd49884e2d86be0d42711d4ad26d138763bd93c49c170a9442c4e058ffe0db26f0cde1061e0c447564de19d620c947644db78af6125a6c2c08d0bca54423dcc2a11b09016e02d87b89b634b949804da78eae18f26d0c2d303f9366e19082a10401365e37785089b2716341104d85863e05fc97282009b030eac1594cbf8872323a656c08d0145329e0a88c9d827e075264bc37305f5323e04685e5082d09a62f3829304d1322619f822099070cfc17c4c7f854a225263ad349260131be35894b498c701141004c31811a17949638416966b0ea4a4d420781e20c1c1768207040115e610582e30fd61f4220dd37d07b10ba611381fc809f013c64842618b5e19340ff82eb040f039c3e042059ae60adc3c4404f991e31d46348789008a16c46418c6f061a03b41028c7f040e3224199822903fe1f043e680e705d615e4324864f041a329c0278059192e0ef41e084cf07e24da42c580250501081e10384bb097e32b41048cbe840f31a4641830d0b6201143c48c3118c50816076830d040e1e241de83bf07822cc459a82051611081e076830d0b62011425a84bb097e329c6568cbf0cae081c64482098daa4d1a103c789066608a40ff87c10f9a039c40b82eb05d215ec2bc8209041a09840278059192e133c1f684a3087213a427c841b1939081613085b1008a0f140f58205040e547265cc0f10c9e125a647cc8f18ea31a4641830719720acc5604d7b810e0a0265cc2a3197135e661882009a83179c3034d298daa1a3a685c6d50d19335e3d7811298d331a463a4cb38f9a082a634c2e518d216c42d78e0498d3335c6488c6918de4ed465380451a1632ca68ec5e70c05342e113878899fb0f6497d860299af335c65f4cf7986207f2659c325196607fa66bc3bd077e358a668c02505e932ce25b80ef269131a61de83bf2905318e11381fe988f1af433f4c3b896a0f62618d4fb0f91309e15281fc8ff3179c45a47898ff254a43c44887811a13ac20c4789984e221c3fc95191b261e241fb8d8e8f13318c6138c47187630c444385a518d210a40fe8da71b2e1f1431985e50f11318e6138c31007a320a62ec58d044530ee61387f92a3230eca948d9298ab07ec620d30f0c0530ee44383fb0ff2309ca948d9a984f31a46138c31110e16943fc95191882311c0fe8c3b0f8a4bcc68e85e70bca35e4a918e0a988f221c11f8c309877221c6208c69184e30c42d281fd0f8a4bcc1fd8d1d0c6630dc2f385e50c0a1ad469483ff187635eca918e2c98771bf461d87f9077e0f04214842f188e38dc0308703044639242c093ba988f1f1497987c90f421f0440b8c3b085e10a46348c271862221c2d28c55188e4b542f294aa988332e43fc95191c4631a461d8c271862221c2d2823f03fa1f243d083fb1cbe10a42178e431cfe023405180a7019a0604631814919f930ee61887f918760a0ca898c41050a31fa620c297186130ee44387f92a3230ec0388d851bc130ee6138c31110e16943fc951918ba07f411294ef188230ea62ecc31110e16943fc95190f8a4bcc62e8c4107ee54ac6db83011c463474978952498bb1f149798c5c984f309c634cc310532335a613cc690ff2221c61885a5184e53bc1128cb303f5309e6188037007a) (ReplayFast.packedGroup 6 0xa4c045859f078a00fc6088d49258e34cc25693510fae203440a880f06ce20ec3d192f318c6029c3038d0f0a3e32e2612c42d1a360fdc2028c2502923112608c3c509721fe497d9350980f0adc2bc4af78122001457b8d0097c7192c33f4af7984a389c1ff8e928cf319e41fb8ce493db301c28c8c0a8bd31814987930089db0a941468d86891b024424787c525e60a5c2d28005276a123466784ed1a0112369da82ad0eba1d2c31f8091091e1f1497987c90f420a5c01e85a5091a17a46c38be32a4d17a62a885530c664bbc3028afb15ee179c28b8d7e89db179c977448d8eba1d2c31f8091258e10b42158c11091a37ca002c09109da17a4002803d052e123c3e487a113da391c04680a317c703347494aeb8aa2154c2a28177014d27b604885a5007a0a5c24789ed0bca023472049e98f96123e01e85a5052e4be2002c5e9000a2baa246c1d3038237bc071863913d100166a292c7006602443ae874b0c7e34cc0028007986a54046d240058b3e00fc0038001000a15546f58e210bca18cc14f92ef110a205c3df8419091e12345f149e981a615542a989e89d1b2dec16b8b109cc71af45714aeb8eba1d2c31f84ed0bd22bac96380911ce63a3431c8e63085e380c2028e938292319a746c5550aa64e32575c5e909da02443ae874b0c7e3a349638e9325c218cc57552e18bca167c2a88557053e4bbc44587a1195a032406984871ca12bae2aa85531a920a7c65b82b315d62bcc2458af69d274b1c2aa85531c6a18cc9c64e8d8bd2199c6d24e678b3e399c6ed92fd1d1310ec73ec8851cbb205c6474e418aa2154c3e487c50f424bcc05386071a1305dc676c6fd0a8927b604889ed0292312a4f6c4071c6210bc2028dea93d327844f6848b13d133a62d2930a999b16940fe4cb7832e15442a98a30982310141fb84011c264d3c62746bb9a124eb469045e989da17a435d8ce107ee024235dc42f01220fec67645e98bd213b235bc629090d19e62aa8557080a0fb40318c2e8bd30244672934f185e17a42028ce08bd310bc73e44ed812232dc72e8cf519d239046828cf519c212e42d0803f07b2203440b808d038207240cd84ed1d121062276cccd0972168401f83d91022223c40683c9182215542a3855309d613b467883d3265233540f7864d0cf21adc35d87bf0bd2104443d88511d1a0fdc2644e8d8aa215542ab8bcf0a3228b2666c5550aae16f42dd8ccd275a339233cc64d0cf21c0c6804e419a0a02442d094ab19e2192c2578e8d19ca16ec7204e8d8aaa155c1f585b71c833904744c5e51a0139f667683fb19ca4d3c2038c2e9cdf00649614e5d996e369241ac8350879390627583c9110e20943c7883f0f76004424b4e218aaa155c2de85bb1bfb35649d68de49bb715542ab8d71275a38aa6e2d2c71cd536963a587591b89360e6b493ad1c3532de0488cb71aa610d269fc1531b6932de7648cf519d233c465b8d01054a332267dc5b307ba507265bcd010b3e17944438817110a4bba64bc5a5007a0802631c659179303dc17d4a398b62318a43cc659192d0ce61498d5b280221ca158c6c1114e21e206fd3910d8d02461588e411d1a179406f8dfd067239f451c8e6f09d612b45e480911d26192c24b800d000610645f3c82110e502460488d3e9793179441e883f1046204420c800110e502465e48cfb01be37f419c8e7d147239bc25682b11c8213ac74685a90bca0114439880d101e205c41d92f3083232e40488da51b06196407b82fb06e6376c38482a30c0d2f2606f8dfd067239f451c8e6f095a0ac47208e8d0bca010c439880d102e52d251cc3391cfa3a3406f8dfd0aaa154c1e993291b4a4b1c67d8043097603b443988150f5e28e40884ba580c64cd219cce8d0562390406f8dfd0bca0ce42a88553196e023401f8bc90a8a05dc5f38ba519f64b1c0cb8e6f1bb6122c15392e108312f9e2a88553179215140bb80df1bfa32dc01f82b11c820234746855510e620543d787a3014e0a9c6ed819719f64eec0888e6f01d212925e4c0df1bfa32dc01f82b11c823a342d485e50dfa2f243908e9317ce21cc40792f3053e181a5f3c4bf09663a2467d4bc98dfa037c6fe803f056239040468e8d0b52179419c87530e96376c39282a71d92181c73788851116205c4098419091621ca06fd511085e1d743a5863d1cba52ac737833917ce122c1588e4103a615440e0855717922f1c5f5843b08d2388406f89de97931d743a5863d1cba52ac737833917ce122c1588e4103a607045e4843b08ca119c71089e101bf4d3c06f4bc98aae11ac5e44be7aa2252ac737947b1d261d2c3ac8be7096e371467d4be7885e155c2a98bc50aa22f943ae874b1cba18f45f35511a95639bca3d8e931d1a0ac472087530e96154c73e8723095e13aca7dc70317d152d64438cb6a95715542a984a526ee526e00c8585258551ee2d983dd1aa650769c093c58daa4e6a9a7c5550aae39e25f3c46517cd37160a58cd78db24e6a630c0ef063a044a3fcc2930ff126262c984aa856315542a982b11cde155c4c48427004a129251bccd7102926261588e6f0b264dda158c2b1196d14be2a88553146e2fa428c8bee85634ed47468d3f054a14bc158934f1bb63a343a9874b0382072473e8729033a1c240c28a0e8a5f00f42978cfb1d1a0a942d593b51b06022c2f3898902ee)))) (q (q (ReplayFast.packedGroup 6 0x12ec6bc530ba98208ec1248ed6a5f7022c2f38266a5f3065c08d52efa5a2046a19dc69d06754b962b0925da91a10fa7a5c319063a3b6a797cf4b080e0fec7974f4ba4ba0ff47a549078bb617544834bd980d60fb24f7c1c30376066a24fc01f025e127a4edc9db13de118c2378bd893df276c4ec846113dd4b8e2f7842693b711b4235845f13b54b8629c84a8a463170c1f7522d80ce0752799c21506a13cb612394c09e43118c5c84f1f83be02dc0ea4e97897212fc83b4e4d9d2e3c7c72883ff1c993c7e74b8e471e420fec7934e979e3e394474b8e4c9e3f391c78f4e979ca2101c9164e93a1fa0ff48754e4d9c9a48da728c4031ca139f61fb840121cd39de73b83f707ea4a0a73bd26508024962739c5bd041539be737830d064a4682737d06d061e4082733ce67061e0c3482f4e67a03e0c948c84e599cb2469c19290229cb30c3c186907e9ca310141fc92549c9b101c1fe92309c8f391c7a183f71e59391e20083f51e6537063c4822d04523702720c1c9038e38d6a1882fa9c27155c05d81d49c1f14649df4dfd90be20f26eac64504aa185c1114dcda0ce43ec192927e9b7f18742cd4db78a6210746d2d46b0ade06e40de850f0ea21f526c6c0b108d2183c21f46b7991e179421c86b70c051e5e01e823d019a309c3cb80789af301146bc4d878e921d443914d7183c622c4a1e8d658aa651b26aec1df265d356695c81549a9b057c67d4d3f915e51142ae4d0183b2061a67dc1d90311333e3b794b098e719341754c45864a0c446874c15914e1b0a575c38b0331016e622947b00b6380a0e9c04125ca07fa02dcc4528f63254622947b00b60f1c60a8d1b0b4a31cc35d8aeb1aee01047648df3053207f43e080ef03d2022c3c08053187e074ca7b4aeb80823b246f9829903fa1f1497987c90f421f0441d881701de4ed46f585e5192a2e9404686071bee1bf45754c73800e05246394c81a76a0a3c6404ca1a9ea001a63dce59146930566228c7b182a041c67d823f1a353056003814b182931ee121824d1a36532461a4c399096228a612c31903fd305611f8d12974b13ac6db88868ec3002c08841d38ec2074c192831f06320c3460a8d711bbe37246d68061049e0cfc644858d1749305618c94c91a7d1aee02d86bb182a309461c831f063231ec6da815318e531ee76484bb096a39ac6ea82091b7d30e635d805b18720fdc639c3ff187d30e602d83f7182a01042d286bb0aa215540a98db5048607fc61c8c371c05309660a80410d76016c2aa8553188a35647048325096e37cc1e99329094a4ddc6c880e90b1a0ffc61f8c73184a0cc411f826098e738243a587590db254bc6da4c4587ee016a61cc6b509cd305635d8c151a3612fc6a44c15982a1aec02d8ec907ee37ca60ac6bb096a346a35dc6bb0b0a16cc9bb8c151a9212dc6994c1580b61aec2c293770b663054216842f187212dc62246bb87ba1aea622ce4d19863a5c1528e66987316946558e351ca239cc21d8e7d25fd1aee02d85550aa61aec08383ff18a612dc67d8c6c982b305474384b71cd5305625e84b11ced1aee73784a480b7016c255c5550aae1aea02dcc151bb631cc680805b187200dc12285a51b4a001c2558325096e53da60acc4518e634040838c7b096a33ec60a4c7b80b630e412284ab2a2a4f146504c7398e63b246ed4c738aaa154c1e993291a9a31cc63d84bf094a4ddca4d8c1498f7016c61c8245006e31ea639d2c7000d30562aa85571bf92eae07b811a969b0fb400a92c2895703bc07684ab1a02198c6a6448da5c6359202dd34f1a42016c709848d019231cc14b848f0f921e84002803b118232b470d842b1c1d12369a7805b1c2615442ab8bab090d016e9a7805b1b9a34842468c7280b731149a78d5d1a421d2c22e875d0c8a018402d858d0ec2074c5a6830d06323534650833f049e2e9617b8373058d2d3631c85510aae2d3422f8b58891b016c2c685a5091a12ac18f8041054205fc100867f8f921eb408744ab8aaa154c07480ef0956340233cc5db0cfd016e5d2805b1a4105ee18e952e80b72e946ae805b1b0e311202dc05b1a9a36345d2817b199e37920bdc05b1a9a363465082430b4a01140ff87c9102601142d2805b1a9a33dc68083d9096a052433c40ad896e19fa02dcba51aba01840388c150eba074c0e785470eb207bc172815319420d3c1108223044a348496785a506024ed470783c91c82376c62280ed008207fc3e087c901ce1e847648d010c9e0bac176833518e60a5c0468781014e028c0ae817b015a016a720cca10e961d6433395309c432abc22f8a909b0f0c3418c8d4d1b0e32826a6c5550aae3532089c0ef096e044a60fc24503fd30562aa8557183e4eb460a4def8296001a6cad4f103fd36369a78d5d1b0f093c0308c889acb01040894d51a5e618026a6cd95275a3532680c5550aae35949d68e16999f1d2c3ac94c919ad31160028c72987315542ab8c45275a30e265cc5550aae0faa650c5550aae36e49d68d5098fb0914a8f4c738aaa155c63e4c25849e4de2608cc1106020c4c6c64c119b5e0c1c6c54af7847e0242523c33f05ed27b664093b51941219e72384eb1ce51f5e4f68a46800f31cc002c005091a3322002caf7091a001404893b51a1a309469c87d71a36179c149859f085234b4a86888b0f42219c00347d78bce) (ReplayFast.packedGroup 6 0x138cab350839fea0c448415577906622b23e7c7cf04154c4698889a4aae355dc31b9570aaef443431c90fe8fa7054c3e95575888e01b41f747d3aa92054c3e8954b04aa08443128ac1246255cc3198ed721d60fe487085b30fa6443aab9d10d2a523b62ab7c9db090e55bcab8c63321f955be4ed848721fd55b604187d0aad71c0c5725569a18e18cc862556795ae0f8456d4a4f949e2932a0dd41b0ac555962409320a983079c2c1858126425302aa0c76d2a81558e40e88aaaac30de404b940eaabf0de413f4a4f87c2293aaaecff1019a3d52aadc359159d1f4e1b187d2aab30f84266555786c62b8aaaaca4b05aa2aeaaa9c5db14a1554629e8722aa93078caa4554fa38e10147845549aa9e54f60e580dca9830394a5ac0bb0c4d48ce1ff840524654d36998862695df1ba49a64aed9fc203347a24a47958a2bbc3378aec8fa72b8c33a8ad88fa32aec16b89a08f3b2b0433b8ad8828f02e49fa40a9828e54f4aa281472a7a02a457040df81be158a054d0d30e9202a43a890c50f3a2b9439287290d0e2b8c56082ff062a0d748589009149603dc12d80810a86046a3ced0c50c6e43f43849107085e10ac8708f8121e600fc3ce825b218a2b0418a814920111e76aa48a4b195a08bc16a879d21224b345808f33213d0a761078e2c8153434c14e8ae12aa2089405487d30c6e43f4869829d0b3a3e04aa98a47049e533c84890eb01061f426a5c7a11959291e2d990e11f0200fc869829d0b0a160c76b8255019a530452394b52162427ca9393551a95554e3a887490e522b92aa8c0a90fa6434c14e8ae50d0e552c1b2812903c6054caa7c5830b021d7ca8080dd1c2602e431347d3aa9e0894869863721fa1674aa8824f299e42448758f8101061c2488387d1853a26842df80590c6e43f416b820b0fa61f44215878f25e643cc2b286b6aaa3434c38491070c6e43f414e85b321c2160c2c08ed704aa00e42158f8121e60334656879d102e323c21c83f90c4e43ac10883eeaa9f434c38491070bf61bf414e863721fa16cc87085830b025524aa58481085611e487986270172054c7c0808d1dae00e4656879d01ba205c0ef841909d21512054c7510e921c94aa790d2814b1a74363400181520004052554f853a2b94382910eaa9b0b64543554b9342552616f8a4aaa8f4e442b15545853e0a747e0554382ce0e12aa0c69d0c761b1c4538890aa7f02e4161553d828e4432691c86f112618ea0a3c1472a1a348aa9cc2bd04a5051ea8681469cc72c1c1cd8b22828f051c863824914962b8412d863921fe533c8768e630b6654c61fb90e29cc7431c3a4875722221b64731552f857a189aa8fcac12a232b4c1c88ae4a98316142c185810ea2530419f82f9003e05ac11182bd070d2c1633b8675160954060dc81c501b92c0e07d82f8935b077c0cc4147828e54344d64a0f80c60fba4d6c63915c1051ea80950d028d0da63129230828f0da46918147085e547a0a3cb031f061d443a48729221206144d682552a2216cc8888707141e051c0cf5511a1c610d4221930707ee43b24d6c1850b0616041278ed9019a00cc054879d259a101487185b30852444487a87072a2226b423c8626aa57111c918551fa1c6547c12a83f7299e43b2a8fc24f2a3d54a61ff90ecaa230ad415e87ed21412c0e3a8874921aa18cc7bb951104aa54a486585b3085e1c9486b90d10e062c0aa94d52b088e54a2a95d3072a530fdc86655118b0616041278ecd019a26a423c862704220ffc1f790cc86d30da4a86d50d053a0a6c7c1550d9eee0a7c86a54cf888e4c1a580c5830b02533a1b4c7510e920da4a868a4b04663dbc84986332a221c9434385db160154463198b030e0a1c2484a908f0b6610ac844908b007e17940468d67110a222c40b87a10832029c27481770aca1512a86d50d06d30da4a885525a1c6547e2028ed886d3292c1258d230b06160476c806127ca322415e94c121660da4850551d822a546e00680a6aa3302e4a8ac1df01b954462c090d51eee18cc528824b1d9a4f9415a82bd212e179c79988271acd543686a90870c6608cc5285501a19e540414e90feaa03348c87f54f7a47610147a35447a88e0a7414d8fe0a9e308cc84654cf857a087c00e827ca9831d441c18385057a52fe04b827ca96b0af413d54a582c6041262ac5ab18a9081e32782069b6300f46d84c75807a31d2711cec91c4517b61e485eca8cb539ca3252dd8ea25292466c29325b9165e2f788cc85e7165c1794c478b42311a69fc5151a7d4bfe2d592fe9877010c61d4261861e09823dcc03d0f71157e3b3855ea91f167ca864c37847e30da9b3c51726cd3946233948e95f352ec57c47b387221eca462d4ef1189391e7288e469c8303fc7204e0f83b2383a6bcc5b11af1353628c8d4c983f169460f4c27807a309a612c041184938de1de8e369c1707a470554ab807e0f6297ec59f25f9352e1488d4aa84b1464a5f529981824a629e3c3a528494e8e23093c6a5f714749d144f38a3a13ca799c29325f504c60988f329abb11e46ae4ce9806e33a2716c1291c5951b61cb94cea89b0784a26542983b250a29ecc53727b1505629c9414a6a30f149a847ed83da1fb242cc1e910b136de23a8db6a56f154c95b541d83720714071540187f6100486c537783ea07cc99ac3af076a059c1c453298b62)) (q (ReplayFast.packedGroup 6 0x1f443128aa515ae0ad411288350416450489c84870f3a048241ad25524ca10a4217924f24be179445a48098c661f443128aa51fbe3fc4243842f2aa255ac7f446358c661f443128aa515ae0ad411282bd10123b847ef86351fa9003e0478265001e20c60a98252801f1674112863310621f042c087d10c4a283c007483183fa309c0228fcc801f18cc41887d1056a4b34799800e90631f4415e8625154a2b5c404d15f22b618d624383e109c22b6a007c7d1057a18cc31a8625154a2b5c15a822503d216743058f931fbe179c9658487001e55ea090d55115c9023e2c082650fa2189450780710b3a04841ea85b3011e20222beccb30f81023e3e8862515ae089456c857d0f9a1f0404795568afb093c3e882b5044a15f2404c7d10c4a2a943a4860b0eae1b64571876d0baa18ec20682639012225a090c58104ca1f443128a0f154a2b5c15a82250b3a098c01e81fd0f8204843e682530afb15f4931913f04170f941f1820a8afb1754aab42639fc2533c3cb41218fa218945528ad7056a08943058061041e0af49188acf0f2e00f40fe826302421f02131d16722ae0fdc8ae4121a59a00f40fe87c90f420ee42a781e90fda022c1318d5b234a099c0ae81d7016215f441a811f02421e023cbcfef2b3e3f3a132c79725624afc69a408f83f607f433a803d1fe5003e966854f0fda099c132800f011e0edc370843d10621d0c34b86990f7d3b8661393391e651e5e2ce87d10c4a2a94770863304aa084491882bd2b1e3e4c774915b00a61e5aac7c59d134208943e882b525961bf4319825b15820d8c571866f0d1a5572a93cf452502495e1ff92569e772b5cac78ada9dc3189415a822504aa080c15e82112462549c7558f3b2b5a3b8279dc03d03fa1f0496691a5019a3d4c79a83f70fda3ca42148f3a9d573fbc75583ff1fad549e1128fe12a4e2bb48d255af88da1dbc7c54ee19dd60af477052cb8bce4b2c303558f87c23632a93c255057a458431c9166a7a73d4c92383f924c54b2e442888d259a1f2c96581fca57f0af412a4f8b83b6158c580d2bf01ad2a9623784611345294643888330ab6158c28981a727a5207607f958e828f02a452882271f1602a4528953915c208f411f81472aaa189456b80b91c422b7c23287710c16078c03d92311602559c56d93c310322074415886f087e069c2b14147828e5552528c0a914a22a9414c8a4a9603161c2c2875f0eba1d5c0958d7109ba52b42544a519db255545284aa5aa7202a431280b914964ac414b829516025584a938147154a38860f3848101c52a96548875f1c423f84a6780db1fae0f844408aa4aa4f0a549588b01052e02e49fa862514fa558405c875f08c23f84a6780db1fae0f844408a80a34b00f46659526800300f40008ccb999607f283ed1a5061a41f2ad6d15d07fe459a6f0cde11d860c3477c55a3ab463b020a0c141083156ae02081fc9f170a64958829716023e2aad1c30d1ded567e1fb8fd6aa9705749d0c10d27413e8e1878fa2852b0a5414c82971f8535e619284bf1af154e69a6954b15c11ece3b587b28fa70fbc06082c286d3426403683688153568cacf80830fa602a4ad190a12a7234d2a5ad33f296945368a68b42ab5327041ac89b4ab4f0b744e555a585ba2752ad1d59f01521f4c76c934d0e921d5c57c959d2b46533c87685b30db24abc35e954cab4702e49f355a1849208bc848559f81521f4c12d959ea29b2ef41ac8b689f1b3e347db82892299567eaa4934cab3b52e48634f8d853e0a2c7c64d359a6a0b7416889aea5534aa48f3863323c9565e0348220ab1355cc78382331db955ce125823122495496a92910caa9f42e476584052189553654482db17795306aa791f8a143567485054b5a96a038a854d0ef1ffe0c4485450eda1da2be41fb953127530a7c7bc50ed9ef60a7c876534daa9a4ea416e89928153054c054509b8a6e1c8a76cd4c105a20b6c52a40a99db21f4c05485830b02426c31380bb27ed426e2c082552b3e160c2c0909b269932760b98388815355cc76c87d301523274a60d589150d4266036821e993b1d7c3ae862501724264ab081e319394e0e9c18ec4a1331604580909929825664abfcb9308be2edaab9c7d31db20b6c064957e9db33b643e9509fa01218cc8054ed99db2565c2c0909f04aa55d4ab98d34ab3f55d4ab9c2bd1d8d427e76c954ca13355d4763cec72ae60a2c84f83ff21313b66acb85811db1428685082891f053b6616d82d105ba264c4d782552aea0af4ab986330516427a763ced905163b1aacec29f05163dc2acdcde11db5566687f829f1ef9565eab88d352a9a426e312825504220af491895730516427c84d84071d8d38f63378e3d0ac5565634e855eaac30714ab082c2ab273cdc7aa83f71e55564603584d707e1563e1ba82faab1b052c0cd558b973e2ec428d8bbe9a6b34d44e95589859a2c7aaa6d54d2752266aac3d2830c664a12ac1c63324715606ac19580aaa31d443a49550ab0b415c74b907eab0718e431b907cab0341ac3199068aaff55244c9557d8ece19bc36155799efa033476947d38fa62b82ab4d101060a42b23e9c7d32ad155beaad8ae2aa634434a9890ecaad355e4129825b2ad2020cab68ac10c4a083cab7955b2af713945715579aae255a4aaa8625149617641238ac11dae0d74a678ae321d6) (q (ReplayFast.packedGroup 6 0x1a3a362c6c90e621b12584cf2d26151fc65848b22859b2c5c1668a7e850f5044add400f801e5044007861b050e1fc49f8945593a20b3c58e47f1801e0a1c9f88ade850f003ca2a800f0c361fc414382d92b710a1e00794110fe20a1c00786190c361d2430587572b6e56d416789d513920d8c05986d9136a199c343825313ae272c101876b07361484af355b58e92182c3ab8b21162a26bc1b181db01621b6434384e316462c5c58c876b2b6956e6a0895b8ab6b14841f092e48fe30a1c00786190c362aec56b8ae301661fc4ada95e1a8222682abac3e109c62b6a3f8c7490c161d5c1b186d90d0e138c12d8ae515b22b6c041876b0a420f844d081db25c90a1e00794110fe20a1c007861b160e0b3c4da4e6382d2066a3f8c28715811f9e336870c850f0a1c007861b044a56d4af095b88ca30d7c12d4287abc20a1a196c27d01264fda143ce630ede156400786190c361d4430587572b6e194416789c90166117caf589d7139619d4af687e70fe222b4aba835506b2270471693f304060b9415c825d050e0a1412f832d138a04349b28986aaeb1ad4aba86c30d3a2702af6c8711066156c9c794330a2a261c207853b139d55d63a8800f0c82186c2c285830b021d5c094835f1c5a4fccaba84e709ba040c254853728de09f47c655eb859e2724059876f0ebe1d443ae860b0eae19bc1cd95dd06aa0d644e081291c5a04c410195e70a26149428b8987139e07740b4946f018e0752af3c55b10d221ac3f0889905720a2c72f55ddab8e5716337876f2bb956760ec89868ca3003c30d95b71cc65154007876f0d6a18642c285810ea2182c3ab86510c8256741aa956f15ae268471693f303b655d47288563081e21a4415940507c22b6c6379309020612a40b985370a1d567600786190b3a1dbc305875715ae26844868ad90166076c33a959c8ca31dbc35a800f0c32167430587572b8a0d54ab78ad713422b944868e2d27e604c405981db0cde080c17292311ca2158c43688690fc220ac15c940507c60f8456d8c6f09124c241b385ed0dba1a5c32855c5801e18642ce876f0c161d5c56b89a115ca243405981db0cde5676728856310da21a445387e110561b0c66794050d3a1a5c34c8adb07be2b3c637835f1c5a4fcc984820306ce17b415c4e63801e5044af3876f001e186430d85850b021d4430587572b6e515473186412b3a0d541ac8b15135e2c5c58680b11ca2532c33a8e2d27e6103c43688692aea229c415843f07c2571458c8f8b18de02840818a110a7612a2acec76f162a26bc58b80b1299657ac33a886d10d20d7c453882b0d9210fc1ff8f8b052e5672af5c76f29962c5c58695e990da19d45954e638ede182c7318b15135e2c8c058866f299621b4434886b114e20ac44c843f2b8a3e2c14f8e5f0a422c5aaf3c00f0c362aea7f4c8a71fd14c5e2428640834722cc0d19316abcb19dc08684c2abc71a7405282e701be228c0d287f306755786a08800eabbf19d43378aa0abbb576c2ad49a388be268aaedc86d10d6229c44c86c30e6a4d7a67dccfb0ab95766049827cabaf2b9459182cd1515575628881c309b9505e0598c158246505a595c69d18291ede38687b7030d2c265848b2b2ba719dc5a255d18cde19b45314b098cde19b458455cf881e50ca6eac0e5016e3752a0bc3e10d3e505aae6ca89059a2c82ae5c23f044e3b7aae4d1e523960fdc8df4e779cee49241fd9234a9e353c487e822722714ef69f293bca9e308fca7852b1849608c411e9090a1434ac485055c78a42272a9edc1690a72143a29dc53b27b5571603883ff0d92570e1aa825aab831dbc2b155bf804a007c06355bda64e1572addd5b52b6e56e64d082cd135d56de4c995b5ab6a0b641698abaab6b292c1678a54ab6704cc1a955b1847a4022a29d4531cbd56b6941823f2201567e3b7866f2985566e72c8e6707fe3782ac7c1230995530e2929429073a530aabdc46b2a814e7e9cf8560aaab083c1294ab58ede2ad2854c24b047a42a272cce59215342a4aaa910eaad739bc8809003062242b267dd32719f537866f0959aaa831754aa055579d4a3f7c2028fc8aaab0c4419290b0aaa30fd4870414788d6051aaa4c76b0a424efaa0bd417087d533e73e90fc84c711843b685d50c76098c9e147d19a6a1f4255ec46b157a18942308ae6a67339dc91d4e7d9cfa436a998d0e1047a3c9a95fd2bf049608fc76952cb8a1e14240b69368a57f43f411e8f42a4af0f84733524f913222928abc7710ac543663b8855aa15339648044ff18dd251f2733ce672151051e2ea81469fd319d436141b3836610fa7ebcd350fa22b82770ced92aaa2b826acc40507fe4362691ced321b6101487e4cb388c22e42552c37d03a9202616885d51641051e3b88d230ac5003e2c4800f028e020c404483581fe075240cc6ff10ed20262c49549001d1e762c485871ab1082e23c93308153495c7a2400f8152051c10586251a6a003a105c0a9028e160c2c0862704164ac415e883104a918d6099835085c320ac40c42658b6610d2105c0a9001e051a090c7c50fd60b82007c00f15c1023e23589a6801f09940078d350c4a0b744e482970532160450784611fae3f841f08487139a2be42ea84df2b49003e047858104ca1f443128a0f044a167400785b30c6a202461387c10f8a1f3497985b30c66) (ReplayFast.packedGroup 6 0x37549f99151123a166c17890ed075e2412acac14f03a9454630a86170c36068c00782cf13ae23644da859b073619bc32c82f121da0ebc4e2825f22a1375630d81a31baa565458383591619375630c81a3059e27444eb89c9136a27041cd83591ba9573e1af83550346573cacac61b2b2a5152ae7c3550c32068c16789d113ae27244da839b1bab117caee43299baa0ca28a7c299229d37563a4861b03c60d7c04184831ba956564d78b23161a4ce458b5451837251429d7c1bb275d4ace959870ea97300741f754b796420b3c4ea52ada55a068a707c3df09b92bbe2a48aef1c1d293e337876f149d525628c815f11954ce60ed95949f270a2c7c952ada2d20a247f950ed8be209ea7cac53129ad1e5e87682970f2d24169568f94867b52e4a5b42878ea21d2439241ad92b60b6c48241a583e607c40fa94948347068c2728adf034606b414387570e920d8c27186d90c320694305833d0cb24eac99c55b58eae04c497a81332462069c26e433d835a185c30a800f0679559e22f83e12ace158a486d5b512194ce656b845f2671559ea469404a7ff11b44d14e7780420fba56dc0b308be30520d1cae315b6068c0d6848527fe39daaadd56b1bc20ff47334adb834a068c0d686190c161384aad81ad1cee068c3ab860b034a186456c8ac10cea1384ab38e5727e6185c1f5800f12262b5c56d89a127320f84231865908fe4962ab3c35f2ab72b5c4d0846326732aec56b8adb282e2b3a73bc1a3035a069498b95ba865f39dc99c43298106096a0d1cae315be2b0419481ad15b2185c30a800f0eae0cbc1aa955b1cae4fcc48982e50b360bc432c956d15a619d457295110a421b849af81a329010cbe14381ad15b20ca4007832ea97f229c362432f8cea1dbc30c8ad7065e2b3c34e86c3115a21c4af08b2b83b6119c2b1432f921e185c30a89130b361d5c094835f069e1964178956d2acd0a1e0d681a5050d0ca60d68ad9034a003c1978ac10c2e18543a8875706520d54aad93f31cae04c44898a091c5a166ca5f929f2742057456943298652282433a876f16564e3a194c6170c2a1d443ab812906be0d3c72b82e5141219d43b7810d271e21b448987ef0b3652fc194432f95821dbc33a95cf149628249c7832f165721b45958ace865f19d43b78615034a003c3a8810d271e21b448789130fde229c9cc86c5297e08fc19755cf86ba292a0d6c1ad15c156de2c685930c4d55d691884dcaadb150c6c354bf87160e3ca5f8ad2aacf0ebca8891b8a97f0bc41c194bf070950560e580e4a75f072c07147b78a4e1eda3e8c767282906b60d684e50e921f440d693af15c61754a098ad915c62b0433a8a0915ca0ed4346839d2451397e11182588a774efca40886d10d61cd445388990d8218cc72f41ad835a06943148ee106c656da0d6c1ad15be14ec5604f3b8256139a29dc1a515b22b8c3b887d10c523b84ab687510cea55d479d853b115a069457195670c523b84adbd56d04b514ee43888330a764362abac1a515b22b8c33a87710c523b84ab68a09271e21b4453825b2acf18a4770835506be1b0c34e8ace835b069456c8adf0fa218a4770956d15ca1484ab384e315b611ac86c886910d620ac9929575141206b4560557595be148486c886910564c2c56b951501564e8a0d6c5210c523b840ec839d268206b49d193f701762b5aab3c1a50fa218a4770956d15b22b94571825b0a4218a4770835506be2b3c34e8911115a21c479d90d8a82b076455e540faa02066a29dcabb0a2a2b74a0a853b2b9e2b5a990c15d071e4d02985c1df017611e40714f3b88ba038272bc1f103ea0d326dfd3910d892af61ce85250cde293eaed93be949b153497d86df10ae21f2363c5d50d8d1f4631481a50fa126963108dbe92231d9c33686c28c3f118c60a41a5834a186c57041a58c3e13940d24671873a28220d2c1a50c3e19c42408083264119c630f81a50c4a1d5c571829d15822b3c34e876d0baa2b5caad80a5115a21444198671121a13844d2490d82465562338c4e11e75187e30f8ade80df0844037461f8c3e02e49fb81a48c3f189456b87711342532c434882b1b1a55d43128ad713421dc4a658869105636341f1886d114e182c72881db1222243400786230c3e0cf4324861b090e152415a8abd034a1d5c57185d5028e395c2f2829d159e2b6434e88770d821bfc3389304867b243caf741a783ea0f4c331859a834b186c570861b2a72188c31281a509c20fac0d395670bb22b5c23095b6834f188c312861b034a13841f584e5149e2934230953915c64c2cadb41a58c46189452585d915ae0694571957509c60fac0d3833d239d069e36a814b1582499482e832521d506963128a4b15ae2b7c2ec82b5157a188c0d283eb15b6559c0d3833d847643aa0d3c69b0ee2037c36381a7115a20cc9d141a594962b7c3b885d9056a2af4af8861b2a72078c05c875f0eba04ac44095eb159e0d6c34e80a501be228c0d281d90fe6282419e94a902ca080ca0755eb8256186ca9c87572bd631bc331865727e6054c0a58ac1215342a46f055f18c3654e4796861f0c46003caf7c9130b3557ae30f86230c4a1d5c1b483ef2a7e0d4c00e82f104fd579e374816109e956e687583f921c156de2409254ab6b212c45186c6aaa7118c0588c14a6171754aa94f2d83e607c4a9f46c98cae))))) (q (q (q (ReplayFast.packedGroup 6 0x7740b383a5294e06641c282710232045c95c941903aa50b603280c31c5a56dc17c453ba6de19bc179876f2b3a261c292839d0a76274a9adc1a71f170e9c1594b2b83b64efa3dec66d0a425202339d35b26bd17ae1f085eb29610aa60f982a88cd3182c3ab84dd07be1b0c2f5d5772809047e3b78b2b10d220ac21f886d114e39442a4869d014a21dc36185bb0bd619a433987bb07ca0ffc7c5809f013a1e34a16811f29291e4e9848c6e8bdb17942dd859f0f7a17b43c982b92c4b0164106549faa420ab2702c3ab0ea21d24a4f47f59c0a1fd2959d2b3284157d6afa89c0ac470e3c1c88a2a964b02c40578b24ac430e745c5561f8c7218dc9494727825204f43934ff186b21db416b8b1b1fe22c42b0ec7490ea2534429e84750e4656dc7f4868eac37020472f4b2985ae2ca2b0cd535173d585e5a3835916d9585636f8b76ac272c8c5838391162145ae814916b061a42da55ed59d0ede275c4c38abd136958461f784dcac1f0e445bd560d84b6094c030832cac171dbcafd8abd2bed582612d825300fa088a580cb010ac1037e3b7869b01bd581e08184a8ac0b14cc39142cd93aa26bc4e489d1139a02cc22f876f0599580ea68868cabe357c459755f5abea2da2ad4d5a913a9580648684dcabdf2db45918b972bde2eb2affc60b1b6e273c27089cd149a272aafec8770dfe1b02afdca272bf30b5c50855f7977e0b5c59155f585ae2c32af9c76b25c952fe33a94beabe32c1c59c8b3d2bdf02cc30f55ed8eda274aaf5cb4305ae2c1aaf0d5e113990bce17989d0abc32c6416b8ba885e70bcc5db536f93aa4dbc5de42f385ae2c72016c75705e60d3c0169398abab1d443ab95d499f7057467d55dd8ece2eeaaedc3d1079a575e24184309f2f020c7cb55cf85de0ec2ae6c10318dd2dd683b9107061a468a2a0c2e722f111f63a887490a822dd20f3c1e7017611f407155b5869e093c1a9557b812e4d32a0dd41b081555962c885950c4d55665998b3f142a0edc577554d8d1e1c8a016c02d05f555062e183f2aa7b486c3199218a883402c18890b2a62f510498b934c9e8b54f431c86331e8954f67a186371ea552ee59e8b33167e22bc59d54b781761152a2ac76f176d50561879024a69b17c41405349802e4fa298bc02505f54ade2e183eaa55b06eca9e4fe98b023fa292ec06d24610bce09882f2a2cf06eca0a515d855a0acc1d28280a2a307cc1564fe98b06189a393c127027e1c9a7cbd3f7016e397e3af87510eba1d2472f432d8ebe1d443ae874906593e4e2ea8f4f1dd7497c1fc92429cbf096c12a835f06591c9e3938e5e859b1a6c1f0843f105e20ac427886926925562131c1b316c1069e13181a703460b3430d934c9d8f005400b80c6932b266422f899486eb03fc1ba82f4921b019c1f742cd834e098cadd41b38d360f840d984cc84c7098c166882d81723882242c5db150d0b360d38ee1034e003c416807b04c6068c30c848524620f74ae682cd2826575c336868d065d0b6e24080e084c7069c486862903460b6c4168ec70c4a02e4796954d035a29f454285d5297601c40f1875f0c16051c13181d9150227eca6988809d8f069c3148ee09bab0b9ca39490da82220b40d381a32a9a2a1c5a185db06ba07dc0a990c4905b50440f1882d120b02e406e482d834e3b82142cec7050a0a648b3915d07fe3baa404c0dd0fc702e4770425f812e07520d3c7e30346069c12f8d350eae0a7440482dd2b4a270416e89b506b21a743b68d350c4a272427085d5121a2732404c7e30346069c12f8d350eae0a745b489d31a6a18945c980b10c1613842318c1517511f8e3ab81a70346097c69a829d0c4a182c4ed84870fc60b74ad285d5138226d41ac9541053e3f7a3f1c757034e068c12f8d35053a2ef45db8b691686274c3b7869d06b2532c4368fe9173d097e12f80832aca020c0f1825f0ca212043af87510eba1d240728255016e0cb69ba822284bf020c328825f065a4fe4590432da7f2097c58e8b0d160e0d640d38b1f065a068c30588092af60a7c7c9432d8be20cb2393c5c504b1097e0d381a305a2020c5a1825f04160ad404186270653171412a425f8be2164c0d38bbd0346003c5cf868f0cea4ab414f828b1f2d069e0d187570c360ca43f194b709c22414716835f001e185430b875702520d3c0d382e51cae186c0d186190ea21d24305825f123a26bc58a8b190b36118c058869b07c20bc432c843f160e2c44417882d071a213c3ff9559263a06ac58d836d0dc22c8c29992b7075a1c9a12fc75702520d3c72b81a3001e097c8a8490589c2186c30c860b120a26bc5868b152aa62c62482c1e50c321d2430583bb059e27244e089cd01661a7460a845d120a15bc4eb8e490a621d9c4e58987149a273a482c45d29a11f8e98b83298c36068c0078757120a0ca4a5b8dd51c5a0d7c12f94550c3626bc30c8b1508ce02c43b786150c2e003c30595b51632532c1f0925c84bf185430b875727e6069c17282030c321d7c3a8875d0c160b3c4e488d901664ba417889b5138a0e3412f82b90fc61ffc98e836b139e057495b89869bab068c6ea861b28aa1dbc30d89af160e2c34a6583590d3a21b47f48b169bab068c16789d1136a270434e83590ede18644e4875108be272c33a95ed115a1b0a482c6150c2e186c0d1800f0eae0ca4a5b95cf1c86) (ReplayFast.packedGroup 6 0x13220dac26b02ce0e941c3413184d60e9c155411f8dbe057c28f84f4821350a498d9420810f19bc33a8ba280af020412d402d836a4fc40da86190c2a069c8a887490ea21d5c08f853506be04a49f9813105ca11f49a485eb261214ec36e8669005a00943d493890e460e2c02b8b41164a2de45c88a2502121ec479080868213075c28993211739021e3a8860b0ffa20ac98e843d070a2eba02bc7490ea20d7c3ab93f322a204a430a9349026219a401680250f521c8c2899389071618647169309138217ac17282030ede0ca4595886910d64c9423687e10ede076c305875d125a076c058860b25ca1ff498e80870ea21d5c728840f00ae0b345114057878e1ff498e83b703b615240848cfb02ba027ca31879106d61b9c02b81ed0f0d24b650e932117191d7658880af05721c9e12e82ac8cd3161c33443298ede4c2430a93490eae04c430c91510ea2182c4928b3d065219a434d840f005a0b34aac46dd8a761d5c29a8e2d036a18641af93f308fa069c08f861526920b9409887491f2e1d7c3a8875d12be2ee44ee866925d219649c4872307162df428981db0aba21a43fe931d0a6e2eca29dcf9713a214ec29a812908fa069c08f85eb1f2e2714ae389b48cd345442c29317055917ae0ee83ab0bd517b61c7931d28ce526229ac1a7036a11f429a45ebac5a0aba29ac7270c2e18541569609050258b400e814d1cbd11f69ad811f834e1c9c08f8cce870b103c166c1710a21098e78580cd1f71047e0d387571d1a0b3439381b50c32069c8a8847d023e255c5dd8b4116ce0ee434e835904c62c747908619172219bcaee8669091218645c8854f0cde57743a8860b2afa22b44518833109221dca1986df081e2ebc9f6849b0a261a345ce939909820f542da4263823e0b340da86191e42047c58e81b50c322e445d38b4108fa2d9c1ac8bbb0cde577430585ea823f11f41668727036a069c131846d03b61dbc1b3861905060894305811f12c219bc29a8359161a2d844968931015e0e1450b839d0a4a50a4acf92e510da21a443588a70fc220ac44c943326be1cd436e85ed0d8114d630c896103b61dbc4b280b1070a1f4429a8a1692cb18645b085358d3a14d24b0c1db0ede182c3ab8b2f16721a740588385142a1494a1492e510da0f7c42384dd09122cec336939507ee130208fc1db0ede18643058b6d2c2e2d1c4b0896516462e5c1dc80af070a047c51543858ea2182c3ab81dd074a4d8c0b383850a264c6470792e484c711f416681b514522af423681db04c62d94593c69d06b214d63b78e3c84c719bc0ed876f0c32182c29a856306b221b4434884f1056098a55ec6190c1657c2514c6190c1657ba23ec2cd0e4e06d430c8f97034e2ee44ee8bc1172a2c9c5a281db09ce11f42448abd074a28a4292942910da211caf28ba0957b0acc0d3447d8c161d5c26e83df17421484af942cd836a1d5c23e8e2d0e4e2af430c835f27e64c244e08f970599333e15982ad07620774b1649c18eae497426e447d957a3e5c30589d513ae27444e289b513821d9c2a4839108f92af60d387571d1a2af25c4c37305592af629d8727036a18647cb81a72b522e244e889af1392117c4e0869d0c3227244da89d70cde1d9c3349319157a0e943e88986957b1d44aa18abc97133e5c0da82cd8c32182c166453b9f2e275229ac76f2a8e333a23ec6e12c550ca65a08e51167106d629d961d036a57ac29d81e51f2e4a840d391512bee0ca4a16833b1f2e4dbc3a8860b025604a423e95e12bea2e2429a946e971315343b38ff12c1e2e24b158b7a8653069c19487f587620aca194c1b52bd63e5c9b795f70cde069cabb868d055a06d4af58f9726de57d41ac853b034e4544138847d04e217c40f2875f0eba0acc1b9837903aa0ca4228844b0fea47a40698fb88feb054c0a5955a88fb3e5c95081272c364ae20dac53b03ca3e5c0d3860b136a38144e2947d08fa275c1c886e1036a04a419dd62d055906d69b795ed136a56a4afa82e72c5606d40d887f5067551f67cb8e050a760794b0e89c526de57b44da81a70c16275c1d886e1055e58b409581292bc256a4a3e95f49c0b069cabb8f8b1c0955de3ab8e8d86be58a2702cf9726de275c0d39151254250b44c3853b2bea1a741dc82b3055a17c413883792c1a57b40f2875f0eba04fc0ea95ff0653189c063807d065114ee7cb936f034e14ecabb962f1c0a3e5c9b7853b2aee57ac17995fb1d1a05741c793a12c3158be17981db2bd657dc74683910dc21ef4b0c562d8ebe1d742f882812af6024c0ea562b876e1a741ac82e710fe1fec402960b867606ac1b655779f2e4a840d39151285a3e2cabb542d8ea21d743ab81dd02ce0e94a538199070a09c408c811728324ae4a1694a8aaef14ec0d387572aee582cb14d3f32c4f0ab41b982b2ac173e5c9b782f32bd6076cafa83592c1555de7cb936f05e614ecaf581db06aa582a29dcf9705e6069c29d957713ae38147cb89c5136a4dbcae3c98702ba0e3c9d089caaaef3e5c4e289b505e64dbc1c886e12aee26d44e295c70dc20e443b785490ea2182c3ab87fd29d61a6c34e89cd2bea04ac9f9813105ca4c2498e836d09ba273c0ab9231089a1442ae3c6e107221dbc2a4860b06be57d434e94eb2aef22ccae3935e8a773e5c4da92a1034e45443af87510eba1d5c9ad89d70a76)) (q (ReplayFast.packedGroup 6 0xa429f81e10ade1d243ea8421254a11641f885912832066c20f854102ce0a040cf93df055a0eba014c1e10a7e0714951819b00524d1423a80bf01864f7c2198b5d07a250641569376805314fc78f8095086a078429f81c50336052c0a481191e3e024c014954d022e4b0c2c0825b055a230c9ab554d890205240704f1f9e3e2d741565543abd626d2848ca8714aa0b5c4c94f1fa12214fc9518541075e504c0638065039607142a881d11e3e017429f81e10336052c9abce4924df0964a9c509196ba078429f81c503364a8c72483a528fa49bc848842729ae1be41c484e1094d4246724853f25460e94a3e81e1038a066c08c811703a215449ab92c30b1242429abc53f086949be08c811703a207140f085510b2a424602f941929aa019412a953896bb078429f81c5033604649518541136e0e94aec85830bee2ada4dbc2812a422d722a0c53f136e045c08c854124de26dc09c81e10a7e150408c83c10aa252a40ea816503160acc8485289a8b20b2431292b6a4df07cca3e858e8a830ab42a04a998232045c1e0858f153115062728540953307540b294188a8326dc0a585411c92069c96780b904b654e24dbc9b709ca2a6415681a6953326dc31281e10a7e066c0b2816925c615040b184e1094a13940b3819f1c9217c454f868d1c1e095453d8a9d15322a22848d36104fe2d762c18ab7a58610d24dbc53f03c2066c0b38165038a0b2496784e128b22a9c272819f153e26da553c47529452a7e29f8777075609fc4dcc5830b261bb4aa649b783c214fc0cd854109c2071416494591c924b3c0b48163094a1394a80816502ce067c1d7826f084e10cc2b58e41137e083c346959b168a26dc5a3866d13722a662ea9288937f1a34acd8b4516762a6453d89b90cda26fc16f8b5c953355645a249b9a4de55744dc454182921502549d4e7005e163c03082c88a8314fc72481e1033e066c0e2816702d205940b1954326ae11d427284e102a62a9c1d58a93259e09bc213854095274b8c2a04a7b8d1a2a6453a95df2aa529d65a28a9f0cee2ada2a0c68d1cf212948a8947d086a01241ee802f0b0a01f4030881d272e42445b58e590a8208fc11990848a832dac3468a930baa577c53d854114e942463468b45212255662ed85d514d54246aa99125212208bc862555394da574454c5125844e08ec8924aa782ca059c0e28aa7034e4b3aaa1c1e10a7e066c0e2816502d2059c3a482c92a864b3aaa3d3610869550e3a484e10ad62a9ca2c826f08b2109c219528b83e20b2a553d36104fe160c1ee843495272d145498e6680df01f40374a99a51641fc937928f09622a62549caa707c22a4aa97c581258549be937928f09d64a2a92dc48b07c2496aa3ec3d1079a10d2a37c12902a94a269c68bbf2b1619b494452aba55641a2a33c0410cfe07faa31d243096248faa2ac58d0d1d51462c0806780ce114aa16c65709451b1e34d86c6a8432b64ad38b9e9e7f3cfc9244e7795c656945de4b518b2239da5a7cac105bb2d0c16e89b4969316344864b31810a01740318458936f2d245988b4f16a226dca02c60f2aa5019e1f880670fa94fb60318084953b2a7c2ea8a9ca72b0eac39553838ea21d1431f535b82520d4a02dc05b01214c6e3bc8644a62f16c425a80ef2a0d4ba611e8c26a563179414c8d66a55741441fb905aa11f0f3c847525d93f62a2c1cb8a76a4a31dc43b58bbea34b2ffc605851f14853d365558ab30a3e280a72fc5231cbd2af655e8a848cd3572433491c507ea473a2f8c5f11e99333e2d88ccea24f1db4a2a46a98c26501224fc6a9093d307e01b8c1e984f16ac61346358d6218d284cc5cb2131448e7da8fab07ee3ea21b4c5c506d1423e2e1859a9f1f08dc121908e9ee3449c11690c89e47448c8f9822d218514ee29d8f23054e0a441518f709e473c8c7bb828f1f1d3c8e1528f22a2cf025c1be80ff02e9451e0319230a2072e7450f8519173543761fa8401241541be2e1844d141d2e560308b94a0ab14a4407c85f101d3fc625b8fca9e7f4a2c25a907e96573cfc595900c9e7f12cc25f90049e5f3cbc93a925107fe3cfa7eac5c504393e5e52a943314f93d362e2952e9e7717942f391469e470a4c15390969e43170c22386269dbf3a742028fa89d5307644fd4ea39d460fdc7544ec5880a0fe49324e8d8bb617645f84e5f8a2a280271ed103200e12dc8854e0fa562572c9c14e0585aa246a680d02b207612cc8194cfb86b62b3a5bec5a5252508d611a8b7d1dae3b1411b8eca96fb2df412182291dbd2df65be8f06846b55cc126823504824242667c5a90b464432659c5a50b5616c49234b958b8a087a5bec22d1db92d965b284bf096a47c25b2d1c9096e47025b0cb611d6e3af42598ec296c32d8425f84b51e992d8679584b71e452cae25a9104964b192c3404b0da1ba3ff425b90e4957b2edc16a8b1c81cb459ca2880e51c262432514c4e7142f04ac26e49dda37e3c0c20291e49383415c2018ec092cb113498f4961854a4f52331c6632c0d24c60208eb6925b16ac0ff47e1ab320a647f082972b311e1e85081a28ebb5234a1946dd9e760552334d5c908020fec8dd45eb9f820a94869453ba5563f0a29ad4ad0949132683784b320a911f60af85191a010e16abf836b88d632ca194c3f91fa90b3620e845485570a348d241ed8d36) (q (ReplayFast.packedGroup 6 0x2184295484380060f742038c648f1f133c70646799952554c64c8c290b1a542a2f4c2b52a2d16de03185b707e2542c6fe447382a636ca001c8370b0231840018e8b07f6101c7128c652a1639c46a18e8b0b3a11cc740842d1976391468185d393d220a2239c64b095e523c421883b0f96226c33c8011829233fa001c0031a7a16142ce854f0a9a0f6c008842d196a39ec152803d0a521c0c73684730f821f243e287830f42218c979944d0c0e181425e857708de33e4051950300120f9c70f44739c164c0467c831b0296370a008c45d1c7e17942098829104a205c3e5883f110a4b246ec80111cda10cc65a93132ab900462a5854d0c9614a4a4784991cf612dc07492f919f1000e2ce83fb080e18c423985e9000631246928c9f18fe052467340038c960f2c2a5854d0bca104c9be8829104a1e3c3e5883f291e126425b86770022000c3dd85d3125a527c61945e98b0217a46de947f0826205c44292ff1932542c614547f9892542c706537d8bca104c96286009b7b38cc2098817110a4bfc6544587882651fca264473880e0fec23985810bd216142ce842d0b0d17a66198d1f2a1634c22c3c6310bd236f420e85869b7b0fac50784cf18a117a664c8c431c320a94381937d0bd1161e2c38c51099e128a2c3d5090b0e1c0c31884cf19520a9401e8605111a1f2c42c87df19de052c6de4587899e39a2239c631080e0fec2c485870b3a16042a5854d0c960f6c294842d195e34dc62b8e19054a00f40318a0f08e6108441f9577005d19e60208678aaf7186498d557781d21262ab9c44f12195576705955ca62700f4705931319f2065c6ec555da58233e23efc2430fbd4b2615192c8aab730c433b9300aab312bc25e8df12a06337a630cc61106d340e2a7854b1a05554e6548c712a063262aa6c4131d15527e0a48cc6a89b152c2a4944ca91f152c2a6864b092131862c0948f080610041fa8c5f1c3e54242678e6d0a9a192c2a584b30922210c3d7814902a633e46e1804318c1523e2c08dfb07f6101c6f18c3d2a12133c6fecdfd1be119e61928679101537f62a4814902a6138c2708cdf1b6612dc35e8bec8a53152c2a6864b095e14a46fe84908a53152c2a48703095e14a273ac54b0a9a12cc3258e7510e54df6192937ca89b1c0c294537d8292338a9bbc14919dd39d69be84908827153c2a585e5082539761218c249c53123c6604d03811a105241bc8371c0e10047484837a6ee3304a268d0300923a542a7854b0a9a00ec9618e910b0216746a383fb0c620a9471480632a12133c73a80ef08e620fc2498499096215ec742948f085a221472e8e4a88e7153c2a487c7106e07f4239822501920212a49c1810a55124e2a5854d01de124aa45c41528ff205c42e544d82924dda9efc0d308e54e563be92d8a6ef31ac2038e9085d7193c17553578a864e529a2c5e508310ba62d882e8a6231dc42b052d38d0a1a1c4d25297877e1a9c3b1406d80da4c428aac6a50db1454e94b8222a14f429c192830f20393b968a9915507fe3b926acd2d31ab256e298ac1530296566a988c5cb07dd4b4e76b8ecf07ee3b42952c37b2925429e7fe8311214d390630d92d71c820b12937d43105ed3dce33695d28cb7197c32d876282430a5c247823f0241390605e827e9b8f493c9af4d8988fe19125aec6550ca61d8a59ac6f107112bce3bc931495af1dac29086770dc251fc2ad4acb8d461a842cd4ac786c22322561c6a705392ae63b88ab8957f1dcc3914ab983b611c42b14ab79eb20c447b94a9f89b201ac1f84a6b89421442014c4e1005126deb0c89ca84cb0fac95b81e18b8e1d8a014c53f0aa2078472484e50a8200a47108a6b136e1ddc59a8265033e066c0b28a9f02d2071c1d5937728fa26e4213843521422adc55f8ab9270a01247204abf8b664b0c347801b0b1a2d7255bc3ed07d600542c08ab695732ae41af953895732ae47338abf26222bca55fc3e115ad2ae65638abf1572267c5658ac3015e184430f4265829204e40a58265033a07541d58789040649ba132c16902ca062c1324b5d8ca64b4a132c7290e561bb4375842704ca1a3a4dbca6b005214fc0f08551136e371c6c4856b075e51340ce819f02ca04645ae4e41aa7201f4721943e96bb10cc213858316b9371e724853f136e00a4710854103c213942a8868d1b120ebc0ce819f0296069caa18e41253936260b394a90272066a53dc18b056529d6aef8a74936f4a9429f81e1291600a4710854109ca39242a8868d136e066c08b814b027207541df878905ea080c128954316d634446e3830f1b1126de952853f03c2522c53584e51c92070c0b4816502c61294159818b02aa26dc17a881d06be0cfc2c98e0f084e29ec4dfca890baa2a1a4dbc1e10a8214fca4582b3136e15ac1569521086526de0b18169094a05940e381c3254a14fc0f0948b14d600a4710854109ca39242a8818b02aa0ab4abd89b72a420a0400a858b0b2617d41f68763137e0d7c35952a58a7e0784a458541254a05949a29356a6ef3904adb881ca6af527c21a534580924b0c2c193e8a54b07840a4819a9e3f0d64afa4b5da58610da535c0290a82078429f84e51c92154423a856f27be1d1c3a484590faa5164210841f16ba049c03194a905020ab434683af033e052c1a8948304b208d494e8a6b14a60b445244b5d88ea) (ReplayFast.packedGroup 6 0xc22e86d128d6114638d868c859b12b473641e783ce152c2a48bae83cf03942a5854d0efa13840f340e58006152422e82cd08a224a437a86550cae210c0728c430ace1f5430c898317d5210e22882cd0a96152420e8be48deb24a422882cd0a92117455686f512ea2dc44d2841d10852dc6556841d000616cc596c45d08611bd61e983d1079e1bd2556c4510a960b345e9492988a215342a482cd17c1114627082cd0a9615346db8bde859b117416693e108a214f416644518006114435a868c91070ec420e8da488a31144166c2cd0a9a15245d3449b9ce212d470044519b6e0b342a5854d09350b3622882cd09c2152c2a480bb13d611bc96d8bfe8c87220c3218dfa88a30b340e293d909c61a3400142cd88a211743008451059a133c001845d09c611346de85370d19220e200840718790b3622e82cc88a3117449484510faa1154270861d0006152c2a4845d12fe423c2d9843088a324a422e8aad0006114444184cf13cd220e2708882955b18841f4845893cf2fd420083fb1bc5220e49484e30006152c2a4845d180204ac441845907d211444f383c10f12548c60b82b71659279e2a4854b12fe1174095888307a218f45ff846f0baa27ac6fd8e6d0842078c20184b51102317c67c80f5287924a6494800313ce195c32c854b0a8e1524270812b11062d741df87891832304c5b883330296306a4f3c0030cae151c095888316ba308425a84b1183a10b4611492988ba115c3ea86190a9615244c18bff09be279c00186570cb2192449449e79306152c60285db005a2ab24c1c0030cae19643248639125125de70094c918c924a62a5854d1c7e368c73680f1093220f4411954c88a30f442d992c30036114241bc16d005d180620e87d48acf07142278510893713945fb4451883e166a001c54b0a921804001854d17e625dc41b8b570cea138c60040e588a611543ab81cb09b9000e5ed86010ace000c2a68549093611441e9892901ca2ff44c18bf881cb2f6c2b3845d01ca14dc6e140e58ace2f6c300849b08a224a430c86210ebe15342a4845d099e542c5fd846f13ce078c07249298a9a152422e87d508a6071426793d917f9114624d8bdb0c02159c001854908ba24a437a83cf08a21f5442181c513061bbc28844518ace1d44288845d17b6180424d89290dea11443af84d71b7a1524604846f0a6e27cc4c18e1c9813159c5ed86190c02126c22e8dbd0a9214dc605492988ba36f42a685490a6e2ff224dc9770c0220dc2a685490cee2d542b3849b08ba20dc001860112ee2f6c33b85490dea0f3c604892910853026300897717b620dc336845d0ace126c37a875118121444228875f09ae19dc2a4846f1bfa24a470ec1b9079e35c49974c098c3215242718c089bfb152427189f08937117441b80030ace18044bb8bdb0cee15241e98dd9099e126c22994b70c322694471846f130137662a6854916a9370e22984550ea251826dec5090a161d44a344d859b0a4c026d2c17328052f6e3008977106e15242a7854d179e138c6de8bda98c314dc2844c438a962f4e2a48be492ef18042a5854917ca18042a78549178e117400185670c022f4c2a4897708a60f3c4ba884292ef18643a8845d0006159c3008bd30a9225d44bb8beb134a11bc24d89df0a2206e499783dd08612fe624d89a497a718042a6854917c1180627284e1106e1804298854b0a9a2fdc29e8bdf0cda2fe2300c4e10c02159c22e8da509c220dc2a7854d1786153c2a68bd30cda31845ea484388a61f5426783e9038a16dc28846f5abaa114a2dbc6f30dea166a2b3c54f0a9a16dc621841d0ace210c5e98549179e20dc6308bd50cda2f0a421c54d0a92153c2728bce8b6f310c20e85670b6e000c41b84e10a9e15244218bc69b7b19d45a54c618eee4c32621c5670c0213842b385b7000620dc2a5854910862f925face1f07ea37ea5e2cc010cea2d5a4f2c0bb08b1210e73d84b9097a37eca7a8cf88c03152c2a6854908ba2fcc3008bf50efa4f82300c54d0a96117441b860117ee2f7c2a585490a9a2fcc33694d117f118062a585490a9a2fcc70e846f13c9159e2a7854b0a9a152422e860110862f345f98567178a079e5fa846f03ce27925e2c54b0a9a153c96c8bcc9087153c2a685490a6210745e74601908610b430084e10a9e152c2a48bd71926117406989eb113f02ec9f3484389c2180441b854b0a922f9420184bf0966210c267889e908716dc421489fa6ee3142441c757089a1372421c3f51c3d20e62708be48cf3153c2a58bc48c87100c62f4601906e153c2a485310a6e10745e38bdd0cee2d2a2eec7750c8516de30084011926180462188371086100431885a10a9e15242038c3d02a616dc6d986bd0492177433c88828d0303a4a83467990724f7a300c601108620dc2d0800307ba4b0c2168031009619e42038c49185a30cc1528d851c1519e62038c288c0336f4300800307ba101c62b4601880e000c41b8601097a0f746304601906e168442186310e0614a462183df0006513443088631112227c30286010af61a041ee8c33064a0a9433c4dbd988620dc42184010c6216846fa85290e0637c49be8de9080e30f4a85858d2ab236f2621c40100060fec2038de307ba310a421c843080238026dec54b0a9a133c73c841d17bd3186a7a8c2c93d3340c0c088251137)))) (q (q (ReplayFast.packedGroup 6 0x416272fc049078254e49f78f4d086a0acc0c78e5f0a6e0ec27a6c1332b29397e00c8017031e05d26fed459256a39b420b806d270e1cc40f88063079e35a26c2d04b21aa0c94915430b86160c8460e430b9b0a40341858ff69b0b0c2419190b49ad7397c7a64d698782078c03f888102a6025c6fe93f297f351d491882c897131d8c2818e1a8817558c20545df90e2532a242c26b0fe9105e2428bf9113a37fca729099090a018c0428bf92b760acc3148b89050601246b48d8519660ab49a495210bbe162c6b58603141e023420b888497131214add909917f234e409d83651cda2e241a94bf9890a2fe48488f898ef237fc31f4bf997f22a2270dc65b09512fe62428bf9150a264c3b7848521220f7c23694cb10d220ac32084771c353dbea90843497f312145fc90909d0f0e949db4e839cda0d425fccdff17f139b62e386b12a11227e09a819a890b121423c889e9cd71dc42ea941a95ab0c6498b489f83c64f3c242d411113e426403883df1a961212568cad5106e2b4272ac1d90a324e7a242ca8714aa2a2453e848508c21aa4417881b0815227e44f84e308f239e271dc099084d387e2fa837b0501352e0a98d399a7256846a54417902e10e420b4d699c3e089c6b44e1f9f1208fc7b74e1d89c6542244fc89f09c639e270dca550d5229f26ffc619228d260e85389829bfb03fc0174df9a8ea18d4aa083f30592171ca2d4de79bce2d0a6fbc6570d21379e4da82df14bd2a962a2843685b30b645444345868a2a926e2c76b0a4a4aca6e1d3c10e321c7c3b1468b8b061a2a413cd1d104e1fb26dec721086d333e32b84a8996732cc66790e30b3e43826d3c6850d0e166a6d1cda30c72560a6d1d2370c6e491a6cfca89177a0b7c4ea4d9b85be29fa6cac39d16fd363e94d953c9b130a2c15b85e71ce600241334d859b0a08cc11f90929b0b4434113913e9b072c5c16a8b9e9aff2c5c16989ca9ae7402418490b09ad735ac11f8227226935ae8798233211535a61198f80913b227458f82d313a50bb632682ec9a9734e48428233218934e611f91249a2f186c0164d078e8e369a680c0b9059133de05893a3291a2ae21adc35b165d33d60ed95c099b71dd49dc44858baa1212658c1292b2d32460d1863e98eb1ac4ad9498393064392385c5d50e1520061c882e7290a2004a3947d98fb21fa41714c69888201b262cc32518e9308e2d9869098430c3c19083252035307660e830d063e45fa60ed04d060e409a563c6a7158d306e0ae839703111e4e3c992f49833160c2c98690982f2a2c16f89d6982b2854b118a18982712e4a554c09877a0ec2602c0b917f7077c6834bf98efa36225fbc64b01de35aa5fac5af1b352f6e2568bd38b6252aa385c77108d6578a335c66b0bfa1c2a5b8c5810b1a1a4241bc391106d097e13c809304bd2c9627d84a2925316ac4944b1396ca3402587d5d114d92c2e3318c6e85d703c41754af78eae2e541a84aada40648041fd91fe942f11843078c1493cf0a9c7ba498b832e0aca4c1d0a723120c3482c49758b6216948e2496f8b52168c2d69292925300f41528d84906b07cc945412d877e04b441a86a7069d1e36a1f81988d774e6431f42058d7631a46c7878d040a37fc1de875f0e9a0efc1e08df90c7e18cc5898b0f05ce2c2a35dc78d1ae637fc1028f33259a22142f386bb050624a23c6cd17192225bc1e083bd2a42379c6ff85e50d760a0c3c6884292df1e241198df89253359c6fc48438b56310461347cf9a961f2235dcdff0d761e363198df88d7737fc648829f0ebe1d3431f8ae08ae7184ca0b40539a722bdc65889291bee014c71d8e83184e1f1497993b51afe179c2d588430852180c31b8e5480a715cc658808d00a631649a78e1b078e00f442181e903fa1f2400287cf0f1a016435d896f12ea3a1a35dc6bb012125d63e783252a0d25be3e4934f1c360f1c00287cf0f1a016402d4929996200f442185b103fa1f2440983d912523a1c7648e6b096a0012494c4bf0966371467a40539962014c70d83ff012115ce2d58e8280a708f4029803d108615542ab93ad1ad224a471d93b51afe0adc2b94929811a033401e884301461e843e492e91d05014e2aa855700a2014c6c14857880a0242426c5af1b2a2c92421c2991d051f3e07780ed1b3e33dc735457d8ed6514a24bc0ef096e192c24b4573811615f42b985710f9e099a2bec1fd0afa1f042bb92cd04cd15f62be81fc906f0d64173869d0dc220dc451957c906f1fcc3fe960a8e634264062806c8deb14940ec94808c87146c45744f58e621cbc24584cb09ea188e42b884c81cb0f04311876280071174072800309ca580a299c5331d35151e29b8bd683cf05c441b40e58a9a15242a780e5179e210c49484d7099e1bd44b7896d0a962f5c0018643141e16342a3874d03ce1b444ed86891ae214dca06454781ca210c49485490a9e190c507858d228e15345e784d5099e1bd42a58bd70006151c4ba86890dde14dc3b181c71d3525d607285490a9e15342718bce92531bd422e83dd01c2039442186f5258600541f7858d2462000c22e89db03ce18f2421c54901ca153c37a854d179e000c42184e30d1d210e2a4854f0a9a2f3c32b8653142d1c6e6eb8dcb0976336a37ac0030b66160407289e7141e190a2b3ca4308de262a0f3c7790eea1a22072c1e701ca) (ReplayFast.packedGroup 6 0x559a1f1c1c90ec50d36353834c87a7059c1c043d18b4618cc41343cf81de519a1e6c54d0a9612621e1c1e90b561794a63820085a316c45e8416186be0be2098c5b103f902ce2df9624804704c41e183cd079e0f4c467891d0776008c4b383d1087e255c2a4913f08ba150447781d905a20a0c05987b308f231840b084831296254c4ad85190ee2455c97295671196294443483e312a2047441584dd087a1a54352841110f6257c37184ef028e175491f85a926090b464898131123a44fc1e8848305a2256a2a0c0231842259a0b0c02312ce31844a983d102ae057c0b088ef127a150c1d494d8887f0f44011941312cd0f4609892a10262247446c80af0046259c1dd83cd079e0f441e987750f6651f428985430a6e14f4477895312ae075c0af854b0c2210c423b894b240221a4437887110561e443d2843f087a04741f089510aaa137434a874f0eae37f44af876f10f62bbc277893d0a8202847c589128a830f341e980d707f23f2a011c7ff0ac215044ab802311de144c28b86da8fff0f341e88b2c8c231174238846712b61ffc4a545618a82255c3b5861111b2076c2b08869105a15044ab88d903b604c448e876b0a9224941dd83cd07a21ecc218887708ee4a1c4a5895f2ace48ba416c61102624a82308c54112ae1dac2a48925026224741dd83cd07a2576c4ad8611016610c423c894b0ab62944434887b10564a1c9d192468fff0f3c1e88e408a83008c01488ee80470f341e8882d12ae008c0eb88d9090210c2011cc050a82257c3b389250f6604c448e83bb250e20b44ab8d6910fa1ffca3682e510fe057405983d107a61e5408e84e112a2048c499894d12a614c4284874f27e60d4c1af80229ad3152c2a789531b6e252a602c3d307a224f46d28953129b15044af8767250e04c448e83bb0f6620b44ab84e112a229344a6492587a20f4c37090d4905b1ecc2a0895f0ece4a1c098891d07760f441e9854903b214949df886910e221eca7590d48f6704c448e83cf07a2182c308861312b635a44a540b3826224741e783d1015e02cc46c894b08f252da2a0c4e512ae07643b583d107a625342a08da5127a05741cb86e122fd15064a684e512ae254c91781ad8a4a07643b592fb288a4efa098c925035a04c447783d307a21ecc6d2895302be259c36f854112ae1dac1ce81d9228e25323d9c7b30a8320b42a047b3835a04c449e896711de0f341e88957165a1eca5fdce6713060fdc72c41318a82504c4a68957035a23bc2918131122607642a083cd07a251f4aeb84310a6e256c22e89532622057c4359325124a0e649a04131835a23bc4ab81d9079a0f44098893d086210d422e8513240221ac4a69325264224920d6cc210a8206b4a3e851301724f1c49e90e312a6259c5fd895b0ed2429c4a5860f0dc20edc9ae845d0a9e0f344168957129a156c528886910f6215494388af248d2fee6028540835b150405c8bfb035930861e683d10a8610d20d6c1ad27f215020d6c1ad122530766108c1ca5671d5c162528b8ede156a6e2c3971b8942be88590af060a430a2a0c3cd07a2150421a513584d60aba2a0c5410c3644d41e683d10aca10c2943c3cf07a61a7434d893318de25426fed2970d4a24cc4a881232696157236dcdfd12a5144636d85108a8315048928541079e0f4c6e1863f0e8e28a2923c95f245f138c4a852018a261572892c77d2811150646c91350a82256c1e683d1086a14c429f853d12a623bc4b3894d02be1b7c892876922ff24948a3c10d0cee1eda89ad135227f0f341e88430a26b429c2435125873a2492387c3970e1d15060eb854111dd31861e883d30dde3182871c5391bf9429e31290a6a1ab24f436f8da512a5429e1e783d1018a116a847d287096a41da845d1f3080a3c12720c61908a537f60b494769bf30ffc9174d6988ee114a396c0c50e591aee3d4930901fe3a6a20bc5810b1a1aea1b4c65f09450a6e20b83691b86105c6fc83691bfe422c6fe94e700c60f3c14d80b9274e35a495a429b882e37e40a7829a9bf3171c7368a0f05b34ad4a3a429ba11e37e452583691cbe423c9a7841706d237fc6fc8063010a0b640238dfd00e20fbc036858b17f2390405581c51c6e138454289931516076cad7846d053e0a6c050936713f62a0c29c819a933b2dac52f42d985b22672849c1dd2951423e1b4901b1a95422e9998731259d398e0ee8e62a10b11dc0364df986d2406c6fc5027a3d24404189921ca03701b472fc4770c8137e620b83691b86018ca3a93a726660fbc042826b0b02163400c804700924ee43ba8e5f02a6352c6fc868905fa406c0bb8a5f13062dac53a902723e240ec9dd8fb8a04f2dac53a91fca0371dd424293329cbf0da420b9475274e018c1f78bf9037a4ccc13593b90eea021402380190b1a071415983b125c2066a6fed45928ea39e26e1c779277118de31b810886d3105c1e0934f00c60da4a3a8bf91cf20fbc91881c5037a02e42c0858d058a4ecc00c80471b8609ac17d8de709c6138424389db0d1e55aa6e1c063082e2fe405c953886d3105c031873106d24ad46fe8085002e00640248e5f1b864fbca9c4dc380da10749c385f7088239b4a2c83c1269e51c4270901b1b860aca80dd01b02a64fca80dce3509c61dfa72fc4171bfa018c0429459256a0da4398934f1cbd3d3687291c90632)) (q (ReplayFast.packedGroup 6 0x330c1808c63190d2ade2a985511533146c5d7486790ce144c0e081c90335219e55b89ed020e4b1c54c83ab10ce2b6a54cd2c7020e2a6456e851b156e13b62768ada95bb2adc2a88553175d2b6e0028caa959700146464ab7953227b42a985210a2a2ed41d58adc9533154c5cd8a99174627b41d58ad89533154428b8b9c93db144c0e081c90339219e2a885550aa62bc457a848b15d113b62a885550aa62ff4601848b17dd13ae2758867276a13b46a282931a19219e43382a5153113ae65e8c7919560a3c27589ec9533349c2758d32952700740424a6b861e344a528c29f0c7529365268d0519920c3c66a4a4d988a36b41868d48942f0ef42a887770de2078247bcdc111ed2696a20832528292606a4e8ac7254d25f618e8bf692f74c646d2490f83ea07c41af939691a30c9480c447b8dde426a055c1f503e202aa167c47b272906968a882cf034a2342167c021059e243a4bcc53902d24af24b9c06b245925c602f819a92db25640cd45f7813617dc13e496b83ba4e140cc4969a1ae0c448524967818600ba3dec1db0f79258e84c845700d91f6603189128f9f0a5c06680370f9e4ba2144c2890fb23cca3c9c79300da18d24afc7570e921b620f0c5c303c1188e3e68e730f020ad46bd45418c461502011c0231b4d105e011841692bb008ca3c45b7804616da0f3c02303cd1e36011878c92b7008c5494959804650fa4abc023159525560118a9892a7008ca03494f80464b4a4a4c0231349251e0118d70928b008ca1e49438046534a4a0c02328c924fe01194d49277008ca0c493980464d6202fc02300bd230e01188c2926f008c9cc48c78046231a49ac023266d068601181a0925f008c991492b80464aea493c023257100be011802e8b37008c2cd49218baa537a48ac915255d246e55b8f8492331c0c3024787857a0ab43c34917852e0a647e74915852e0a647f9490b9d263b5a480c6770a421c3247fd037045a3fe2154c2a9086123ee0f88d3891ef1e2469d82371a210f8e0e383e28f6707643d9430b87160c2a363c76d0d8d1f7e2d287de85d30114174406f818201ba098c0450261197e32f8b2491eb00f45fa48f38b5a304a478c5a51cb923b60b68a6a91d7000c67548e9800637b2473c003189923960018e5a91c7000c72948e1800634aa46fc003194523760018e6091b7000c71748d78006393a46ac0031cc9234e0018e108b1f008c15a80210b1d20d60ec939e8e5f076c580470b8ed6530a34fd4011cf914ee32b8e22855310dc29c842680570aa4487802b0a75187e05d87d4805700ac154890f071a2482015c1f503e600ac9b5893a8b631ddca15459586be0d2a0d2c021059e235a015c1f3005616540f881a5005616540f985b1229e425a2d8c2b7004100ae4b18595050607d40f9839f00560f4c47645958552243a27ac90112b2008415a8e04834b444c843828f2255008648d81f103e654fc01040aba72e23fa013d00b060642ca010c91b004e008405584f5090d02ae05589011236539c3ab81a5125e246ca7381f103e64ccc2ca895903ea1d4416181c5071224ec721892106aa0d8c385895c8b2b00844aa44f583e207cc99940ab923607c40f993330155119e59a83ac8157246c0138f2d09ea165405588e508ce25c22cac1f129e113d648d8f2d0042260416f88e28157008448d802709ea02ac47144f58042246c013847108d225b2232d0ad217e0c0c80140ab88ca236a015c90f12c60e5449d4027818a189441a40218052246ca7381f303e20b0c0e2875128ea166401580270b2a008421385310a1a13849b4402192363cb4a7381f128ea07cc99982c301561d5c0d281cb038a1d442cc802b004216c428784a90e5e13d446d88e511a6285c46f44f59236539c3a481f303e20b0c0de85b10ade0084a3a8751038a54ac28780ab0eae06940fa83890c1623542a688dd03ae187c49a8969127e25ac1dc869f0246057428e86e909ea4cea30fc599005612a430f8939126e147492d46238c4622ba46ec8f10c3e23a246ac91b29ce07c4a3a81f3058616c43a881c50042072c2cc802b0a1e12a4397894e8b63246c79694e703e251d40f99333058606f43ab81a503ea07143a883890396182c2cc802b004215949ee853109521cbc47588e711a6235447088dd0b62237a475c8f5121623a447588f711e616c447d490b921625144958941128e25241dc869f0ed22932485c1f32142454448b8919121624542d8c69f0b6123d64b9897d128623d44bd89790dbe0e5c3b4815d03ae451c493472f8eae55d229dc1f30a751c4e01181e301c2512ca1e47118e261cbc38849518ede02924a6c4cf28b1252e36586d10ec50a2e1458c06927b516473688c8926712ec25a91ea924b186c57b467f864a2164020867e923b06f40e2819a9227012404249118a3a149c2918c0291df0e5c5a348d99f7a485c0c09042919f07640eb89d0913b227484848cb973e366c4e5487f90fe3c341ff920290ff0fe41fb8f1890fb0ffc8dd482d8c262b6a413ceff07ee3c1a3ffc3f9080a473a2a0c69f0a811ece29193208dc71de436c46db880a456a321c6a706a1184634e83591221132e34d848b0357132c0d593728b7f1bc41d393888b63150431186428ac331bc27345418916563a277c1dd0331120e7928f3107ee3d3a21fc775087b345c31f44118c26) (q (ReplayFast.packedGroup 6 0x2fd418c830120412fd6818830d22e12f4e7ba90c303023fe25e8c4230a150a4e84e8f7f052644225d2c16f02d600ba4cac99508c611b45474b898066355226dc4db289d1d763ae942896bb29a4531933914b92d360de940a966b0efc09481d4965b1d1c9dc4b25a8ba4ee2548c3c1025607744aa888102aa02044ac49e583c602e40ea4969983a25a47fd445f88be11ac230899913ca2a3a22fcaaf1336117c4f28a90960309d40b79423259d2bde11e823f1ea92bc61b9930895df0ce4002952a95bb149c0e447118cda149c38842cb8b1e0b2a175c30505d52b6e034806503a913262648adb20ea12e48294adb895a12bc82c44c9899241ea1a2c0db01b204a41b093ab03aa251c09683451286025c0ba4acb812e075237ac6e1072e1bd24b9c5ab03f50016002897283c300140f04971800a25c24a5c005129529ae002926e913f001444f4a4d800a2e2251cc0051c3528de0029092868b00141a24a33800a329a12fc00504bd039600280e4825b00140964535800a14d24f6c0051c69255600289548cb7001432d4989800a2d72132c00504c924d60029152918b00149d948a9800a4a5a42bc00525dd04d600281348fcf001471b4781800a50c23b1c00529511d6600294ac80bf001402f4753800a4b9a3a5c00511511bde00293748c8f00144624557800a24d22aac0050ded050e00281428aa3001432343f3800a4b4219cc0050ec5075600281d483931d9c3f3409185a62732029c00512e60fba003c03d00763fe2002c1c90aae15540298e79000a0ce43a58759000e024402183f72736054c36c8ec91c2e12d40778a3707e5001600280530e9615442aa875909ce154e0a986d88393052402941c1a61e1eaa02dcd6d192d0166980803d1ad90016a3d8c9528f6016c002803b00b1016e046808b0ea50166764947b1be603bc029934f1bca016c02c81531b6a02440f583cb0f021f044788d1a80a7070402983552702041c0028c2a8383070402983550e9615442aa87590db2139a0e0c1c11aa6041c42b89888383014c1aa938080a7014c0e08d1b012229ac69083ff186907060298c3501220f5456e405380a6215c4f64053838237bc4f681c900a6154c64a8a6b085e024464d83fb1949154e2a98e0314d602441ff8e268aa700dc19c9301054a1f243d687a10aa605dc053800d021d154e19c81c900a615442a98a33085a10bc04885450dfa101c9eb85e51c6128ce0e480530aa2154c676833926021f1497985ab14664f5c6bb85e5276a37aa4f6c3390392014c61589ed187e10b46258c67125210bc62749ed949a30ac19c89ed17a620543e58297147129360e0814b185d27b625f84b518da3b2462941cf82be39520e0c1cf03822b6c56544ed967a0f8459c43398672052c0e4805309da27b404883fb1a5a0fdc2178d1a93db13b419c809102a60ffc52644ed95de13b49a78091149a29ac20289ec94d715542ab8a6a95df15542ab8d21269e024461a84051a3629ae65c8581169913b62768ce5064a38aa526c4ed18da0c9461749ed89da38241928ce09313001464a4981a5e64ac2276d3c506710fce2d18c3a86730ce41f98dc91a260c9456544ab81ee4be21f9c3390956362c0e48053039e15543ac85570cb2024402d820306a24a9c17c801f13da1c844c085810b660fcc2768db49303196434844ab867212ac18483071bde344a255c33909560c444c08daf278a377a4c0c4ab13020ce41868d12930312ac08382e50392014c1048a4c895712ac00381c900a632dc19c814b14d63722255c3391b5e052c66e43398392014c19c8aef15e2260407b89891a920c5c68a81970292046c02584aa93132bbc578898101ee0ce418d83131bb6377c0e48053032e052408d8c6d00960fe47044981930226246d64aef80b60ce657783550eb2073c101835106aa27b40e4805315e21c8476485510aa61514003817706320c0c63c8d331a1e00ec32c869105ee16cc6a283731a36343425a833895e32bc46a4831d19912bc618c831b1a092bbe1aa8759039e080c1a8874b19ae0d540e48053254e32dc6088d0f05fe3452574cb3f1682145c5a34add880a346a56dc10702a92ade40b883b174928ce1478d4093db27b45198cd906263372519c319063e36ba4f6cd1319920c5468a42eb86660baa4c4c31b1a1d260618283011a91219e4c48426895712ac61a83f91a351d4e6f593b51aed14be0a9825489d7168c02183d8839313ac2a885530392440a276c3f71b7113ae275852f0b6613b42588ca08a5f13b425684b109d6073c3ac8ce1029636d40a48c3f0122016c11c82031a360d4412b92a71b220ccc1808a5c89db13ac76484ed1be612ec678814910ae314a276d47b09d713ac28987530e961c8a275c1c909da13ac29744ed8aa2154c48884ed0a2a146c52244ed8aa615444888a410a4228f2275c1c90aa2154c2758a33146913ae2a885530a4a147c5f241c98a2607240e0819b10ce13b496381070a261d4c3a58553000a31e44c089ed09d653d42d98723198653ec65e49ed8a2610d46408cbc93034b1c0838005195631e404885530a2a12bc2568cc3192a016c2d9814b07ba080c1168c8d04ae26045338301190d13b62a88b9d258e27b408388670aa2154c27683a9000a32ac257814b09d6323456d8b5689db4b1c0838ab709d92b6e083800518f2) (ReplayFast.packedGroup 6 0x299452e8a5314d220b4530427b933a0d6c5a242798bea09e41de81e104f20de4029427984f609e42c594b894570e641cd8a2a99870d8c12d4c4b9986312c18d906c9b83348c9f94b5d96ba29b251fc149147d36e604b955e9b6b00a41da48bf8a6222fa69ac76f2726532a64ec5391cc5302e2fc859a947f052c1284a1d812e09fa48bc76f0ece302a3ebca15143a495c51046d3857a094214ac7d70a4a145c51f41a78e9e1b4a010c1a700420a0cadd81a70042504476c41a7922e069c0108295050634348508c9d0c7e1d1c0a9813d029e094c12f837306f24fcc3cb8c94993b185487695d906f232522fac5f51b69245e0d380210506020c7eb46d38bf2348a34fc6f919390a1634f94cf2aa243aa0d3c6d3050a1dd431f86170506069c69a81a50c2a008c6c38641085e245a369c0211a6a0a0c14295bb04b6190414a825508ee01b4369842f076a0ebc0b38da69b6b0dec13d4dad8cb64da26d3c1512b19355621087d49a6b504414241bf837e074406e4d1b800a0fc268ac025018d1ace4c4868f0b021aca328cadb04350a1614280210ca23b62142c0211a6a540476c828304aa545c142879727e92e8e3a7837706a52be638c8d548f2f544c0de879692b74b2c2514797abb2162c49a4021804242821d9cd2306710ca63a78377069d0b161e082c5259e01946d7429f803a256a14cd0c921460c447fc42979b5a3a8c202832884eb00141f6402180420a5c1d9861b04ea0b249d380c10536244c3cb829f05322e8a1d9c2970576018468d8275052e00849dc877507820a5414189130766325214bc02127721dd43a3829505060a5c09483b5075e0dcc6da8a368c1316349b4429780424ee43bc8d1b0eea1df4320861b08ee0a5a1d9c37926c20ecc0c78434852f09d414a838b15f2182448b824b15162a1414b92b5059224342c094f51a290a5e57c82970c11346ea0880209a2b2d341aa8da6913f431c68a9038852f0a5c1ff8eab05323dea010c28304ea54e405c82b500420f046dc81e31a36150ca8a8943113d346e14a8d1b05060eb214bc297053e2be4a9486089b730a0c13a9539052a0ebc68dc1e301720f041bc8d1b03aa01fc9564db585760d4a6d3c9931b4e2a226d7c6f704412e8e5d18f789b5b3f1c7e683ff1d41369e2af8a7e995712ec26442dd899212fc9224275a1420b7466d827492b700544ad4c539682314c5dc427584ea0a5414183b5075e0204655883097473dec1fb8f8084eb0b7466d82dd056a008414a82831b864ee43be83b5075e077413a8379253224ec36e829505060ed415a802105ba4ee40ee9299127654643a3829d0efa1d94320845d06aa0a5414183b503ba0e2c0cd85130a72369c6d68ba316762e84ae28b9c9b5b36bc7b98db517722ecc0ed8dac9b6b157c5a08baf16ce1b7c6e386108abf076c3de87350abd36be5dd8bc1168e2db4af494ca9b5b1b7ca404da793ae27444da89d5139e145cae24bb58a2a14845da4d9b8046257a6c8c77308f5362e6d08d7b8a6e10da6bbc4b5097e3f9a6b8c65b1adb1d649b44d699ec23db42598f649aab1c7c19c4d49a94636826a2cd45097612f48e44d45a38612fc8fb4d3b897240d2699c1e107dd34b669690571d820fe482e4d2d9a5a10141fb8eb89a5b3adc1ff904e9a573c0c8f283ff2395349e81a91f7096e47aa691c6af0d56166a68dc2b500420f0413a8379124e075216ec2dd2142346c129821105760ad401083c1052a0a0c040813d029e07541bc8959075934862f983389a37054c16ec25b06c6095485082bb04b64fe41e08295050628cc1bc809704fe160c2c982dd050639dca10868f0cea245268ac30d22ed245e57c8609080a245c9d495248da7356414c8d048d9b1b3436983389a2742e486283f7217532ae15a8021057609d46554983930637842028e589a2329ac08244db8d9e1b5c19c406b80d6136a687c093018d34363a6875f0c7d2ab655690dd24320fdc9034d05a7a648cc79483f71e691b6e7728d050db63b9a682c3f707f23ba2678c4cf07d933b64ab86d8997b04e40a281d490ff21fc65e91fe99d73b7c7da4ce58b9a24ba670c42f0c813376a8089ac99b3257ca724cd78d4e1b62007c7750c7e003c0d389370d0a257a66ac7730e49256e00f895a99971d3c3a286d89993348c6648ecf080e4382664c40108063b5a661cc4b20052fe6031806d17f132f690584051e1d32e60ee8880996f46e419290289957249c51b4295852a5432653c3fb219932960a6813b03a9328e19f9516994311b45a04c9b863a435a64bc6f7044532560a7813d03a932364ac81d4990f03dc0174c818b6637da63cc167033531b6319927c98cf24bc3914c618b260bda629c35916cd30eeab78ac0891b1234a7049a39876268a626cc4d0f91313e0df81d101c514262db8508989b00ec3d687a12a39312e18c831d220107e6a7981f88e0f1c243839284988b0b4c5834c3f855a0de41594c3ba7fe118c57349a39346269a61ac5af008239fa615c297185530be613930f123130ae069803d1996308601e8cac80b30a9402c4c1d854a179442141418bca0502609c099012a04d2608d52129ae3682604c78105f1141e2838ab78be6109a3d3c2d316310456077818100762adc3d3811480b3023402c4c0585660ab41d8837b1809301e0b7802e980b0ce43918c0897eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1814987897292fb35443e248bf8bca4f5a43ec0f713d9209e35e85a112f91d7e3be847f08624b64683875f216617bc00e88be8fff21f43ff8826a16f13445264ca1994226d2855c7171295366ea0881a50c2a185c6cd503ba156292a77dc405209135168da91ab080a3bea69dcd45205634ec81d487da38a21f477e4311862245b267ec03f19f942ce96e8e4d25b234ca855ca8b0736297a620c8a30d8108062d58c410401429e78583251d65428632d84a2a12709cc2cd4175803e05d267dccfb1495422e37b8e2e8d0701b43414e35a12645c2605c04b10ad2f660108a4a80d701ac22d49e79c6a2b02341c63507d62f642e383508cfb109460542a3a9ea10c20bac01d02ea2b6a150c2a321160a8486342fd81f60bf21bec37d02e90a8e84582a313cd15d634185750cf9427619091b0a1370b9497a5097a3fa431c192830f20721a4c8bb5093a3d20c3c85f4cb7996e42da848c0fb05f5422e7d390b7054a46da28ac9110a4214527d1d18b23060fdc8ce45eb8bd6489a27fc437086213fc55b4fa1a33a0c3487e4f6996f20e445dd4b2b9ed20c347d04b0d96562c32672cd8719c93e0e7f98fa31f0542265b38baf174e15045bc499d933a42b2843c5af2525418625382dc92d348ec187918286170c2c4b45053860e434a810c0f1007a098280ccee70401362e6c584309e5318f42184195832a063c0ea4cab8a1e12a2538d4111dc2068c68041a78eae069a264c02f01f703ec53842dd85ba132425e8caa85ab0b5452f49bf9e5226fa800d037218a0c348ba4485890a0ab27e7d00121ee0c448554fcd8e2a1bbc55b84349f970b1ca9f4b6b81fe03ec5b582f685ab2d0c16a8b069f8f1dcc36c4eab855a0acc1d395209d2f561474b8eaa9a4356dc4c445ef8bde34827c2c181290d3e060d193cd1dc13dee55b92e3115117ce2f785f309b53d6627c84a49e6f092411d90fc83bf077c74343f587ea417279ac26b07610e7e1cf8b468aaf1a1c2ab4e619cc242fa799c45508a6528c0de81cb2c593cc6b1382fa9e5b589c3d44ee7808a3b9a794c5db1d922ef274bd5851d2e12ec9474ced8ee633b21d9c3bf07653c9690b8fdd02fe419a16cc2d929453ae675c8a268c87075415d86429e1f1abc9f24ee985be27426c1cd8314fd117e22e845e9bdb00fc6f64ee7807a01047b04ee580c654aa76fc7570ea219944a448bf917e10da76cd1ad236a0fdc8d54ed1a92e2502764c5d90baa2a2275cc9fb05aa2842755d249097a490a718d3430ded0b1ea77806129da02e416343079c620c7c18390229c6345f418690488fdb43cc8c9830d20c11f763f687dd2a090a562ac829492fb12dc4be4a2b8a4e5792480c76b12010f4601083d08f1b00ac3c6495583ba2552338ca2b0ce11e5e15d879692431db4490495da9ce2572648c0211921359e0108d66918f3a8c46342e380420b8a5e8c6611c61245e3b6891682e305c45e84b01817a2c024f2c3c113c923b623493c885d30084174406f824e01ba379c6f311d93a8e79681a48def080c37b4e93873a451a5fbc4b717ed3a0ea0894b48af300842bc4e6b88d639aa335c76d0cd5210e152884295af0e4456b41a38042068a73fc31f064240ea605d411034a302a6bfcd7f14fd39f662594e28a0314042184a93802e2a4a739ca8107c229f272bc34f1cae24aa736c2b3187e0ec2732c2ad2c4e0a02655c4b119564902730c23f23c9254e72b8952952f2ce4a198b06951b0e9c1404a7181fe075252bccad28721eaa416ca97151a29c44168a569cbb00ac49f4e5b951229bc53b8a8b106e297a145c0510b7a0a2a721c3f522610a2615b8288893f0bd424f82f691df23bc5994d95ac463652605c937181528e604b828085bb491416e923d09911d2e3ac8a38847b08f488344179c861dd468694dd082e33643a580229cab422c8e140db81b603640ea4e538ef2105a322c0210ef21912338c67115c932c665881e315b6279410f4e4f9ab234b418f887e9c83186c7ea4e3780421de4648455392ae154a71ac35d15c538c61bb82f69c5f2b6c10f4e2b86ee27b2322c1a30c89389e3b786751b7e4e3a052c0a5159d388e1fd8f369c37386c71190d304823c62711c243049a3b3270dd1b5216e091477d4df79bee42dc843823721a537de6fb8243045244a270bc759095138460b5894488cf119c1da4e09966a02644a24cfb99f62b8a5d6c3bd1759381684c8e8280b700f402d4e03a9ae129c34f46f78f121bda1e4cbd9213253341f543c387920f0a31ec63d25b24b8a6fec3ff1da537de88c822d23692eb65d28c94822b12c408a49fda98a27f21c9ca2b14290e1e1c98a1487070e1c0b58c0907052e5e78291f3048a430a5b6cb9716da2eb44168b229be72a144168a809a4f12f46934a058a4614845024defa7a212a22bec5250af937b60218f588d5b1ab42e64deba23642e411691c49bcb08dc12190889bbf08a48a044a189423a6a5cac61b17292dae1de81d484f72dac13d47258056008c3924a4189c64ada3afc74d0ebe18f228ac515148127764ee8ddf080e100c8e24ddf9dfa10047834ddba9921b62280c4270a0210da6e4c4071da1371e1fd83fd1dad29862c192c294a7549c5299263080e3cd2529c3fb07fa3d4a4bec03512f9267632691008beb3a7476582a51e110a861508fb685470a8c1528fa686b7) (ReplayFast.packedGroup 6 0x53b49bc82c713ca162c50e4a0da20e08a489e4a0b941628320b7c16f1c2130fe1de8c3f01b520663158818a1e7072c0828966988b31144da4517939e274428b89d69d9f3b3c99850ed80422b8a1cfc20f28e90e4e1cf839295fb068c7eb83c106712b465688afca13b3df47f183251ec530268798c08a05300845604ff180422b6279bc4b12381303633a8c0c9dab3b547a8830f1de92f3e2a4854d0a9e2f3a730cf371cc13f967f890ed15653f461698b20847b08f47a74f9b9e8e03347f149578046255c0724f678dee088a792d09d168126c604889b086e305741b84c45988a297a06ac0d51fa1394e11f824b1d5938ae15d8d0e9c133ad482482451ff507360e68f4f04863b526c4cd890b7e06041868f9a9b134344186917a9ab7494c7a083ff24f50a2e1918bc9253908c6118828a990f08cc6c44c7ba9420c8a53ac74514e90e6e1cd9510894305b425049178ab2245a3cbc1c50f2d2dfe2c88e528a0f0264283462383ea321a0f5c1eb0c452bd63b395fc8aa71dcc2a946b38e8e1aca1a2c345158d0a2e319828a9593078c7044a758ea238aa392c7730e49145663d851514e9283657f8af50a3e2832349c3230d264a721cccf671fda12dc7f242678116356c9aa826683f300f40fc419d92b206721c6c399071a2862503cacd140e1494564439b871a0e6c5bf48d991b23c92753d029236606047d340d581aa034c753438796660e1c560504d86be51ba0b0c30b02c20c8a73fc20f0c6932dea4b82190eae254a64dc2d713890c8e191904d196e326c7fd4cb7862e0c548064323996e39fc86483231ff142760ed89b4a04f427481383170636433a84ed027213a42fa895c1db2b39413618c831306364132894c76d0c75446e07d82f4819f3c540678fbea11342245ce50f78faa115431083f0a0cb43dc25e84af20c9244e03089129cdb4ad43968e6ca2333964ab584071bc130e661c9113807601047be4c39a00600f47b148d998722362884cc17177d440e87b9273096e419a87bd06d24f212c493f4fd584223f52644c2111281320e641858d191135a62b5877e87eb10041fa496f9ad225bc995434386860ddc19c4b5992ce11624ded03d064a48124b4c96921b526ee4dd89bd08da2d624ddc46f08d626ea879c3bd05e9355601789671aa943ae82b830d230d07ee33d81fa84eb384c13a4d6b9ad627f2859c03700f13bce1928d2c9b370fdc77943c998ea0f2260acd9b182a10042018f54a15357dc4eb47d3a70e1f4a060d289018203141f65051819a3aea463d05120d2101475d47d3918e01b42c087d292f725ec17b503b819a0002799d5211e6530e60c181851ec5133634e8123099a30e44a849f19c1e0cfc85449c393e2270c4dd4ff1940a27f2161c58f05853f5615e894093cf279c1c79620938f092c11f8ed4938727cc4e18837138d3f467ee80cd1e8134563b786c290af4c0c42b8d1502353b3e125823f1d9d2d8e5b080cd16c500e601c80431d591326101878903e60aec108826d09913486690868e9eef09541af95169e7f09541af8c969693133c25348c7a70e01b44638b4905853b7610782549db706f40cc4af795ee3b6c125910e87c7163c967437f927e4fd21a0c34106860dfc1f181d49d8b3d5411591409b2b09141168ee2982b3cac203924891df23bc6ca8c149cdb426410d8fd500ca116a477c8ef1829303e236846b1335245e48b876b0ee2303a313c6270671259e05f89669c63019422c4d9ba9ee4a0a379d35b06c9064e37982f4831b064c0c681d48c4f1bdc313492ba9061a4c33094a686ff07541bf909086a724ac1a94d778dde0da26b4c96f26593516718821e99f7137c1f64b6b8cb64db24fec9fd15352a6654c8bba94eb291428d8a3c94371bc453549f99db6443c11c909493ef27dc4ff8a010a8227e24f3ca450722286a3f3cb6b05f116fe8688ffb03023dda19dc9e7149509362c0858b0b1a2f246e041cd84820934883400f801e07346cd94e4839b29d42df87e7076207740078cfb09ca138c30c8a410c3609640e68ac7046a0d6c6ac83191a5a04e419d47e7856629d22dfc00f14ea35146cd85bf0d961f9a6a2ca75001e2b1c6a283a502ce25ac67d875125e2257a6a2ca7504b20ef40e6800f0ef22b1ca0893b909c6139467d87510c32099411a835b1ab20c646969303055a39b413880c7197933eea72800e961f3cfc9d290710966415a53ace37001d2206ac98ec5246a0ffc924475f946a02844ef41cd801e1de431f861914821ffa007c25921d6003c3af8d81046a096434681cd14ea2c3c5a241cda39247ec2028f0a801f0734a0881a5001d073612c90eb0ebe07340ee9411034a1ffc09c8881032e062c1d783bd0ec6001449d80950869220612b8235207635120e6c75f039a07749c28b4d110242ca675d61717812d8e6758d6886b32cec5b18359174133ae6bb8ff11fa11d7e12c94dd119209ec12c8cfb0c821d7ca0886292b1233ac4c980cd1dba033477e8f0729820a0c159954f0716210c17485e50f921f1461b8f0110264bcc21593510c0a39542af90ed8a4e280a67dd0ed04b2537467d50ed84b256245ec4cfb9192008467d50eba9ba232413d50e3846a265286ec1dd270a066a3aecb41168e285459c875d160d43563b786c0a19b024c65e50b39c92139a691cd2311912b2e0498aca9aa3)) (q (ReplayFast.packedGroup 6 0x37406c807f00f60b6c0e881e3175a150406e81d10902082c61f448183a2504427a80dd05b6036403f807b041607440f18bad09021fd47e592cf025a4eac416c7a912bd1fd624080dd01b204f44a3807f00f62eb423c82db09ca082c0b0826f1b4219442a9c4350aa615123d9cccb19a9154e15987210b6a154a328d4c9085e332c55f87f48903078c16d84e301ba036409e894700fe01ec0e88bad09ca05842408541a7562b1c9f2858d2121120623c80d908ba20b42a08ea901b62e8c28989f70aba21ac1ad93250f6629da06dc479085e036a06ec2db03a205840f189052a0203740df80b509024eac5028ac68903078c0b081d1037e120410582db08f22414a8092ad09c644f40aa80dd016a02dc32884e508ba504445882352a025044416835b0a26117452c8ea92b7a3ae43d98a771f16151437c952d1ae522c611a882d14b23aa475c85230aba21a44158435081e3e5a328c4e509c610bc2148d53009653d46038b0919962afc3118585158e4b2c6b5835b18c23b5c1ff8ed489032414a80865085b705840e8820b08f212042738bf90256078c16d8c05077e18d434192f518de07c45858103116225145844c0583a2058410584790902139c5fc82db180a30fea768d38980b05840e8820b09ce2fe40f19501037e194413d958897f304ac0f183c1120a02e4751894717f22c2c7e5826d128a1d6426e87470e9e1d5c3238d0085b71204273812b0416074416d80d9180a0cc41df8e050156251c5854c0585b601fc03d81d101b2058424084e7025605246029151175a11e4a0882b31cb61c8424f8a5f137e3962602c0d908f2036c5d1d151086a0ab45d6952081b75044a648c3f07ba0ab42c18fe91472036c3ad874d0eaa1c8c60242db8902139c0b081d10416078ca8080dd037e02d416d863525ea2816717858b1cc90b6e0b0820b03a20b6c0f180dd016e1204273842f037e11e4a08827b0ffe135491882b31c2e2be46b442db83a2058410581e301ba02d4a80848108f2504416d8ba31b062af4502827b1ca9385e0f180dd016e02d40df82b3055a387c13d8d330ffd2e8e755843485b71b7421494f505660ab42c085831c3e0a0413d890d0a1e0e9c6b589c684170b6c36a836109ca138c09f815303a205840f1820b120a540406e81bf227a194405a8ba29bdf1bc466a4ba382a6383c547931506b527961f683eb002a54ba16dc9e502a607440b081e304162414a8082db01ba06fc27380b5016e0acc1568e170d192b263988ba315dd27960a9816103c6037405b80b505b6139c0df820b027e2b244f2941103a2052c15982ad1c3e37bc70b877f2116383c52f8e5906e60ec270bc3a706ca0a042c5821f00a631d45788c6e9bdf0744a0889be80b301649344ac9838a054c9fa41d18106330c041825b0106038404182db27ee0d7c05c80b503a2072c0e2808309ce2b24217814b02c201348a082b3055a2a3c082849d09a2151457c83a726992b269fb80bb09ce0d7c0a580b9016e02d40b080831592088c03685810b1616342e48a291bde01348a082ad1c2e10d26f7c42925860ab400c8def0501385e24e8da09593020c12a416f8baa1b120b0c161010650443f1816f27cd2a767468a9c858f020c03f81e303e20b1c05c893f0e6253b4ae68bf4858f020ca7781f100f6251c5648221256a16342e482c709b92b2604194ef03e2078c97a8b0b01f62b244b14345a06246fc25a91e0858f078c4a38e1682df058406c813d010601fc03d816f14e207c4a778bad058e0d14a088f8082df058406c8e2102c2020c0b794ef14e105be23c81610106139c09e815314e2036c06c81f100da05bc4a382c716172c2c97a416183c6202466181608f2f04346964161a262096c0f180dd02c20d7c3cb825482c30384240816104b5119e7b98b05159905860f184e701ba02ec05c80b701c24ab423380211eee0d7c0a582551dc6088c2178f3d0b021634961801902c22b02233c1e301ba02dc05c8f7706be54040df83b5075a119c378931914521d1c79f4a79934a46a4888830d210129ce35983388a832a8c5018a73155629e428e8540980f012ca7a86230b024eac49a43f3a38624cc81a425f827207cc1f98cbd180e097a5cbc2030f1251bc9c28934839b07345cb46358c6a2b1c273435786ae2b3a416c82d153544be2c094548df31be4a2f94d69e7b16cc34692c30d1e50ec00a858d0cae5842776c4f512853b8e7278ac0856f10147768ee31eae0adc79e4231a25e4924795823122b10e4e3388392a0a7052c12d43d1880a461215bc2b707a13b861598ee087270e4c5604bf586960d3c2e493bc955307d4ae7893e88cb2fd42324a95845244b252dca9514b610445544d738ffe356418d8880860f0c1c6b9905295a72b4c1c78a08a28354041bf81f303ea00ac1568466a27f09540f8837ea27b06fca80827490cf0404433438d871a0e1a898c1e31011219e04c850510cd44368f9903703023ed21bec3bf166a03ec1be4a0d941a3c8a883d45904ad271e8f98f0507fe473211ec9c7047943d6874910d0b4e443a874c5a50b42167c8885087a4e243d4187919486fb025c1be4ed7a20e4a3c18791a298c34634874830f24c12a3eb138c611cc9296652c8aa314e615cc5474809a8222022496c1ff125a421a708cf551d820c9476b4a1d876a589c1d842c78106) (q (ReplayFast.packedGroup 6 0x46a43198061216a08fc2e583f125ea545c15a82e30fd21f0c2478fa48fb7469c3ed9197235242d48d3802119d223de4c087c49163018404247db880a101c3ed482d8d4e3f1a3edd189085246823c2c633235115de61388430f8615dc3c2479f81161f6c3cf92f304d2029c1cb8d408133026464a480f8eea54e2404d30918de127a3fac339129651240d044f7966613dc59f47e7a05e45bc18690bc8fc71d346a993568fc3045ca52474d87560b522c5c58b0b0651246334713a142344237acdb9033502ae05581d48d5b11d46d0467b901e0f62328c967197918d666587228b331a0c6374589807a543c1a545578b5e0c6c33d81fe8aa71b54a4e406b839601aa2a8cfb31fda0c6c7bf45419e463e3c506434186821f9a27fd31929ae52420f8c2030f1207c42ab44f59cfa2d3a0d5c8ad10a2207c0d544d38d1a1c5c539448189021dc455a4481955e1db4558445f89fe10c498f833887933b9c6f641fb8b5e07ea1dfcfe513f90e36a088992870f007400b8085809e02121bfc66d1b7e55221a5c03d03f909f60f9892704f909fe08c811703e600bc4ac90cc84bf04e408c811703ba07cc13e801d0126255412f427d84fe09f42c78a3685b7030439642d58a86067a163d5171c62088a15bc019003e021213cc05d018d09d626786ac84630714879420da1320f22102cf1d240a101491441e38a861caa0efc773050e286c66a41c7937a432a02ccfdf21fa016494041bf8b8625920b0c161080e388a0b0d26507fa3d52071cf4725060ffc92c40dba0ca440a06cd101250a0a947f140bb87fe3f4a05ccef3110102de31982e2816b0e3456983868157134c6b640838e464e2c672407b8b7a0832027c04f029202d2027c07b038e02ac4d6807b016a020c3c4820314e202ac03d81c7257a02d40a9808302ee03241418979016e53249a38205009e138c47b942d2a6e00046628d2f096a29fa05bc0ab075602d40a9808300f60ef43a683bf0eb623dc36c8e5a816b06fc03d407f8316154203dc0b7029202dc03d83dd0b02020c0558589128632c401485832992036405d81e328220324071930b1d0634e468080b500a6117c06d8e7d0fc2292203dc07b01b2078c07180b70106058203dc0ab01b2078c07180b9016a02dc03d807f0f1a0eac0ef8c1901b5077e05b8083017603640f180e30172504414d82d50cd20cbc18d828481b302ac05b80d9010650447768c9481b7077c9f440bb82a602de07080ab016e046408b80bb29ea16241bf40bb846202ac05b8117023204e406d80ab282254541bf80b901764a8c2c485992aca1a44855868e846302ac05b81170232052c6ae9515127e44fc0f88b511a7235cc47e40db832e39740c640b781560b6c06d80b703c60d8c40440db8156337405582db0156078ca0780b70daa04fc1b1836101560eaca8c84e509c6078ca08818f1c2609d42178d8305aa2af4440867716d902de05581e3016e4e1436e8565257902de0558cdd016e08c409f80ab03c65044a8a9501058e4af42b280db0a8610bc2738365075e12043588ac8816f08c4055941103be54641d583651ad202ac0f195152a0202dc05d92bd0aca25e42738d4518ea1ac49848c6f00a64d0c5774231815633741a581e3120a02aca0895152a020b1c05d92bd0aca036c2738543085e10ac240806d099e09e4064802120522b645828b0f056e08c49254481804240a456c8b0511010d2e0f180ab02ee504406481df27ee0eaca8082c7016e02ec6b492bd12f210bc1a58053268634ca1a5c283044a0a5c4408d050b4e00046ac434586e6446a16dcb4d2a290b1ea808cdd04124af2117c34b1e1e4fca105c5ab12c2309a0e8cde11cb2091411c908313f10586a0887e2825b07841f840dd8b5643d206dc71f0efd02ae06d81e3267e313c0b080db041607440f180e1275e507405580dd09c6139413a82c705b635ec730822f03c6038c070807f275e0d14a7640dd8156036c0f180e3275e5074070807f04160744a0880dd025a1384a098275058e12045fa8aa91dc1120607094ed045f19a4124822f1c8644b2163c1e307ba34e42c093bc825b036c07093af0416139c1638d3881bb036c1058e608157036c0f193af283a384ca0880ab09ca0e140b080db03a2082c070807f275e078ca0e8e1301c602d405580dd09ca0b6c6bd84e304ea0524a08812d068b2fd455482b2825b29fc1ad92ab021a3ae206ec4e509c60524a6483dd1cfa160c73293ab06b502ae05581d128222a1c2308a7c815750440e880db01c20524105829b01ba04b40f881f5121202ac7d189070cd20ccc89c412d82c2074406d80e1029250440f180e30536082c03f80dd025a4ebc3898345282612040f18bf505de2aa492e8aac890350440e8820b01b603840a480dd053609ec334434581b6058438981d101c205249d7820b09ce0b1c31a82db093a09ec1a242db954a3aac218412da8220a0c54e923705a243f206ed4c91cfa0b5206dc0dd027a01fc03d82db09ca138c10581d102c204b41e080db11ee53e43338479077a0f0406c94110902150429b84f48a832af475c8a771d52494437a8a5a89eb0f045d1448181b22e8c51882b2825b078c16d80dd01b204f40b084811d46251c03f807b03a22eb4272820b0ca213d409693ab105a3b4227acea308f23f2c1378da10aa51206240820b11f6) (ReplayFast.packedGroup 6 0x36b21c1c3bd0705190e1e086428d671d6c35948fd976a2a62126c5910499008e0118abe91f71bbcb02419d86c6105a015c02b03ba0672461c2b30725214e02592c082c305840714831921620c46e38dc8906337f487343fd9062473c1fe8f0690630fec2038efe819f033c90a4399873220c404d84b11fcd20c625784bd1ec91fee2578ebc8fd338f43f4900d096244123f4c4af097a401230fc1dd12d9184676084011d6d13362c685811a51126654a90e0891f24146474419864a49221f4c2b3151a0ab2120c6210c3e115c120864111390906320862108a60fa430f845708321394af0954326de171c2e583df1c5a57d412089b727f619d4429884b0ff6228c6ea89210c2242a450b8b7a8833188422983e90c3e115c20c85cb0b8e38b41ef95e105e64dbcafa8241224e4fec266884b0baa21a4a6589d28833188422985cb06c6094a064d0c507f642ea04dc0c920da026c461905881930324761907f013620c2064cf6d201a026c82c90810b52032483d88fd0282418c0649081201a0a9483f809b20b20b441fb82dd20be133c2208e7881931594064842b20c50326840900d054a026c82c804520fe16a42478905191e10e424380c90c66295a0f9c441141d026e7b6804f083241b404d906320fe40342d289091855026e840809b085a41ea04dd07f201a08fc83f841920da18c447d8ec3201a0a940248c2707f6210c3e087c520be15ec2f3883b25e6018c80b860503e6026c01780e907ba1604a84950b098e41d424c851b092910663f4900d2102241c61387c1102e0a9483f85a50831241e02789088283023461389070281242647d8ec3201a41fc112822d12264052483c5e5054a162428f820a920b169441488170f96221466685d90f5523ee7b6907f210218cc2cf80cd0066008452b90630852101c836448f8c52123c761908100423db401980cd20fe19042cf840520b210a452b90629063101482c448fa01a41fc2478061202a08b4031905f11f618a484088310c81123e320848f20be23ec8408049010a08948068629106320c44218f6c906342042f287e98852418a247c8fd20fe40342d2802110623db482c848f0f82205c32087e9210120c641888c320d920c614d9085106123f683f823f201923ee82c83f720fd230e200907e91430124042429f853e02123f5c42b0e591fa6214906308331794046858904161064217851f20f51f96180808883271514216931912f636940c940bb9d4a02ec7ef47dba49a0ffc79c443d8efa10f23e1c2530dee58223c2c19f14110a5614a91a48f033b7c22d474396522faa35cca272bf2261a322c7470e9e1d5c3fa45f39a1a0f0427ac04f11390f4e686889c8737013c57e43958f12080c12942178b36085c69142bf857e0ab21adc39b168e1bf4a8f839516650b6e3d5808d1ac10aa60b3892b070109ce06094a284bf059c12f804f03ba09cc2778e87077a28cc16d84e309ca0aa406094a30042068c32289a3259e2d3c1b984648553097c02781dd1d0e0b6c3228fd684e7097c139804f06b60aa40628fd686b70aa416d957a8553059c12f81dd03361394027835b13b60b6c12f82730a860f4c1de94db08620aa42f98c1909e90d6e16d825f04e614e41ad83d38c82139402789db07a61a4e02785f786c654e21e9c04f169a532427a435b8ef2536c79442a382a63932139c3a529d1097e16d84e309ca059c1de81dd009e06940a481390296045c08c8cbd0b1e259c2fb86b90a720f4c6d0827f1596097c0328273158e0aa41518d530b0a1a4c11a825706b50f4e27182db0232059c1de8cbd022e163c02781a512ce17dc0a581dd294e0f4c4958ac715b624ec04a8ccb1aa610c212fcda104be160c15146b989c60b6c08c8167077a32f408b858f009e06944b385f703ba4d8a2fbc3a5032e10cc04a85f71c06109c21b86518b0653d216dc167077a013c0d287430ca21d0c23b804f03ba059c0cc82db074a3f5a16dc74309ca1ae427182da8e8713940b383bd03ba013c24387790e8605240a58117023232f412d8785001e2b6c4618e2b26ca1e023c2cd5319b11e065b893b08e87077474384e5009e38dc24346bf9bca37aa35cc167077a077402781a5085210ac6d3819b0292045c08c8cbd0b1e259c04a80c7090e01940074651822e046432845e19e160c3c77743418f020d020f3c1e709510ba68628631217d0b8ea2188a0858f2b143368acc815b192c05642b9a6021f243d087c1102e00f42f2808d08324f5c05384e91a110aaea2c94a3058d09069b78f1f2a85089e01e831b0486155c2bd93d6814716bc01b831b048207fa044c0a32342469c04484071df102260278089234e028c8d0840107f646248c888310fb1070602793ec816f16ac01081c105d1028e8d38089222e42d411380a3231210a48d48fa5232e18cc60e40a3811210141fb8ef9232220c414d4089a34e1e148d480a30112465c2f290b5234e08fc4218fa48113022421491a101a63e92051d0b5234e08fc2d28021231204c43e292f30f560fdc8cb9191234e100463491a08113469c3ed8ef9011246241fb919105c60a6a044d1a723521f6c77c8061040642d46d58da90092021412791791f4a18cc11f85a5004200f424782ab0aee210c3e487c50d7e1ae42f085e30f421fac3a180a3016e1f9404482b885c71f6c77c824f234e)))) (q (q (ReplayFast.packedGroup 6 0xa767a4809b0ff63afa07ac47f25b903ce50481d7134103469f8853d0eee16cc39186f1271611ec1ed85830b02504c0d280290d7e1d2c219847501a2046c9818bab01e603d40f284e5004a0fbc0ea85f7057605240a58a3f04660d4c465827b138e27ec28e8a8281a3504c2c085830b0a16cc29e87770e461bc49f8872b00520eb435f874b086611d43f1938b01a21384a098de7053a26d414fcb3916862cbca028b3c81a3504c2c085830b0a16cc29e87770e461bc49f8872b00520eb435f874b086611d43f18d87271611ec1ed829f038a072c15d858f046613845528713020a0b9471694130b6614f43bb87230de24fc4014847b11960e644c98a7713f62a0c06885ec853f14f43bb85b30e461cac35f874b086615b4a0985810b06161437893f100520eb423a87e30a12361c23d83db057a2a6472c959b005214f421984751b0e4e2c37e829f02a6089414e84e509c21f5c4ab89fd06b1255e3f3909717a61794319820b07322e7a3f1c2811472550c00e802501260fbc7988a712b351d2e29e87770b661c8c39586bf0de200a41d6847b1d5636842848aa68d7f14f42d9872b0eee1c8c3788029055a0eb2284c4e101810af62b6874a81cb0ab42d9853d0eee454413782b30e2e06844ab80e50d9214242d982b322a209bc3bb871712ae1a3c32c81a106720af429e91250fc653246a98e0f04aa297c4fd8a7f137e2a0c28e8b748a1314cc28481b908524f7224ccdeb0d7e12621cac39519490bf61ca82fc8c8b0e543224ac9872a304a04cc39501312af61ca8aca8e270e5438944d3872a134a3fac3950fe9077e1ca81de825b0e540964341872a0d0213fc39504fd2ad61ca8d2080ff0e5403f4ab1872a302a1a2c39506892abe1ca911a86870e541a14aad872a2daa313c3950c4d06361ca818c90af0e5442b43bd872a0ef243ec39510f92aa61ca90aa954b0e548504a9d872a36b254cc395212105d61ca817481f70e5407d4195872a065254ac3951ad917be1ca85ee8e970e543a54a8d872a2be253ac3951a3529ce1ca8cbc94e30e5464a4a6b872a34ca52dc3951b5d1b361ca86cc89b70e5426d4a59872a32e252bc39515b5014e1ca8052800b0e5400241e1872a07824b8c39512e1252e1ca894a949b0e545354a49872a2932519c395146514d61ca853493db0e544f6465b872a196a4c4c395131109961ca8264926b0e5449a48c5872a231251bc3951ac904d61ca81348a770e5429d4759872a1d6202fc39500bd050e1ca814286730e5419c41d5872a075250dc3951ae10ff61fe8d2a81570e540554a178292096a488c06504a5145628a942512222fa42928be483b314940ec9429264e306a18ac4bb0629283e0868675013528361808319204640741fb901e940b0c0418c902289430094a24868f0942109a4fec10d0fd227de18d809a9333072cb0045f7872a2b2c140445f809e117c2fb8fc68d27303c4cc846f155d117e349845f138308cc1298bd888bf117c02781f10b8a084ca9c45c5809e3f5a22fc3950d0a13943438773135a013c0d287510b8a253c49c8487192e005400e92c308bd26b64e083610d4e1b8c4d649c183460e544a59383135926f61da825f075d26de0a480b6935b013ca9c8ac31fad26a620e872c85c70e9417149a3872a0774646495d991225724c0d5b11d81251602481c08fb3278c5f8847117d90c4e0278c448467352c7074131809e550a05bd0491ff602dc81e904b0466382418990470262410c7af814108524102098c23302610c4e18990430466382482586310fb10c4e8258633046638247fd904b062602dc214903c8fb33fec05b903d209610b4189d041183a3d7a119cffb016e40f4027904b0466410c3188945085a41047af85e525fe210c4428225102e1f641898c8e928b411c7af904b0466410c3188ffb0b5602dc81e803d054a251411281fd0f8a4bcc48c94c9013525161199043016e40f402787d907f640fa119cffb016e40f4027904b085210bc7af9041208e0504112822d12264042098c4071d6902de82480b70802410a05bcffb209202dc77d8eb520960084319823f07ee04c481f87c50b9607cc9798907208102de8088efb1d6a412c0109049046618cc1fb903f1ff602dc8208401208641bc22081f3085639e413a894492f74b343e68c8692f342a4aa18677136d10ee1478d1c862b12e404d4313887640fa047c08f13510bfe18982ff062a3fda3c4c07d02a914be9f8852e8be7013c6bf452f87a611bc5cf43d3809e272a1c0c04f136d0b8e1358381038a0b8a161c211058502b63e3888f01590f06a7a85852a050e561ca8789040614bc2f94395809e0f041ca83d292db1a7468a4965809e121a4b0c07d010200ba0c1c1831411255632b9502928f133ca9d48ff91fe403a4a2d047208a12b4168445592ce11520c1c18320963dac0c290788223546c0884943871a266a0c1c943030605fc7f549439f86060491146118c22489249fc633019a295a49dc03b006a010c75048c796462a2c16989d68c23060c0bf8fec8657231c4e088c7080e1842193c32b064e041c575492f809222c2495c3dd0b02542a485c92f0e51242600f801901091ace3ab86b2828316ac0a049078b521eaa47dc77711f51f8609287e080d71d5c03543c987aa0f22032c0651c551d563aa8a748eb7013c89543bda16e) (ReplayFast.packedGroup 6 0x10bc64f8caf08261c0c41488250f96218463e852d190a05dc5d540a38022324c18a80a3002232bc25c8269008a31da134c3150b5a004465d8caf0cf651320c6cbe70825028e07c8011062a10ac65d8c93193e104c41488170f9620349768c71002231dc00883150296322c0a480a3185103e646f8011862a004446e80f911c62384152818d11d612f40c08e0b064a31320c6c7030fc623a40c688d704d20f044694269829223941ff88e681f3004418a88dd031a235c470826911d2105447580f909a2236c7ac84cf11a60fe446844d18b4e153c15387de84d310b413488da882b063446b854b0a9a15241ea84bf118213e441c8bde84d3153c64788290f961e8c0c688d7007a0a9470594ff0a8e23aa0c6c18d11d209a446d8529085a238a134c54f191e209441f948f054e23820c6c03f1ce9004618a80110b4e063420a803f1cea0f643ef881110c251341348e33085639a2134c18d082a0c5400885a70fbe15342a485d304d210ac673856517c2133c0a48e0d07f23122134c03f0b4e0f644088861289a20543e5880d259a1f7c71c84d1260223d41878dd71b3a4c24578836704d235f22e9c3150022063420a803f0b4e0f644088861289a20543e587df1c16174c2688e388ba70c54008818d082a00fc2d383d9102a1f2c70587df08563492268c42b1a6d10560c68011062a174c2688429085e1054083874a882b174c268842f085238e420a87428e97349471c8ce7289a1d2c705474389a2174c0c68011062a1d0c719948f107a217ca26842f1c711d0e21484d18ba637a40c68011062a153c2688df50e06513443088890ff235d43a186ad11f610745e5474398861074389c54f0a922f1a268c4d10ba7063418a80110b4e153c2f28c8f1052205c3d187cb110a174c68c82a51842309c16f86028cb74e1c3a145d3885e153c647882510c2513441f948f1cd234dc2a78c8f10521f2c3d1803d054a382ca7f8cf30a8f05dc42944d1885637a2153cc8f10521f2c2d382a52ab5063618a80110b4e196c4108713031a153c21585d31bd1063641087130aca151c18a80110b4e153c01f8e75097e1f5c0c682a70856134446542a79c2a33bc1fc814918a106362a7842b099e1354224844709ae38cc677818d18620a0c1538dd3151a0ed23ebc54b0a9a15245fe853717e5134641087130cb615942a38315029213442b2854d0a92219a268c4d1088e112c3eb486790ce138c3b98bfc90cf15244338537181a2d6a433c54b0a922f123ebc14b0a96152453984fd1ae62d5a2a3c54f0a9615242a38bdc8e27196c3eb83150e260042113c6bd044d208632d87d7062a004441087139bea1c4c01f8e751cd237d421a84b31c3205241fc8c5690430c5441084e31ee520862b286771bb1196e3eb8011062a208433b842f0a9e34dc98087c1102e323c32d482180220c542d387d70a9e10bc2148d37104238e23ebc3150022169c2a78703097212bc25e84151be210a469888211c65105600883150e06144c2d3854f082a1f5c46a8cc70852219a46ac54f085253d42c295031a3e208470647d79bc612cc21a44158e06169c20a8cdf0fae0ffc6fd44158852153c20a88cb998e219e6738821854a30c220ac54f082a34942e9c021186110562a782a5186238fc0a483ff189100462a7854b002238046a184291c8a3a2c04685d30829106e046854f0a96522c4654011862a16b40088e25083639c426784b31c8a1f7c41084b919fe4db47408e8f0b1a13f40a28a748967133c22083ed179e219c2b6800488370c542d684b30fbe523c722883f085620444798e80802300fc18a85ad002239c4259841b291d00461fc8c65062a16b446a8e810aca241c25f8010920f152c2a487df17ca13e472248d5862a152c2a488f309722044430852b0302004232dc4291c7113ee1528ce8815713f405544d18cb62ab49bf84d109f60ce2468c14911cd232e2a585492925226e40881811135230646f88db11d216b4410c4bf0fbd1fee2a58549189227a462b47e38a96152447984b920a91f7e681882129551f5e0a48c3c8e971f2c4324713897212fc67946bf950a0b4c58e43159d2a0c546a3448f991e4b144834315862a123c70384051d21123e660831511aa10a43e78e4a862b013c6358e911982235418a8e07085e10a47428e4b0282089411689131add0c56660803d054a23542a783151d0a10ac2478e4a862b330471487c910264d440a483148133025404c463d8dc2585230bc763153117de35e942f0fbd17b67a883ff24c106e602781a50b1e09b40dc456f809e0694040807d134514ce02781a50892018c4d141b9924e075207ac04f1195039633791fa8107139404140d18b564f540fe40838106534423a80f506d203443bb80e5156903d604187770a7a11fca0f8017086615bc0dc80d1282606942ee80f50c7a185c30a853300461b221b4c08301a21ddc272868f0346262214ec1a3259e3f5a041c5ed01a2504c0d280290a7a1ddca6884e508fe11d4a7a92c307ba11ec3918d8718ce162c270801700321bc44f2836913da0a7404185f71cce0ffc72c45f79bce1cac1d6821307d117b6068853d0eee534423a94f525860f743918d8709c2006437889e513da566c59d451d901624b21b6c01521ed0a6614c836d01361426186808886db0c3c4684353819a230215ec15d06d9)) (q (ReplayFast.packedGroup 6 0x152423b8a2f13b2028416681c303524d4467e880d0af620ec2488cef030239a20d4c1c30a9e15240a183c500f211dc51780a32822276405082cd079a18a402f80510022199c39c81b103521ccc1068bdd0f6e149c134c4b51cd10836a6b854f0a92004437e860516961aec442810d19a620ec1348cee838701441ea83c50a9e01e423b8549028628bc051941113b2028457383cd179e017c389871b03862f743ba83a716964c245c1810d19a64ee467c82e701f210145b78ce3185a1ac409995b50419070e2a78549028628bc39c81b103521ccc0e143c5809e0f121e6c05f014605fc0c28cf2859b017c16680a2878b01e411c841d090d0b3667f81811d0108e602883d50869050e0a1807908ee05dc02883d50a9615342a48239085614e42a18bf317fe300c5f28245096a099c745849b07ee133c71242678146014401f85ff062a38fc71980f90f1d091602f80a300a200fc6738cff0bfe0c5211cc05107aa10d42a58079028611e42a4841d13d611dc5ff83cd08821114221805f033e0e2c4f781770146014401f80110cce000c3a0873f0e7206c43998a5902c6059c5c382391802175436088a311561ff4449836f22520b5c52885e704cd08e635286d1149213720ddc05f00a20f540088cff093612744a38e2507ee3a2a0a1c1430a9615242a78bd700be01e42158e628287152c2a4854f17ae01441ea85390869017e00881430cae4db402f81ba83873a4c5a5405f8386017c02883d50a6e10d20a1c05f00a20f5421a81c300be36940a180790146014401f854f0a9214dc29c8239146a23e45178a4508ee290c25c805107ae00440e1805f1b4a318c1e28e331c8a3664134864f0bf621043dd85cf1c7d08e60e185370a26050c08380790146004433387390a9e06c40d487330a9208e40c387b10f6a1ff445e870d17ba2e2c23c836f13e6097405082ad15fd08e60e185390a6e050c2a489e7166e050c0e185390a9214dc4f3839716b5070e0a1854b0a92153c5eb854d17e601e4051804f09c627ac600814908ee2ffc2ea80cd18bd050e2a7854b0a9a050c0e184e11799070e00881c30cae13849b641c380be050c08385311b4a00a46cb84e10385050e23a807880bf01e402f84750285070e00886670e72153c0d881a90e6615345e18a2d17aa08e45c0414380be153c2a684e1171d04e689783ee80bf01e402f804f090e04e42a585490a9e2f5c1e6805107aa00440a181bb89c61a320a1cc690eea1bbc0f08a6b121a07cc981800f02d2050a09cc13900be01e402883d50296013c0a4800f090d04e61e684e30022017c2a4854f0a962f5c2118079009e04e40a2848729ba28a4281850514e6295c06387530eea1a32097c06d18dd017e008805f083a53f202fc41d00f2110412283cd00a2152c2a4897f08f211dc210814b13d62ffc16f8aab059a13740e181bb025e017c12d42cd8a9615245f283d50d4a30040a485d5059a3e4a1e6c54b0a9a15245e7841d17e50916215807884730e5c3db407980a201e447588e5080a234203cc0a300a200fc2a5854911ba01e447184bb113621ca03cc8e501f2234c008807911ae014432b83d5099e54cc21840f987ee014203cc0a300a212d4249883f10224d4446e4051814600440288d530b6603e447588e529924b0c47388e100320ffc12288d3128e235c11c88e3085a01e446e4239896206042a585490a5621943e58c2711b903e6008842901f253240088d5304720a266738cff079a331a11cc42f04721fec20982891a6e106c69244139d02106c72242898a9615241e684fb1c721f240c088630a5508e600885b32586006411c8e391a6e0f347404239802212c411c84130cae4da4267828907fe25dc1e68c48882738cc1e68e70851338941e68e0c847300446198d3107fe195c9b484cf1a3d03e671f8e8b079a34f203cc8db079a2382028cdfb09a237a470080a301f21f1c0288c3d1a32309c121847280a323a41ff8de318d2355c028823900661e64066807881f313446f48e01082623a4051863301f230f41ff80cd0496378c2208c690966355c02885bd051215e46ba82b5182103e64308e01082637d405180f91bc634640a98db30b76153c2a6803d054a090c66687c10f921e0c3d0814907ce3e1466f44d188264f2a25cc02106291056258849281f3104c6fa88e90146004470080f91b9612e40f984150e2e1c740f044b9882610d220ac8e900222dc40f944139c02028c2a784151bd2323c2f28817110a104a20ac42b11d1104e6b38dfa879b153c6478817110a20a43e587a30b560a946138c2105be1eaa18acd0325be53fa07cc54b0a920614384852c814700440518c7101f2354c64942698c9e03c41e640f9814631c420a84051969028e65a80a3193203e41fb8c9281f30044a6483ff1851028e0518c29006a237c2028c930852327c63b8cbb0826008448240a391be028c65780110a9a1524a648c93097613ac406883b092632a42678e7908ea2f82051c8df014610bc64940a3814612d46548cb511be1594008840507ee30a464c8ee5099e197c4a584e68147028c649804311be10ac64f818d1975028e21788de8023004407c80a304d210bc6574269802209a46388cbb014603e418a84bd0b0e10a464f4269802231dc1348415829230a2134c011014603e465a804b19760c542a585490852) (q (ReplayFast.packedGroup 6 0x16ac61a870312f90b56173808883070084159819f03050b363e3857b25ed0ac601b8930853b486c8678fbd288e0ae4907427d808209f2144c4af0962026a13ecc350f921eb43e0883b064a213424b851f25d509a618c89f6848b31a421a423988ee10da106cfd1151107d652f89fb071e29da0f0c02505de0a020d3c04f03c2006443c8721034e10d410681f50cb2207438e8717025208e40de84451d8e0914134814b02a60132122c3470ea508e65398a71009908360d38dbc83eb013c32c82f9003207860d386590e4210d421b81f50b0608346b182f909fe0e9c1b9802503c2109a106c1f50d0e069c3908437086a196440e820d27b211d422086630ac108360fa8583034e1c8421a8659103a1c7411c83a706e60bbc1068343026e0ef41a483471d360b2c213809503aa053c0078fd6841b1c840d38435041a08e6390871d0cb20bec35d8244841b0e9c0d141f5834e1c8421a871d0e2e19640fa820d0472527435388a90bde24e449b8627158d08360d38721086a196438e871703ea0be427f80250b2e1fd20f0c44508ee0a720d3c659034e078417d41a7834e078600c941e834f083432c85b303ea069c4a4828903c1069e0f0865905f20dcc2d981f5034d08360f0865905f20dcc2d981f5126e069e09b8429034d0786390865905f210cc0f083a70b66207413e820d1d3626b4364427d8e42196417c85b30e3a1c5c0fa88a90b160eca0f0c5b30cb21c8438e871703ea078437b83470b3604dc2aa894905120ac20f0c3a70e3a1c5c13e81e10d5e068c2e6427d8cb216cc39081f50b3609f4158c425086509f60fa86590e2e16cc1b9827d0b3610942fc89490513020c243427d8cfa166a134d2b306a1099e37b821e848b00942138f7b0b06128211cc949083e0eca106c65903ea165c97185b312910406a0881a5126d00ae01581008007000c40c41e380062bd20e1c003056106ee00194ea836f000c0db41a980061e420d0c0030f290636001887a8317000c43b41378e3a1c5c19c407f8296285a015c543005606c40a981dd0336058c03f819f06c6398c6c0804f034a00a466794490dea04dc02685b30342054c1b18a290fa63dda09bc02b0a8636040cf81dd00fe06c41b194490dea066c0b1804f031a36040d1402b9b02068c6c08117023200ac09b807f06c651240c5804f031b0f8c0c6418b83ba2af413e402b8056062c03f8543022e077402781a504b653244b88ac9086900ae08c8543005601f412d407fa6ae01fa09ac6231cad01fe027807f03523f5a03fc10100fe150c39581b10316045c08c858f026a096a0d8c1dd033627bc0e2856f270906463b9863480ff06ec0d481b107520eac03f8101009e150c6c381dd044a05dc0cd81c52ac24b3c1079361068a2d3c72c90e9032106ee02781a903620eac7eb408f811e11b42378afa836301fc16a41a98eea55b431f419180422b843198f83134a421c2c4911080ff078c0c885431b0e4d5c0278117023201fc2c7818da86e3f5a0a1c33b158226b41ab8a4a8203360402780f9aa72203c64840a3a3ee430c18791728143478c8fa863123e501e63a287752669017e02789a680a33f7c3198fe0802311245194003814201e42158101014601442a58549002203e400181810a562174430883b102210549a880a100f238942598e708007017c0288ce3000630b42028cf881f3017c07c8cf90146014401f854f0a9615342a481810a56217443288610f061ebc40894ab0ae21d841f34011820201440a180031c320fdc73d400380f2000c2b580a100221104031952b260e33ec53589890cf21bbc344414398ae01442028e7a820301440a184bb096a39a40808e1901f239ea0a1c05f00a233cc2568cef031a040605084b300f1028611c80790aca000e02f807900a2028c008854f0a9615240a1800317ae28f40d483d708f227ac0508101036228c42a286fd037605fc6738c3119fd06ee2a78ddd1862373a0d8c2390203000c2a5854900a206a40a18a3d0a9e2f5c03c80a300221114220842b036206040e18e190cae12a41fc810114e2315a0d8c0030a961524028807900be153c5eb844119c60fdc67c41a98a9615240018be4831b338c07c8cf8800701e405180110cce1ce42a781b10e6615240d48513085614dc0018da5031a06ec5e38bef04d22e1423c847702fe277c38688b30ffa0dbc12e865a837706a403c842b00be028c144818d035214dc008854d0a92043434684e316a9063600181a90a6e01e421581430146014401f854f0a9a152451d8a2f146a29140dd8477148617fc1228315096a38ca001c1a90a6e01e421581430a9e15342a48489000628ec5178a35148a06ec23b82671485000e00881a90a6e01e421585130286028c028803f0cce000c3a087390e661524106871317de11e423b89df0ebe2fac16f82d104d205fc38688bb112634940c687df0b4618ea134c05f0146014401f8ce7031a33fa106c1a900f210ac02f80a3051206a403c842b00a2028c2a78549041a2f3c0dd804f13b2121c0508629091e133c71f83f71c190836028810d07ae06a403c842b0042083427e805f00f201441ea80a320321f0440b8d031c7e03e42028e0d18921124538420d814601442a78d251a86123c3198d3c83870144051818104d106a61e294110c52050c02f807900a2028c2a7854b0a9a) (ReplayFast.packedGroup 6 0x13c6f34139843615141568047009600642a38221256a08d4027889d1bce09aca3a82f5027206dc4cd8991131e5304173863322e904e62a282b3002a04e436583ef0b8604dc5b845478436151415682b30a8e09ea110c21b0a8a0ab415982210a8f013c08c84e5113a379c2a38f348443012c023827b0ffd086e2a282ad008e012c00a814b001e3904110821b286e2c245bf826b1cb5151e00a80470a8e012c296854b28ea189411085490b9204da2a5c4871b15152695a8d728a8f096c44e4545829603e4296c04704b50ca63a7832910fa0d3a295c38b1185115663f91e081b3036471a4241a96e069422a40c38186113c12083f0800f07cc00380411ee9023e732808e8a530e4c1da80ac894316cc32c810080773b9c7bc803b1ff9028e25080a28a3f186c30c95be86230c448e44505809e39da281c04f01f2140c1b18e768a07013c5a785050a06137a282c04f09fa00844d081db15c211c407c835f164e2b3a281c04f01f20d7c01084fb09fa0d5401580f3011e158c43688a7159e2b842ea895089fb008456f43458ee651641a281f122a913ee3b68ae089bf008457244678cde05ba1b4c467148d0b1e083851303021e12150c2b303450a1e027808e830716ac2bb410b816e16fc18c8ea6815b013c0a9814900924b0c2c0810b1c3a02b4906922707f6486c2178182815b012496185810216532470e8149016e1ad41508287085a10bc05690d3194e433a056d4c9085e052419182c7015a3f04908892924310b1e7d391b1125246ba056c049085e1ad40a480b7258616142ce824300f602b414e921509be4e72056c63107f615dc0568fba850f052405b94c90646042c66580492586160c2c087250d6a0a84163922123660a1c86842c78e0612f45a942a1a45646e491490d7050f30dc478410ba99205241918b45050e0a844898df702150a86a64814906462d14143822502170acc0854287a9660a8435e85ea82170c8c05b8ac5050e0b1c5668fc52456435c08584791412484c216819e8217042c29384fa850f1cac1438369085e10b414e85dd011d13ee91586112452435c21685d10baa3154909857b078502b6a648fc512563efc4db807b815a30d2005c0e70f9a0ccc11b8c73001601ea27cc0b722d60c6418190a48677018c19d4421890e108422d418d8b7616e46c68833031913ae2d986c889a304a458144b98eb6233c51244b38d1a3dcc04d44a186aa0364857449d89ca276a1f9c3f312663cda24dc8550a7252ea131c9a9090d06de0db8263019a3e641878f74836f1784765417d82fa22d42f181b68073011401c4497856603e21bfc32504d20dfa249c8b7186909f67d98fb11f7209f47ba44918c322cc21bbd06723c649cc7a0927b104e49fa19cc33906ee27b2247c14b204d0dbe144928d097a41ca190c01f26d1044618f83210135043e48b856281b30c6c3f24035807600d474f40a7a9463cca006d5ad01b2003491d8c15065e0b4414d81492476026c1b784b504a6253493c400dab5a3f8c01e80d92506333494287c525e64ac4936842d250a3f8c93f80d9007a4a0cad68ccd0c661f243e288430f5a1e8497985e70c0a458c384921d091e026c088818101b6029c006810f15e239ba247c0d91fc656b401e9283199a1f243cd87a102923f8c7a38f9b1712002485941118f421eb40c0811086df054c60a4105803204143f08ba5076106de0ae81b710060dba1dcc3b9076e2d7a0bac175044111fe271936888f316ac152858884030124100941f06fd0806333833d08520dfc0f982011f6e477401d842f23ea0604a7f87a10f9221648634201885e0dfc0f984791f66476401d85e521860c94100863323e511e623f8fad091e1e8c4468478891f060401d84bd014e003485e83251b6111fe38185a725aa222c44687a10f9621647ba8181007653fa23cc9190c66476a1bfc1f3085e47dc8fe84291f7247ec8ef803b0302179401094ff0f4622346b34275925e08ca0f9c1f306fe40c413a842f205509d67ae837f206211fc23c82751d6511fe81b84051d660a6c1fb902c83e7008481b847f205610141fb8eb3205a07cc21a447f9ff240dc11f8f5d206a0dfc8189039028210a481741f39ff20dfc81881f318d223fc16841f398d207ca212c04f03490dfe212902b08ba0dfa23cc405206d11ce38e8988884b100481b4275844a1094815803f207240dc7fc82a5199a0fdc3e2902d25e6094c63492b1205d07ce7728063085611040f9903507da09d42569032884b40e4214842f205e40d42398225084911ce81c842f206a10a4817804f122608cc212c1411ff10dfe1bf8eb3009210941128443916208ca212c37f1d6640dc8188639009e1904212842d206a3d7406983fb205a5324495903305122782212cf5d205e40e42cf903118563fe21bfd037080e40c207cc04f01f20dfc0d194e52a710dfe21295390042110c0108ae315ca3fc44d081db1496050c2ed837e888711fc56f44258c8254e2211c46b22ad087610e82328837106c13490a688373b2c7a58eac882b394c4c04413a4fa1c1493f43e78d7e27421ebce8925f90f367b891fa878b08dc84a43bd895e2f8a1d4c50d1d362dc42db435380420d4a1c7c7eb090d0d5e3c3802c86a309a4803831d22150d265468190868b1d3c352812c86873de47b0830d1f390cee02e845a862b))))) (q (q (q (ReplayFast.packedGroup 6 0x13c72682850546093c334832f05762d3a197ce4d06320cba151c3210546094a198c60f0ee2394215dc2bb064339340a9866902920c841428319009e19046f3432f82920c8695583f52556413c1fd9056857739340a98253065e10c419082ad0132528c13782bb0a0229c2197c431086e14dc1568d491d550c8672684310132054c190832f0d1a2dc460c86cb2c1239949f94321809e19044bc431b85ea147c55742f18b260bc4140428da992096a114c22f29d90036006910083a718cc0108ae0810b02148884115809e121c1c29284810b0c6c949828d250a02141fd9266810b0524114831b051a4a147f981150092021411281d3252210b419c41d3845224ac946809b01de0f742c28581051a3fcc08a8049010a0894289836f030210cc3dc81d32ae648ac1348a79103a28cc8fe428d845210a49388ff3045201242179291022a021411281490136060448a858883cf07543ac81e68453492c0a48153029e026c8fe826904524c5c946929308020fdc94292672a16133c2c68e7908922a52114c153047647f208ac149013601848a1806324ce017400a8ff3009e054c03e814f23fa08a4134828d07d604540c0831b079e10a4946928507ba0c842c284e115290a368fe82690452026c4b7924b184a4c5c3e0928d0f9a02cc19883332632022208ac14901363fcc1f581810a26007c00e9271011a04540fc928d050652cc14683dd22d2160c2c292a51b7232aa1f5d291085e10b4942831b067330ac938432188ba1a4c2488994863716ac5be42e787d60fb42c68320823703dc08b811a81b338d406c956885330a64296831b05cd0c9e76289f8861753b419c822e8527045c4b541f78bce359c4bd88848393097c01583ae82d3045c014816907162d04149885b100a072412f8b7903ee32745d741f7a63a521417293ab16cd0726149885b100a00a45a081c902d20e2c08b81dd03ee066c7318167175e2de498e948505ca2d9c16ad2f509cd07de0148bb9052621544598b4102d20e2c289854317764d7c36f81f6852700a41498029173a0b54289830b04be2de40fb88af064d0c2e16a853900522ee40b482d50a262d040e48b9d07162ebc1858b79005213bc0b4430b8dbe4d7c45987fd106e22bc98e8b6721362e9a16ac029173a2d0433b86fd0392045c0ee819b1cc606c40b38baf11fa2a145bc88af174e138c5dc868d06ba47da0fbc539175d07260148b9d02d20e2c08b81dd168200ac5dd867703ee066c7318167175e23f431e8b790616026c16a83611772072445e88b3103e1ff4af3931d09120c343f442d585aa2d02185cbbb06aa1a341b08b6706162eba0fbc029168200ac5dd816903ee0d8c1af8bb916ce20dc5bc84ef874a13f20fbc53900522d040158bbb06aa2ebc0fb8b6706ca097c1858b78864f138c5d341f7805200ac5dd8baf0dbe2a140b4818f0a262e745a0867706aa0e2c0ee83611772072445c88b30fde1ff427782e5263a0c9c5bc81f7074a2b7a277c169071600a40158bbb173a2ebc36f851306c22ee40e488bd103e07740c78b3501f20e945bc88af2bce2e9c2448c750e6231ba16acb6706ea0b52185c4e310022e9a0b4c029168200ac08b84ef02d2067c28981dd295e4edc0148b9d177619dc7b48baf16f2045c18584e321122e9c25293ab09161ea490f430b97761ba45dc868d26be22cc3fe931d05ca0c2a149c02b177509feb078b428373257c98d41198ec62aba08bc28f055a0a3c08b811903ba09fc53d81b884ff152c149828f04fe19448ae427f803a09fa149c2931edd152e4c5828e85270a3c1d282b2851f01fc07c42058526081414782a51f211526a4488c88a8f4a14936910108f23f8a2a2c5ed251d010e021878b07b110ee15d8a3280170c1400543c9802a32da1bec5ab08750b0e0938788856300541614217921e085a07ec0fd06f900ee1e4803a808b0114158451fa822147a24cc9f116110f360838d8885230a443cf417382e61be2001c62f00050f167bb825a842f0d7c10b422f825208ba121c7a7136108de1218237097e126219ccc09068e0ce2173c305063a3fda121c3cd05ce090c1e2423783e6151412182371fe915168048229202514b604d808906060a6226cc4e50d1912b6a3a889c87670ecc83b9057095a41c21d9d4630976423a174c2e9218d0df626c8609153d0b9e6ef910e852f013c6cf4267875e00ac1d6424d8b66154a10fc31d0636402a0f8c1f11f8d086e2368bb6840b3fac146916482731dec66b401b829604e400d8640827304e4023801b01c214b42a2804b1bce227472689dd19921f4c18d826b18c6305209cc04700360384296813900964bd4102889d01823932102c13925ea012c023800f28b2393400dc52d0272011c0258015009e04a410d801b25ea4e5c1a794590e8e1d3c13393b91bce2c243ff8d59052e0c044df8993019a3bda00dc21b0232013c29681390a8a011c025801b002a087c6f3889d01ea367c58486752c4e318c5e4930903ea35cc2c985850cc20814341952b089211043e9814507660ec41be871f1b2d087e2a296270096011c00781190a5a04e42a28015049a087c110c61b286e121210dc1390d4e4eac10d822118c61b8a110d6270a89086e09c93ab009e14b42a28de7113a589c9d580470096318c27180c11ae504e609c804720a504e60a58138836f) (ReplayFast.packedGroup 6 0x2c067815302961394670836306c2013c217842d1bce55ac24e86931cda0742067c6d5001502a67d09068811b2a3c156827119a1002e21784e3001602a40468b4d01e2257ca0f842d06d902a6a64895f01c10236a7a8d530b0210b44af8066801713941ea842f01520004005842d020d002e21780a909c6279400590e71efa0ffc0468ed28153139402781a5093a1de4579931b25ba341c0dc84a10c2a376ca0f85b31b82005400b8019065a1584871400b885e138c4f2800b1f5e472c04683ff1e05002e21784e313ca002c7e983ff1d4a5324067400b89ca10bc1ea800109c62794046842d001602a2046d4c90119002e152836f0632002a083cfdf25024794834926921fa0c6401e40cf89c6257c067842f01c203c621687d500ce2d342c094f481c30f74217842d28a1033e4af84e307aa013c35a89e5085e4c6c24e800104ea39f461c80cf07ba10b42ce808d1ec63f7c7f08f7d1fa63f8c7ec8c3517ee16ec0f483c70bca1f047ed87bf094e19347cf408d87ba16142ce842d085e0f54027895f263612740008c391cfa138c4f286b501c243f480190ff21ce440487885bb17ee0f1c04685e521f2129c2518401133a13a4197857e81c30f742c2859d085a053c272842f07aa013c4af931b093a000461c8e7d1996138c35a80e120d604545fb9277094e128c9b48a950a6e4f6cadf80e78a5215ac24840e187aa000473e8c3904ea147421684e50d6a00f461b9268819f138c4f2895f09ca013c98d83fd1062294c24e8c4b085a02ec152800a8157332c4ad408b84d60e940b393c705523b6a044c6371b89016e00f807d12ba1b4c1584059874a44d2029c04f0d6d00f615282b8806f160c8ae400d874e37ba004c0ab0951000e27d8ae28003000409082751aa653d42c0859d0b0a123c001800d001210b4a23803700121c148808fe324da151c4b9803d057205dc1cb87c10f8a0a442b48531102e458c9bf8149191e49e421c82070112459c02980e2801b048413a80011aa6123c006944700b6033c09082750002354c247800d288e016c216805929ea16744b987c525e6181c2bd85e503f649a435e814b23a9016e21680379fc243fc940926b011a016c0a48aec801b000c6a9848f0866511c01b800d250a49f487f88f5030a1f1c0fc880701160e848b0836705664d82006d4471aa6000c247800d019f43f4059c6410566074a006cd53006e003461387c7100e35449eb857b03f602cc2ea927a816706141d140379efa3f840288d508007354c24790cf00063ef490d82a51b1e3542001d0cf1aa6123c0568f132432307c3e292f30f921e843e08817006e486c90e8dd129ea16142ce81070e06485c216829d1f7a511c907853108f232b404693450f564dfc0eb80cf09e2192c0c383c30f6216e40014059a50a3f8c93688bf2201002638384128003048413a80010011002e41880bb05721f6c93440018966052c00086410296354c005842d01b2052412d8a8712c60a8ca93863300b100066a9800d29ea16740a480210c82096c07080d5150e4aa415180512ae2265c00084af0a4e49d4113927680ab18cc543400b809612aa004c1210012354c006400982960484025811b0cce048413a84b301b20024200919d222a45c48568f9f2332168435e85bd007a0f2c32585570bee07fc3e087bf0bf6467a004c66701b212cc1c581ef0c9a002c6dd911f217e3ebc8f291e10b7a16bc01e83cb01e207fc13087c10f8a53d419b80e70f7e4bcc2c191e705da179c2f282a506ce45248ea81eb085a002402a91e302fa07e2005c4b3060a0a9c35e818d168a0d340598f87007a002a153d0fd22723f7c93a83332041063618286bd168a0d3484680b3860a0ccc1298a5c801716bc0ff87c101ce1f34005913906660bac059927507824952005c64d0b5e07fc3e3888f0f921e843e086bd0016311c2ab8d5f1f0e44ec38182a50e021bfc0c191370c5610b489983c3054e06346104249890a0ed2123c587048e09247a145879e06092c8f24275a57e089413a812085e30bc484982fa86f7006c31141218c82368c1bd92371f920ad409090da86f7161c15990db049e013c2c3843708620ab40df95212c4e0dec8c19543060225a48df86cd268d16260278b4e8b0f48e491b864103a515e6476948d267907de89091ed23de07dc8a540338b3e00cc010893e8643443c19090e489230ec424841e78b22163407e81e68aef2c4464d8b7a8363045c0d84027804e431a2b8c319060240922b5c26b0d3d15867b3802f0092095a1f9c3f303e5155649d8ffc8a9f27ec16989868a9b3adc1868ef08a9709a4586452d9616139a28fc94f026d140608b9370809b045c4d1856f009913be10994748967045c429449191de02b2173c4cf05cd10060f481ef21590fe6abc909d064a41421fac8d913e90fb64c48d2887d702d43788392879f1bf425942c3822e0774161896b01021e321b7d05b20d20ffc75d4339809e26ea197c82326890c861fb90ee8637053c55e896085c30b846cd8ef685c30fe4202918e85770c6c52642a39e8a033402840d5a4f603546368942850b0d541ac804f13960a1405780b1162e0a8c5c64285809e272c2978071050a2e34a9a82a3954e138449e42859742175416f8a7f2a6a39fc5cc93a305c24f0a10cc6a10cc9007600a801d0432254a127c6410642)) (q (ReplayFast.packedGroup 6 0x28c21a85070b2e109c2c982fb0532252c34540f1822e03c407d8641040234ec59d40fb8c824fc459d853901e2045c07c874d03ba3a1ca0882b7040211dc58984a50952138c3c9858d168a4de411b8b5d132503c608b80f90e9a1a34073cdc30625030e69d953b07e502ee14d824e816703140ca40518c8202ec027889d00a20a0c05980191efa0894168814900320f547b184b51fb6093c031950b099e02040a781e7018639e2028c02100a1038e31283ee817702ec00c83d5049d02ee05d829b016502ee00c8f7d07aa089406084cf1fb602ec7d7955702922b547b140bb80320f540a9955680a3014457040b380320f54aab401980023f2407894c901763f847be8fc91ec603c47ef85b3283e00644a38fdb01de039c7d785531f3e0c3407184b11fba082405940e79ec603c47e4941f0032251c7ed80ef1fbe3df4a648ea50632039a078cf7d1fc63f7c7f080f104ea00047b18c351f920c943e3888f0f8a4bcc9588fd9085a3f7438184930aea15ec2ea831481e300047b18fc9097a3f747f08275186a10b447b8fd881cf3f2407182752226202c3e292f300e202eca0f8019128e3f6c2588fdd085a3f649588fe081c709d4010848c81b714e405140d98dc22b7206ac60d1199031ea2c83f10b8e232205fc77708ea4f82053c11721b9028e08b8e628143120c77584051bf1023e723800106dd01ee0b58a7080d713e417f81f3063e0c248514067828a00c2025c433055a029c97140318062052c027803106c613940258487011e4eac2148e6d0959012e0188363011e4eac027889d05b212746f386d52ad500c604793ab019e13940278031090e10a402581171aa6138ca7a81490b0216146658191259614540e680a300ce0714062893504ae01ea033c1171561012e01884e5009e10a4243808f0096019ca64810680cf138c03394590062013c06784e5090e111c047842902aa4e144f7806b01fa564488382350a1602844a58b710e2e02ae159845e81430a640c8807a80cf023c02780cf09ca00c424384290096138c22e93ab07aa0694396845b0e921d4430e86210046019c333941f299214ec00a8017003205549c28b970a1a15844f782350a2a2a1c03d80f501422114423885510da43645018aa315664bec55540a1898a028408689fe81431314260810d0916280203dca6713ea29a45328a63035a29b2033c031019e13940278429090e023c025845b0ea2138c0d28115020e1e049c2850f0a69012e27180cf009e06945a6804907ba53241188585015500c604780cf09ca0f540278067002a005c00c8031009601240aa84e313de01ec14c89bb04ea02841ea827501c6033c35a8d5b10620ff42d781ff0f8e223c1de8f2f08fe19242ab87032a4d028688380fd01b6298a03dd3ab169a4e1403d84e3019e1394027953b1296028422c860128b2441c11a869308ca02fc38b83f4817f1a4c28a80d48143252c2d99385019e013c0d283a9156e10ca03dc4e3019e139402787490ea2257c096953b0a1a01ec971843280f7257c3a88749034a528c4a7832d0ac214542a086931ab5019e04793ab019e13941ea804f0d6a0284961941f0b0216742c280a312be138c05f801f07e2019c24e8275080249ec8f1927f21f6494c000919b20ce49f461a83c70b76193402087c10bee1efc2fd855680cf013c033841d094626ec03d40bf89c6257c06784e507aa013c0d286b508fe01ec24e8b59055654242a082570d2501ee13a800100f5028604780cf09ca4b0ca0f85810b0a06444af84e3014202fc033841d09461f8428a40bf824a007c01292c3283e023c06784e507aa013c24e800101b21e745748a3702da031c0cd80e68143138c96185850b02507c06784e507aa013c23f80a1093a000406c80db1675028602781a512ce35545ac8601024e54242808514811f023c025811a811f033c27280f1030e023c1b081530dae04fc27f80a1017e145448e8118817f1c8c5e8872a81430d8c06784e5009e379c6e6823d0d25023e0c384e3094e03c406784e5009e069435a80fb00920f740c885810b0616144af8ccb2a1206340b88a71118a1434112851502fa0e1406280bf16b2023c17789bb0aa20d4484b90c323e602840c1408f809e033c27286b5094e08940c8851502fa0e140538205011d05c64af80cf09ca0f5402781a50d6a071407f8459093a09d40be83bf0a2a05c44b0418d81f60f742c2813d031a071430b418d819e066a07dc0cf270a066c06784e3094e2d349c2946f031a061c07884e5009e03ec12d8377039a1a4a0bece7d00f503ee07d8187019e13940be8514831b1434a6b866105f901ee833927f21f649cc2d7807a81e303c40c3c24d0cb25324268815482fb1cac3aa8abe81e303c407d817d06c21b5c5198c0906ea0a820bec0f1009e139424381070852138c0be8154830b0dfc0f9417d809e1394243812712be116c1f8858d09a1045602784e5090e041c9c284e30b020f6c53a895f08421e72083c42909c6054c1ee895f0b02116c19d83f081e3013c06784e5090e112c06281c50852138c253850b123a072c0788155299208040c8851506a2550a078c36306c2136c5e88496819f002c067836101e2097c17a949b05ed03c627280e199c2033c005836103261b3c36a836103be117c5468375074e28cc17a82f7057e00942c983e8819f) (q (ReplayFast.packedGroup 6 0x1954271945904e6098c37d82bf0565023e027862512960072027c21b09ca138c05d80c112ca013c0ee814f049e023c7238247019e00646ad818113f503de0de80c5017500764af821b003a51d416481bd017713942718031018201164b2824e803b086c0db895f01f203dc353801d027220b402281b506460ec413593ef270e06f405d41b581ee03e410d895f0d4e00740228139036e0a6427181dd0062030410e82a1049d03de16c811701f2332c4af82d9003603dc16a821b036e4b0410c81b504de0a2c1d881910472033c2da41b5858a1dcc1d88c7a81ef06d4135930307c609c407b838885b3257c665821b01f20b6413593ef270e0b140de877b01772d34018896501750b6610d81b705320b5617a82f7003e364a10ed06101e9086e10d87791b8618fca6e8619043a1b641b084e509c6295453e8df314dd092e08b81450409087607c8dc30ef218fc30a821d0c82086c3bc863f0c32370c22e93ab09c6295453e8a6f0ae62a0210ece65004a3cb210dc21b06c208cc5bf8dc327ca2c2210dcb7f1b8608720d0c035049600f209ac21b031902be1dd80af0341011600d8941004a04d201cc039008a15520fcc1f9176d0b1eb0f9586857f109428f404f809e127215dc42505e10ae6027854e856f013c2bb42b1884a0c6a155c42512c10136212804c8553013c4e142a7809e12e2151c04f2b7d041621281048543013c1c74263809e098a14ec04f07cd03ce02780f28537013c3ec4291809e231a13cc4251215008e212802284e310945d24261884a191212bc04f0d71093602791088487109430f4239884a33b211bc42518cd08d602785168463013c7924065809e0192117c04f0485089e0278566840f013c8544205809e215a0ffc04f1a1d07ee0278ca083f3013c77441f7884a2a42048c04f012107be0278c1683d7013ca1041e9809e57d20f3c04f2bc1077e02782f283af013c9b741d3884a25220e8c04f136900be212802e839b013c4c941cb809e267a0e4c04f1341071602789aa8373013c4e241ad809e26120d2c04f135d066602789c88327013c4f1418d809e274a0c3c04f130d05f6027898c82e3013c4d9416d809e27320b5c04f13a1050e02789d4825f013c4eb412d809e273a093cd2d061a03c2092d0b9064a472208ad1db0c624772013c89f0ae2009a07fc4350bde11d421340fd882e10fa029d45904a500d678d803d0c6600842cf80531e1a3a7c08a842f08523c5c78885e50f56221444588170f42221c78a84b3016e3a6401a94fe80a73b3401080ff07aa3a7c01e811501fa1f243e5881305a221fc0928f170856159478d80531e21049674f88f317b612ec78e80b712aa3c5208dc1d3007904561598641007a074c78d41078c822a1a07fc03d047e3b3207ec5a519d20d2c74f40fb8b661a3a078c2e1230e46041ff8ef080f304a403c850081cf19cca1340ad9896069c232403d9f82489caa290d3007a4884056920301a60acc07c842b044a484461387cb0aca014a01ec0e7016e00f40a591b481cf489c7e0954505660b1a056c0d3085248447e080ad1e32489c3e790d280a716a4414888d00a500f67e0922701e2480c07380b701a6434caa28319265248842b2842b007a4842078d22701a610bc91080d3015a0d547e084292422434c70d814081cf125c0a495c281a719046c79219009e3f0406989d280f7190423b800b2822069409e825305660ab4032831b00f60ec2040c097055901ae07f8a708087190423b806d04a5002e0358f89000f4fc4003800b00d637fc03c807d2822069404089590042077408b8c3b18a650dc675819907160e941ac861f0a4214e4021407980d6001c04081290d0614cc320406b8016001c03e9411034a02044ac802103ba045c9f8806b0332072461d861f0a7214b2035c0071cbe01f4a0881a50102256403c8a708087504462995a919d60d640ed8f730c7a5202005c641000e01f4a0881a5010225640ee811708ee08040f9802102ee187c2a1800b1f1201b43418e790d1a29644b784cf16262cec56c8e8700d6127c0fb831101de010a005c00700fa045ca0881a50102187c2a1853912b207740cc847729ba29c40058079855a01aea0889108017001c03e9411034a02044ac8a7127e20ebc4e08c9104be019403c86631451001e00381dd022e504401082b700d6039c17a812928220adc03580f100164fc42a4891309ce08e43c940f183ba1de412f82bb13da04a4492406b801601aca08802b0ef20adc54981dd034a25c405192db19b2532460c8e3b086901ae003827b27e62cb4117400b800e4fc4005806b05aa09ea035c11703ba001c010806b01cf3a1c0a1406b8016504415b93f126120bd409485490c8211dc09784e68017039ca0882b70ef24b6c12f8a93022e04543d4806b031e370c13c8a70800f045c0bb94110c52008454982b701e203ec2a1853901fa041c3bc825f1f12002c794842b022a1ea40038cb3113e1f9c16d9122822b0adc14c895f13d9041e09e9411056e077408b93f10d1a139c14c86630b320be408c858d0cba266207ed4110a8603c409e82b7022e4fc430c8477166201242188107064603f40ca83a5018a56ea083d31b0d1903f630c8323053206544f69309089e1d1c3bc8a2881f719040789411056e2a4c08b820108ee03e40ee811728220694743874d12e2) (ReplayFast.packedGroup 6 0x6e2045cb45014a2d1a011c3630d1a054c09f800506be0d5404885130716065401192510ab621b443588a71132022c5de8bc126a61b7c29c8bb2811705bc4b68b68804700a401181df0116031415489651f35024600282b30045019e1b28007000a0d54014802309ea06dc14b824d03f208cc2ed866f067e1b1417188ad011e21c4ae28cf50271001e002835500522a1c00e8a89090200ac0db8a8503de119c0e685df1159001602f8067074a001c01480210122150c3468153022e05dc3208477085e139c0028d2d1102202407880ed0cfe3562002c00700be063c0a9864108ee00a421780910a861a341c58513022e0d540ee800500da33c411982550c821174544838d14be2d8c55095c5153502963368b3a81230d8c10d405f8566000a003c007022e067a003c05f01220d8c1d5868d0052017c048835f000e045c48e89ef0ade07740cd816305ea0d8c05183ab04aa406cacd8ae9167615147b98b468123045c0ee805f0336058c051891d075600a40a980910c36370c3208365292e4b5c641868d014a297c842959a814b1264574823c80bf099c003c11703ba31e2001c0f900060d7c1b18023087a019c003805f051e067c07c81a3286e00841c98035016e00f41ff80a52412406c12a40a59412281c50584ff0799017e001814b0042000c1aa80f906c6008c21e81a3286e144c052839315ca019c003803501e6017c0668d0b06d23f1202fc1c500be293c0e540a583ba144c033800301f2008c320845d034650dc1b1843d06be0d5401093b706b62b945608ad12b8a2b8a033c00302a6019c00180f90046190423b81a3286e0ed4133816703ba045c1c5845d06c610f41aa802103362b643468513085e220457282e716c6071402f95c50395019e07c80030046068ca1b836300420da2011c0f90006001c0108503005228241b185890b8a052c27080c103d604341e78d2d0106137a003c153000703e4085800304a6084c4d681a3000e00ac3b981f10e9e008c1c580b50e4a09dc1c140238006068c07c82530216084c00381f10e9e08441a294e50b12008457084e5050e029401192a9049e019c056402385422594011841f0e590296a1d82a11b1d001e00181a329ca16240108ae1137a137c0038a0907264a6c01e863309ca13f4385867703d5001e00180f9137a0b0a001c02115c6000c01080f902162c9461d93b90eca336c05280070a02096408e8203159e1a74a5e87f311460da436140a58006008407c810b164a30ec66d8393076a029402185291db1029612d80f88007042c0108ae1023600ac0798003014a046c282858900560084570810b01f21ddc0f5867504a61754107803d18760fac8fd81450735029608d85050b1200ac0108ae1021603e41d686f1014a1ddc0f5839b0cea094c2ea820f187647ec0a2c4e10d65029608d8021005603cc570810b000713f401080030a0a02949c88422814b03e401082530baa083c61d80a4823716240108ae1028a141408d80290ce2175401e411b828a137c282866f09fa046c08b868d0645046e26f8021141219c4079811b0af905166da84fd09be06b40108ae107160a1c28287710ab621b4453866f0baa051439a90d4835b144c07c80210a4a06c450441458ce64a2a085c145034603e401085c529ca190421e90ed08ba13f40858117000e01e49b8938504b20474101819b0a264a2c43687f7035a52f4567410b8b8a068ca1b852b004203e40d185c529ca50dc50483b500fe18fc814832308a2042a0a2c1a3004205140ee85c5141250dc81483b5072602dc0868ff0840b083c2ea86c727860d54038825082bf089c235815e837b0f448d141b98262081c33781d6836b129c58641ada09a30ea0bec359229a34b407883b30606353a0b9c2990671025e04b8a7082bf11b40be415184d23d3418e8ffc8037006c1e48622823303e424280bb892e0246189838b003a03e408c809100560e9405d82d3052206e40a1866f0dc20d740b485db0be61b1492789008273144c05182348177024401584f502320e2c00e8e49053a0694106829106ba157c58b409189ea04641c5801d01f202441698139074e28441068b1102ba02ec9d08b168273046404882d31422046404882d3003a2c8408c835d01220b4c27a82910cde1d9c3e8829d059e138458a822f00ee118c2ed83e1081652c2048c1a501f2024409c83a7025d04e600e84f5028604e41c583b1037205742f993a101774f8c14e4091803a050c09c80bb0ece19bc08c835d077613d4048869b296222b4451885110661f4414e82cf0efa066430981b30316117436f93e10a6204b205dc11902720d7427080ba82730ae40d64119839a04644fd802b151603e41d28a770dc200745448029053a0e2c3de85f2823313d40bb85f3021a046416793e30be6007454583cf03ca006c10241198be6043400e8a890cea13d41c5829d0ede4e84291938f02be05744368a771506211c261848902e6190205dc7d10539007610d801d09e9023e0db827f072229dc16f81b8803b023c00e86d5043606dc1b0813f09c603dc0a880c102324c52047c01d043602ec4fd81b7029600740a9808f0436138c07a80c10f2d02ee00e81530176023c767821b01ea052c25f841481771b5457b408f803a086c027c1510061007600e821b01f2013ca3a938704de09ac272808f0e9e)))) (q (q (ReplayFast.packedGroup 6 0x7cc0248433027a033c03c808505d2430425b852f173e139c68384dd00860702042c325010a475c4948fb0810b0cf444a40798032115485f40759a4e07ca039c32503e5015601f805123ce47e4a648085029201544a283fb23a1015686381f3064a01041128c350f921eb402a91d11256044c8f7405587f647e2028c03f0292080201fcf091d962c2474e80511e0600fc77e80731e02050402a407380a23c0c01f84291df901562178f0480a311747848f070c620142026c4bd0099014612d8b09020d00fe78483d5007e0f540078f070466096402a403f9d3a3b2c2fa8efd007e3c1c5848ccd0f82205c3ff89dd18d201b465f8f00805b0c04078401380a207440098b4305be297c2728b4509c200b2028c01300a100b60e8802d0162004c5a18b3d274620bc453881b08d210e40458205026100b6016801309ca0142016cb3900260144016801316862d142ea85890262515c0518475076223bc069402d80520272009d3f1005a0274295864108ee2ce40e88013019a01e2009c1d1168200b45a3876b03f6190423b8b390162027450a8021158250a4435932510d220ac491891f0a4a08c43978d4d031201cc03a815902b612140098b070eba20a4354934507fe3fba016c02d03a1027604e8071013d027604e8050813f008c5a080bf03f6045c0ee823102aa04ac2b180b7014e21a412f851309350276320847700f22ce2028cb43168202fc0fd8231123e248c0e88021036e16240988563013e21b4434886f019a032c40d88a70ffa20ac42a805107be1f4c6c6825d04d62ce4599839f28ea02bc1db8b2f040628540ae81d903522d1c0068b450baa1a7420489510d8216b419a83710e6e1b943738fef0b824c12028c09f00e2030459e812b00a22854011850080a307442c48131013e07ec066809d28ae014204ec1d1168204c404f80bf03f608c42b1886910aa033404e805192ca014204ec09d168103060e88b41036e1624098809f017e07ec118856310d221540658b4319ee2ce41cf9457015e528c59783b9142a098c0919495167d027e0988589168202fc0fd82310ac601e44348b3910aa515c9c3825d013e2854057c02b036e04c42c494750422515c06284ef004607dc13983f104c62ba4a5d409f96662d0c0fd8231168207440848b47001a2d1473583df013b528c3968263081e2cfc28c84f680f32d0405f81fb0462158c434882b10da206c0e8843900f22d0c4b283311b1a103c276843107aa10342ea84e3168901e65a080bf03a207ec118856310da213c016809d142a008c0ee8079022e002c0aa8b2f02564ff459e402da86e003430d802c813b07440fd8b41017e08c42b1886f0f4a02c406b817700422b045a385250182248c0e88b4103f6247c5a3809d013e05dc21c8021158221ac44c886910aa20ac43a80bf046205e40bf8485160e2a5c20886a9015e2cf41ef83e5023a03aca6e84e309ba004c5a28b3b091220a4388811f268903062428b41017e07ec118856310d220ac4368847160e10443548b3d07be537409584e309ba2d1459d84890cda130a05fc1d10ede1dac5a28b47001b1394022800d09c62e9c00e836301fa06440ef8ac301822d9c15094a3017d003623680ed00560a9c070804501e6148c2ae886b264a4c84080800d000503ce00e80ed00560a9c070819d00062e7c08580f31735042e55c886b264a21a43fe80d9074e0e2c080872727d5040606c838b008a1dcc5b9949908f62dda079c0451b2103b601582a701b201143b9802114120e9c0768187143211b42718a1f144234fc23d8a2281db00ac51240e1803a0114070836303210386076819d0056036438c8a8d09b61a94129813128b20a84070824e81db01141b1895e81b300741b187b3008b0114055ccc30039011606c94c9008a252c05585dd08ee3f3404c8434815701143658aa901550116343868503a60404a64804481b3033c342868701b204040e9804589ca290402240d98e2a252a05fcb91176e50140b540b783ba00a436e40b5826e0d22059c39701b102b609e82b0810f1d1404340a587560a4a051c53d017d024600e8296810b02147ab402d805a02ea045c29f03a1021e3a8832880df0c942494067822e090a026c5ab26020b349eb404b94360a8c54e4023805600140148023010e0134346804b08ba259421480a300ce01bc5a28b430baa2ba4045928e80df045c0ee819b033e0d7c1ba8167075e0a0c112868d02a600140bb806f28ea1cb44a68a791bc2396406e8633173e0e6481d87e8809700140a98023010e1a34014877f03ba045c0cf819b02ce0ebc0488339070a045c0ee819b02ca059c21980a3123a44641a0844d0095024608b81dd0046066c0cf80870d1a054c002806706be0dd488c8b45168e2d0c2ea927b25021c0c941406f856e07a4103883703ad01360488023027e001401481dd022e10dc4b2819f0336247421a816702ca110420f83af009a01bc8ae40918046021c033845d086d008e011808786c60072011cd0b02a602440118c150122342c0a980050052045c04340238122342c0a980050052045c04380a507aa02440118275000d02960148091000a342c0a98385014a10b422b83c502c1021e045808717823dcc14d83f9032502960148005070a04fc02f8195018a13d2048c45d00ce00a4002896508ba04fc01180910166) (q (ReplayFast.packedGroup 6 0x5c3bb86fd02a61394270814b28b2028c0418021005a08941af80391ab202846828d2d0082034444085e709a6030436d402d802e006404184e128b2052c0a980290086032c3cb802e803313943bb801700321c8c47d80a3010610d455b8507012a28ca00cd4d108ea1ddc00b84e103ca052ca68866702a60d5422e8233003204dc2698695209a2a24077876d0d8622b4428883314fa183c0d98a808033069c0a9875704aa1bca00bd4d10eee006427284e1010600b423a80170e2e0994129823304f629fc3ff81491212030a00bd4d1003211d4041877709c21c8c6c388fb086a2adc28386ad002e009404a8a730596043c058402da72e23240d3938a803f01140c84019a9a2012c00f8191010611d404382130052015c1258018803f020c0258a170eee1c5c37b801f00c208440f28b96803f1ddc025802d0e2e1bdc1118045142e007c11281e509c2516403782c10a7600841f987ff00e200fa00fc7770e2e1bdc02281a7005a534402a801f04460d6423a806d03ca138403782c10eb2437c506801280ab1ddc38b86f7008a069c025802d29a20154111835908ea01b40f284e12a760ecc07580f50d66175409e82ab0ea62d1401080812add0156034806129a215b40aa404b805a1ddc014804b0e2e1bdc52d86472b2e4c0c02a404b805a1ddc39186f111f64e2c95a8083015e09ec02587fe815f53443bb8029276215b40ba402d825200b2043c7770b6a08da016c02d069e069c3bb8723010e1ddc39186eb0dda07940aa804b042e020c2da404b91f653443bb8387125e03fa016d4d100521a9c1a386b10096020ca2c84750196042c021802f021a00b4047c5db011d00b601687ff02924002016c35d005a39cc0a4905c8097285c3ab86b1041e0854089938b0b66035c1a381e5018e012c50680ae809753443bb80b121be11d4025402d805a356206bc20f0052285c0f980b1015e043406b4113a7161a9c355868e821f1c8c6bb82dc82170244055820f0b29041e804831d221d03962eb80e48207106482b406f8e3a134a020c703008201bc2bd80d082030cc4307840f0a22062a047cec901dd0016002808e81ef001407b404f800a013a07ec005037103d6002817c8063001401840f3800a0ada078c005173d03be0028a8681db001409a40eb800a4532074c005021d038600282a081bb001413140d7800a095a069c00503f1033e00289be819b00140df40cb800a03d2048c0050121032600285c4818300142f840bf800a3c8205bc00503d102c60028380815f001409840ad800a079a055c00503ad029e002938c813f001458f409d800a2e4a04cc0050319022e0028a26810b00145de407b800a2ec203cc00502e101d60028a1280cf00145d44065800a2efa026c00512c9010e00281b6805f27ec0028a2705be061a00cc00504ae0e040eb8a0f0261002e1ab8472800b0014017800b0175003e134821f2221002e9dc805f0016003c3ba83b5090a0132007c0430032065c05b400b801e017c017800b121201840328775076a0ec41248229253e3cc2032c05f001e00bc4848b9527720c2a007c641000a01d4007842f005e019400c806680eb00bc005806700c9001601780f9000a00bc033c2210175019601780f880c7101401e40198016006202ec9f91b2a0c9a02ac1e502a9013601780ba808700bc00e403f80020b44689400b82a6002a017c02f19b600fc021800b090a000a021c25b007f000c0178cdb000a1212017c02f0156190423b803f000600bc21f800504aa0acc15683b100ca0de4519403f84b600be001802f055a0acca1b864100f6001409d814d157a0ec41558379072a11dc151402f807e0ab415986150c32537401793f306e607843d48cd91a2d00fe15682b30c321d249c187c3005f04ec03e814d2c5a07fc1bc81d480330014053400982d22842000c001007e471485c823f238e18cc0048641150e094c0108975049e05244a6805303e6131cad587c525e61f0441d81f3238203bc8e38633217200846b38605186e15ec37e86b5092a1a345894009a38a471c31990b9047e00844ba814903e656ac3e292f3256218141be91bd0dfa451421580991f52470c0048a8704a6006423a856d0d5a019409e8a37055500662158965088a107414a89ef0add00260c093f10016282403d83be800300fc02a80510012017401790bf085a00040f9827523c61c0c037857b04160062017c05d005e43142168fb523e6010c0a481f280871c0c192804c805f01740178945125e18c41fd80c9085a44741168084805f18c404c94c9009208941fd842d010a018c0a4892b00f2019c01781f300ea03a413e8c590086057c0c090c2810b03247d591cd054a30ba03cd4c9029224ac03a852e80bb532402491fb23d20fec21691d31f7247dc0e081491256010c0d881f323e20604144852f02bd002600494c92192477c8f48fb90bca47ec31882a510860f5c112894523a500260a481f300f2002413a91e5217e475447b8c3480130f742c2892b02925324024800900ba19041c28241020605ca02ed3e109c21d144ad4009925603240a481f3064a02140048225186a1f1497994c901ba033c02e86811ee60cf430240858c6204544948fb480bb0f742c2892b2992037402480ad04824da479d8f8d09c20dac301400987ba161448488a1029e017400440798292) (ReplayFast.packedGroup 6 0x8c00080130056004412a8ca31c9d00d60008111038e018c01a402b8002096c05d40118046004401582090cb220740d38da7143900ae0088659034e000412d84d10a020462008c021002200ec00980430056328c036833f018a0dd4519402b80860004023840500960b44015832500b9012e5a48b0e808f0004708804705a201741168d791d5d011e5a48b60807f005c50e40118076004c01f81030086101c0908001008e095419f806d06ea0042023c0690121010e00080b8807f000475b83251e5500ee0008013083609a40f98325024a10148fd400180be008c000402789d601146404025864a1422006c2c7064a5602000c153001a004c03883d500025324134400d82a6008c0128013004e010c01f86330026009c2d582990042003401d81fd0f8a4bcc01086050dfa1a32021c043004b008c02381a7006e1a2c0018f2d2c4e0ab401289091ac6555414040378cb2207426881a7143a26f412f81dd055a358c321869100aa00da023c02100260034038896f04d2003c0f9800100060c94ad587c91026589c7dc930916ca4d42021c00d0d6a008400980270b5600ec0fe8c37007f2814800402f85fa132462e402da70e1f4c030400d844a0012004cb17005a003400b8b23013e15640178b210fe200fc58c8921115a229440f88491132002429392fb0166130c58d80f309123e5201fc4e1001900be272800c805b2c5c006855900120434009400d963a00345908043071600bc01683ab1422004c1d380f32a962c5a006c1a5007e0034591403f963a00bc02186fd007e0e945088013008e2c7404f8771034a11c401780430dfa00fc1d28a110a4a0e2c41a81af02ae073c58d942910d62264436884710d2004c58b89010e6a28ac244888302022c52023c10d162d010e159802e807f2c8c079803f00f2004c58b846b15ad00fe04f8b170a424cf4435889901e61b840099613120100b659181a5005a2c82017c021157500b604f8ab910da229c2ea8471005a1dac37e80fd01761b04362869d0d360d5405b80ad25ea04cc00981b10586045c28080db268e198c058804b0a9500b601695f900e900b6009839d0a4a076c055809f08e24cf4acf80e710da21a431686330e6a1cec45381e280574024809822b1d8100a615a9520804701fc002401984d20612002c01d003200140698023003200a423880ec8053008c009800501220d7406782df19ea21b4a5f80f08047050c00c816b00420724067800500260d74014814300260d7404c8023022e1d34097868d01c900a60c38e27019500660028017005e00640148077025e0f4c0c384e50286004c021835d021a03940a583ce8033007400c84e102a600b401583d500522424067802f000a00fc2708565049e5164119403f807e3a5ca9d83b2807f287c142910c805b006400280470885006600c800502962c2200cc0cf002e00ac1ea80cb0d1a0062015c005005605240a984e50002033c016823b21c100b6a64802c805700bc00b80050bb200fc7a785310aca14fc13a846108de04bc0cc83d3025a139427087690dbe050c0b6802b18b619b434d860b038500fe002802f002e07bc2ec84e5002e3d4c381868d1ea900be017807b1b6e02742988099000a01dc00b80650052139404580cf09c2019c07883e10a4e497c73c8f4e805f03c400e801700ca146c2748085019e1d9c33684e100ce029ca6f869b035500ae3b4816d025a050c0c3869b0056175c3368c408057122c425885503da13cc1ef840f08a5001604886b5039a03bc067846f000a2a2c00b8a8505ae33d452a886d10d2008445387fd149600bc540802b13f600fc69a816f0e6a0d5413d92f505ca016401e82bd074e29da02cc38b226a07d201fc013012219d453f402f81de024435a80cf000a2a2c00b8a85039a0084525846f19ea21b445381db01be24841aa8667005e02944fd801301de024435a80cf000a2a2c00b8a85039a0b5c52a8cf714fa1894062846f19ea21b4453892103b6037c263886b264a0c5c18e847d05922a0ca2c80dd294500be0a4802d80de004a002c005005e2a04077802d0bfe292c04886b5019e1db40e6802913f629fc336852729be22b44528851103e226426580b305ae2a0c53b8a550a6200fa017c4e1000900b60e680ef08de024435a80cf0eda4a0423a8a7d0c1e18ec4488897109e20cc0d984e11501001654280ef01221ad406781cd03b61bf423780e910da229c3b68005028e1cf403986c0800b2a1407780910d6a033c0e682d714aa0084525802d13f6016453b86e1000a0e2c3de8a7e800b001401e402d950a03bc04886b5019e073416b8a550042292c0ed86fd08de03a44358899264a21a44818525005a29dc1359387055e29f4026838b0af2457c00987dd293229fa016c5250bfa00b4044802f03b101ce3378012802b0054685406f84d2041a034c6b5011d0186026824e80ab024c04b4015802e1c74a0f85b309d60984266801507da038c514404b80e20f54a648001085e312a007c00f218e01cc8fe4043802e1362020c299002500fe1358e02805f1a6434b88cc805b1ff43b88c1b0dc251b438781bb072e042433593530c9a035200ccec11e4e12fc7aa40178a7a006400b94d1010616c415786ad0869006600b80d929a21ddc395872926f650d489782790b66032423a9547259e02f47e640178032))) (q (ReplayFast.packedGroup 5 0xacc000800d04aa00d4634843504120022006c1530003004c15682b304b601c40008051085e0a34007804100de2bc4319804f01e100061598253000e00049a3843518d200fc00c800d074e1a32006c013000e0ab4014804d1ac6005407540018026094c0038357055a096c2da80412c4e003401f800100de05440bd8010801b01542e5806d089201ac4f682f500c2005a003c01d06c6001a004c0230566095401d91192b36396453c803d1bc231a40198044800f096c0a4800700ae016c12d825300721394271814f027a014c018824f0012018c02e805f009600340178535003e041415940078566096c013802b0b020f7401586a304b601f41298025016a16342c085e9002601fc003869117f5009e12d8027029e00c2013d3ab000f096c03f84e3004e00dc003401187ee004200ac0590c660c0c00a4009805a0022031c0f70011016e02d8008800300041904061856a0aea02fc0e10011017606e800880b3000484f404f80021fa2026d5550011012e7ea8008808f1324004404580023f3a021c2b51cc900fe0008d12807b000448d40399586002201ac0011ab100ae15a9608804f0ad40584025856a0cb2010c001199100660009530802f51740044015800242c2008c0011ffd00361358008800f00040da804080030014000825b00260034008800702960c1a008c0230042004c00680070002095400890eb0032005c20187cf0152005463487ec8043008c009800d000e3964000801b8016095200cc00720f9005e0038b2a80171b54685800b0069003602f82250002095400680130046005c104801300320c340118001002a09141954019804200040118039199a1f2440985a50026001c00d80191d623bd425d83d8803700840008023007233343e487a10026001c20281bd06860d4c80e4017800e00044c1400d8046004c112801b0daa342c1048027006a005c38e89b90ca600344c4401b8042000494a8ccd0f8a4bcc003802514f2026c319830f1eb6060c33786048033001c000854c802b001c00081268023001c00095a2801b082436a8015145202fc0668432800f00f424b80110086004c01e8011000e03e405d82ad2c4e09b400c801b2905001e009803d00220004011802b067e126407780bb001a51d40268007007d00f601e805e8087196401a403d8002096c12a800300770cfc1ba808d08760ab201acc23008a03ea015c04f06c90066000841b04d200640f98e7d064a101c8fd4011800a0044015803500023b746b19135000500d60088013006a008c0008111034200f46c2863301dd00d6015801100023b7412a8211006a520c580837a806b00d4009402b8176) (q (ReplayFast.packedGroup 2 0x140118001000e0acc00494c90035002600380130012054c0034001800e00040a98020800f096c00394c904b6001c02482ad04a6010402a814f008e2984021400784a6001c1ab82b30002093c218843700a6172cab9934709ae13540208195151a2872000c00f00260acc000800d04aa002c004400f8026) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35129 : (runProg 6 (evenMask 217) (s35129,get4 s35129 0) p35129).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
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
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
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
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [18, 39] [30] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h36 h70 h76 h82 h88 h90 h96 h100 h102 h106 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35129 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,(R Z7045 u82 82),(R u1 Z4 1)⟩,⟨Z889,Z5068,Z7690,Z889⟩,⟨(R u36 Z1830 36),Z5864,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2774 u38 38),(R Z6563 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u76 Z181 76),Z3794,(R Z7172 u118 118),(R u76 Z181 76)⟩,⟨Z1075,(R (R Z5262 u32 32) u96 96),(R (R Z7830 u116 116) u118 118),Z1075⟩,⟨(R u102 Z2071 102),(R Z6044 u70 70),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2990,(R Z6695 u118 118),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4210 u32 32) u96 96),(R Z7277 u82 82),(R u65 Z450 65)⟩,⟨Z1290,Z5415,Z1290,Z1290⟩,⟨Z2330,(R Z6164 u118 118),Z2330,Z2330⟩,⟨Z3188,Z6821,Z3188,Z3188⟩⟩,⟨⟨Z689,Z4710,Z7588,Z689⟩,⟨Z1494,Z5681,Z1494,Z1494⟩,⟨(R u113 Z2525 113),(R Z6338 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3317,(R (R (R Z6914 u70 70) u82 82) u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3661,Z7100,(R u65 Z26 65)⟩,⟨Z967,(R (R Z5142 u32 32) u96 96),(R Z7727 u116 116),Z967⟩,⟨(R u102 Z1901 102),Z5931,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2849 127),(R Z6592 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z261,Z3854,(R (R Z7200 u82 82) u118 118),Z261⟩,⟨Z1093,(R Z5297 u106 106),Z1093,Z1093⟩,⟨Z2128,(R Z6072 u70 70),Z2128,Z2128⟩,⟨(R u127 Z3045 127),(R Z6721 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z529 15),(R (R (R Z4378 u32 32) u90 90) u96 96),Z7337,(R u15 Z529 15)⟩,⟨Z1306,(R (R Z5462 u32 32) u96 96),Z1306,Z1306⟩,⟨Z2360,(R Z6200 u82 82),Z2360,Z2360⟩,⟨Z3222,Z6841,Z3222,Z3222⟩⟩,⟨⟨(R Z723 u70 70),(R (R Z4788 u32 32) u96 96),Z7617,(R Z723 u70 70)⟩,⟨Z1525,(R (R (R Z5736 u32 32) u96 96) u106 106),Z1525,Z1525⟩,⟨(R u49 Z2543 49),(R Z6438 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3378,(R (R Z6968 u70 70) u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3704,Z7120,(R u1 Z43 1)⟩,⟨Z984,Z5186,Z7758,Z984⟩,⟨Z2004,Z5994,Z2004,Z2004⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z6620 u116 116),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u79 Z343 79),Z3880,(R Z7232 u82 82),(R u79 Z343 79)⟩,⟨Z1174,(R (R (R Z5329 u32 32) u90 90) u96 96),Z1174,Z1174⟩,⟨(R Z2157 u44 44),(R Z6099 u70 70),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3092 u44 44),(R Z6745 u116 116),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4486 u106 106),(R Z7396 u116 116),(R u76 Z602 76)⟩,⟨Z1370,(R (R (R Z5538 u32 32) u90 90) u96 96),Z1370,Z1370⟩,⟨Z2390,(R (R Z6226 u82 82) u118 118),Z2390,Z2390⟩,⟨(R u63 Z3244 63),Z6865,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4827 u32 32) u96 96),Z7646,(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5752 u32 32) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2619,(R Z6482 u116 116),Z2619,Z2619⟩,⟨Z3488,(R (R Z6989 u70 70) u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3746,(R Z7149 u116 116),(R u65 Z117 65)⟩,⟨Z1037,(R Z5227 u90 90),Z7793,Z1037⟩,⟨(R u36 Z2036 36),(R Z6020 u116 116),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2956 113),(R Z6647 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4030,(R (R Z7254 u82 82) u116 116),(R (R Z402 u70 70) u88 88)⟩,⟨(R (R u24 Z1204 24) u32 32),(R (R Z5370 u32 32) u96 96),(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6132,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u63 Z3128 63),(R Z6777 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4549 u32 32) u96 96),(R Z7472 u118 118),(R u15 Z634 15)⟩,⟨(R u76 Z1430 76),(R (R Z5600 u32 32) u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2478,Z6266,Z2478,Z2478⟩,⟨(R u127 Z3262 127),(R Z6891 u70 70),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4886 u106 106),Z7667,(R u79 Z788 79)⟩,⟨(R u36 Z1770 36),(R Z5839 u106 106),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2701 49),Z6534,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3536,(R (R Z7020 u70 70) u118 118),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3613,(R (R Z7050 u82 82) u116 116),(R u1 Z8 1)⟩,⟨Z939,(R (R Z5077 u32 32) u96 96),Z7701,Z939⟩,⟨(R (R u36 Z1839 36) u44 44),Z5869,(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨(R Z2779 u38 38),Z6568,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u1 Z195 1),Z3814,(R Z7178 u82 82),(R u1 Z195 1)⟩,⟨(R u24 Z1079 24),(R (R Z5266 u32 32) u96 96),Z7839,(R u24 Z1079 24)⟩,⟨Z2083,(R Z6054 u70 70),Z2083,Z2083⟩,⟨(R Z3012 u106 106),(R (R Z6702 u116 116) u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z465,Z4246,(R (R Z7288 u82 82) u118 118),Z465⟩,⟨Z1294,(R (R Z5424 u90 90) u106 106),Z1294,Z1294⟩,⟨Z2342,(R Z6172 u82 82),Z2342,Z2342⟩,⟨Z3197,(R Z6827 u118 118),Z3197,Z3197⟩⟩,⟨⟨Z695,(R Z4761 u106 106),Z7596,Z695⟩,⟨Z1499,Z5699,Z1499,Z1499⟩,⟨(R u113 Z2529 113),Z6402,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3322,(R (R Z6929 u70 70) u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3670,Z7107,(R u65 Z30 65)⟩,⟨Z972,(R (R Z5146 u32 32) u96 96),(R Z7731 u116 116),Z972⟩,⟨(R u102 Z1951 102),(R Z5955 u70 70),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2859,Z6599,Z2859,Z2859⟩⟩,⟨⟨(R Z273 u38 38),Z3861,(R Z7218 u82 82),(R Z273 u38 38)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),Z5302,(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨(R Z2134 u106 106),(R Z6079 u70 70),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3056 127),(R (R Z6728 u70 70) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4406 u90 90),(R Z7350 u116 116),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1311,(R Z5490 u106 106),Z1311,Z1311⟩,⟨(R Z2369 u38 38),(R Z6206 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R Z3227 u118 118),(R Z6846 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z730 15),Z4796,(R Z7632 u118 118),(R u15 Z730 15)⟩,⟨Z1536,(R (R Z5740 u32 32) u96 96),Z1536,Z1536⟩,⟨(R u49 Z2547 49),Z6445,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3415,(R Z6972 u70 70),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3713,(R Z7125 u116 116),(R u65 Z65 65)⟩,⟨(R u24 Z988 24),(R Z5194 u90 90),(R Z7767 u116 116),(R u24 Z988 24)⟩,⟨Z2010,Z5999,Z2010,Z2010⟩,⟨Z2912,Z6626,Z2912,Z2912⟩⟩,⟨⟨Z353,Z3884,(R Z7237 u82 82),Z353⟩,⟨(R Z1180 u88 88),(R Z5336 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2210 u44 44),(R Z6104 u82 82),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3097 u44 44),(R Z6751 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4510,Z7427,(R u108 (R u76 Z606 76) 108)⟩,⟨Z1383,(R (R Z5559 u90 90) u106 106),Z1383,Z1383⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6232 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3250 127),Z6870,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4851 u32 32) u96 96),Z7651,(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5820 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),Z6492,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3495,(R Z6994 u70 70),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,(R Z7155 u116 116),(R u65 Z128 65)⟩,⟨Z1048,(R Z5231 u90 90),(R Z7800 u116 116),Z1048⟩,⟨Z2040,Z6026,Z2040,Z2040⟩,⟨Z2969,Z6659,Z2969,Z2969⟩⟩,⟨⟨Z406,Z4138,(R Z7261 u82 82),Z406⟩,⟨Z1256,(R Z5399 u106 106),Z1256,Z1256⟩,⟨Z2295,Z6140,Z2295,Z2295⟩,⟨(R u63 Z3140 63),(R Z6790 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4622 u106 106),(R Z7488 u118 118),(R u79 Z648 79)⟩,⟨Z1452,(R (R Z5605 u32 32) u96 96),Z1452,Z1452⟩,⟨(R u108 Z2493 108),Z6280,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3266 63),(R (R Z6898 u70 70) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4891,Z7672,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1808,(R Z5846 u106 106),Z1808,Z1808⟩,⟨(R u49 Z2712 49),Z6539,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3546,(R (R Z7031 u70 70) u116 116),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3637,Z7057,(R u1 Z15 1)⟩,⟨Z949,(R (R Z5091 u32 32) u96 96),(R Z7709 u116 116),Z949⟩,⟨Z1885,Z5882,Z1885,Z1885⟩,⟨(R u63 Z2815 63),Z6575,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3828,(R (R Z7185 u82 82) u116 116),(R u1 Z213 1)⟩,⟨Z1085,Z5289,(R Z7851 u118 118),Z1085⟩,⟨Z2104,(R Z6062 u70 70),Z2104,Z2104⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6707 u116 116),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4271 u32 32) u96 96),(R (R Z7292 u82 82) u118 118),(R Z481 u12 12)⟩,⟨Z1298,(R (R Z5443 u32 32) u96 96),Z1298,Z1298⟩,⟨Z2347,(R Z6186 u82 82),Z2347,Z2347⟩,⟨Z3202,Z6831,Z3202,Z3202⟩⟩,⟨⟨Z709,Z4772,Z7604,Z709⟩,⟨Z1507,(R (R Z5728 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u113 Z2533 113),Z6412,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3327,(R Z6942 u70 70),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3684,Z7111,Z35⟩,⟨(R u24 Z976 24),Z5169,(R Z7738 u116 116),(R u24 Z976 24)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u118 118),(R Z5962 u82 82),(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118)⟩,⟨Z2871,Z6604,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z309 15),Z3868,(R (R Z7224 u82 82) u116 116),(R u15 Z309 15)⟩,⟨(R (R (R Z1127 u70 70) u82 82) u118 118),Z5308,(R (R (R Z1127 u70 70) u82 82) u118 118),(R (R (R Z1127 u70 70) u82 82) u118 118)⟩,⟨Z2143,(R Z6088 u70 70),Z2143,Z2143⟩,⟨(R u127 Z3063 127),Z6735,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4427 u32 32) u96 96),(R Z7367 u116 116),(R u79 Z555 79)⟩,⟨Z1341,(R (R Z5514 u90 90) u106 106),Z1341,Z1341⟩,⟨(R u102 Z2376 102),(R Z6211 u82 82),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3233 63),Z6852,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4807,Z7636,(R u15 Z734 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5744 u32 32) u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2551 49),Z6454,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3451,(R Z6976 u70 70),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3722,Z7130,(R u1 Z91 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5205,Z7776,(R (R Z1017 u82 82) u88 88)⟩,⟨Z2022,Z6007,Z2022,Z2022⟩,⟨Z2935,Z6632,Z2935,Z2935⟩⟩,⟨⟨(R u24 Z367 24),Z3986,(R Z7244 u82 82),(R u24 Z367 24)⟩,⟨(R u24 Z1186 24),Z5348,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u108 Z2218 108),Z6118,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3109 108),(R Z6755 u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z4532 u32 32) u96 96),Z7443,(R u108 (R u76 Z610 76) 108)⟩,⟨Z1392,(R (R Z5569 u90 90) u106 106),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6248,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3254 127),Z6880,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4855 u32 32) u96 96),(R Z7658 u118 118),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5825,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u36 Z2655 36),Z6505,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3501,(R Z7000 u70 70),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,Z3762,(R Z7160 u116 116),Z141⟩,⟨Z1057,(R Z5240 u106 106),(R Z7817 u118 118),Z1057⟩,⟨Z2050,(R Z6031 u70 70),Z2050,Z2050⟩,⟨Z2979,(R Z6667 u118 118),Z2979,Z2979⟩⟩,⟨⟨(R u1 Z426 1),Z4158,(R Z7265 u82 82),(R u1 Z426 1)⟩,⟨Z1274,Z5404,Z1274,Z1274⟩,⟨Z2313,Z6148,Z2313,Z2313⟩,⟨(R u127 Z3154 127),Z6808,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4638,Z7571,(R u79 Z659 79)⟩,⟨Z1473,Z5643,Z1473,Z1473⟩,⟨(R u49 Z2509 49),Z6292,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3272 63),(R (R Z6902 u70 70) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4899,Z7677,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1815 u100 100),(R Z5850 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2739 113),Z6547,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3569,(R (R Z7035 u70 70) u116 116),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3652,Z7095,(R u65 Z21 65)⟩,⟨Z960,(R (R Z5127 u32 32) u96 96),(R Z7715 u116 116),Z960⟩,⟨(R Z1896 u38 38),Z5903,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2840 127),Z6587,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3837,(R Z7193 u82 82),(R u65 Z238 65)⟩,⟨(R u24 Z1089 24),(R Z5293 u106 106),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2109,(R Z6067 u70 70),Z2109,Z2109⟩,⟨(R u63 Z3023 63),(R Z6713 u70 70),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u76 Z496 76),Z4310,Z7332,(R u76 Z496 76)⟩,⟨Z1302,(R (R Z5458 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2352,(R Z6195 u82 82),Z2352,Z2352⟩,⟨Z3213,(R Z6836 u116 116),Z3213,Z3213⟩⟩,⟨⟨(R Z718 u70 70),Z4780,Z7612,(R Z718 u70 70)⟩,⟨Z1517,(R (R (R Z5732 u32 32) u96 96) u106 106),Z1517,Z1517⟩,⟨(R u113 Z2538 113),Z6419,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3355,(R Z6959 u70 70),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3694,(R Z7116 u118 118),(R u1 Z39 1)⟩,⟨Z980,Z5178,(R Z7752 u118 118),Z980⟩,⟨Z1977,Z5968,Z1977,Z1977⟩,⟨(R u24 Z2878 24),Z6615,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z334 79),Z3876,(R Z7228 u82 82),(R u79 Z334 79)⟩,⟨Z1155,(R Z5313 u90 90),Z1155,Z1155⟩,⟨Z2153,(R (R Z6094 u70 70) u118 118),Z2153,Z2153⟩,⟨Z3080,Z6739,Z3080,Z3080⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4450,(R Z7380 u116 116),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1363,(R (R (R Z5534 u32 32) u90 90) u96 96),Z1363,Z1363⟩,⟨(R u102 Z2383 102),(R Z6220 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3239 63),Z6856,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4821 u90 90),Z7642,(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5748 u32 32) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2596 49),Z6460,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3460,(R Z6981 u70 70),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3739,Z7136,(R u1 Z104 1)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5218,Z7781,(R (R Z1021 u88 88) u116 116)⟩,⟨Z2028,Z6016,Z2028,Z2028⟩,⟨(R u113 Z2947 113),(R Z6642 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z386,(R (R Z4008 u32 32) u96 96),(R Z7248 u82 82),Z386⟩,⟨(R u24 Z1194 24),(R (R (R Z5366 u32 32) u96 96) u106 106),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2230,Z6124,Z2230,Z2230⟩,⟨(R Z3119 u116 116),(R (R Z6762 u82 82) u118 118),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4542 u32 32) u96 96),Z7452,(R u15 Z619 15)⟩,⟨Z1398,(R Z5581 u90 90),Z1398,Z1398⟩,⟨Z2454,Z6256,Z2454,Z2454⟩,⟨(R u127 Z3258 127),(R (R Z6884 u70 70) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4879,Z7663,(R u15 Z762 15)⟩,⟨(R Z1737 u38 38),Z5832,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u36 Z2666 36),(R Z6523 u116 116),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3519,(R Z7009 u70 70),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3769,(R Z7168 u118 118),(R Z162 u12 12)⟩,⟨Z1070,Z5254,Z7822,Z1070⟩,⟨(R u102 Z2060 102),(R (R Z6036 u70 70) u82 82),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2986,(R Z6690 u116 116),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z441 65),Z4173,(R Z7272 u82 82),(R u65 Z441 65)⟩,⟨(R Z1285 u90 90),Z5411,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2326,(R Z6159 u116 116),Z2326,Z2326⟩,⟨(R u127 Z3166 127),Z6817,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z676,Z4674,Z7577,Z676⟩,⟨Z1481,(R (R Z5659 u32 32) u96 96),Z1481,Z1481⟩,⟨(R u49 Z2515 49),Z6314,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3295 127),(R (R Z6907 u70 70) u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z885,Z5061,(R (R Z7685 u116 116) u118 118),Z885⟩,⟨(R u36 Z1822 36),Z5856,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2750 u118 118),(R Z6558 u116 116),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3578,(R Z7041 u82 82),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,(R Z7046 u82 82),(R u1 Z5 1)⟩,⟨Z917,Z5069,(R Z7694 u116 116),Z917⟩,⟨(R u36 Z1831 36),Z5865,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2776 u38 38),(R Z6564 u118 118),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u76 Z184 76),Z3799,(R Z7175 u82 82),(R u76 Z184 76)⟩,⟨Z1076,(R (R Z5263 u32 32) u96 96),(R Z7831 u116 116),Z1076⟩,⟨(R u102 Z2072 102),(R Z6050 u70 70),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2991,(R Z6696 u118 118),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4211 u32 32) u96 96),(R Z7279 u82 82),(R u65 Z452 65)⟩,⟨Z1291,Z5416,Z1291,Z1291⟩,⟨Z2338,Z6167,Z2338,Z2338⟩,⟨Z3194,Z6822,Z3194,Z3194⟩⟩,⟨⟨Z690,Z4718,Z7590,Z690⟩,⟨Z1495,Z5683,Z1495,Z1495⟩,⟨(R u113 Z2526 113),(R Z6340 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3318,(R (R (R Z6915 u70 70) u82 82) u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3665,(R Z7104 u116 116),(R u65 Z27 65)⟩,⟨Z969,(R (R Z5143 u32 32) u96 96),(R Z7728 u118 118),Z969⟩,⟨(R u102 Z1906 102),Z5939,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2850 127),(R Z6594 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z270 u38 38),Z3858,(R Z7215 u82 82),(R Z270 u38 38)⟩,⟨Z1094,Z5299,Z1094,Z1094⟩,⟨(R Z2130 u106 106),(R Z6075 u70 70),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3049 127),(R Z6722 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4379 u32 32) u90 90) u96 96),Z7339,(R u15 Z531 15)⟩,⟨Z1307,(R (R Z5463 u32 32) u96 96),Z1307,Z1307⟩,⟨Z2361,(R Z6202 u82 82),Z2361,Z2361⟩,⟨(R Z3224 u118 118),Z6842,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z726 15),Z4791,(R Z7627 u116 116),(R u15 Z726 15)⟩,⟨(R Z1526 u32 32),(R (R (R Z5737 u32 32) u96 96) u106 106),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u49 Z2544 49),(R Z6439 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3380,(R (R Z6969 u70 70) u118 118),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3706,Z7121,(R u1 Z44 1)⟩,⟨Z985,Z5187,(R Z7763 u116 116),Z985⟩,⟨Z2006,Z5995,Z2006,Z2006⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6622 u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z344 79),Z3881,(R Z7234 u82 82),(R u79 Z344 79)⟩,⟨(R Z1176 u88 88),(R Z5332 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2159 u44 44),(R Z6100 u70 70),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3094 u44 44),Z6747,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u76 Z603 76),Z4490,(R Z7397 u118 118),(R u76 Z603 76)⟩,⟨Z1371,(R (R (R Z5539 u32 32) u90 90) u96 96),Z1371,Z1371⟩,⟨(R u102 Z2394 102),(R (R Z6227 u82 82) u118 118),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3247 63),(R Z6866 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4834,Z7648,(R u79 Z747 79)⟩,⟨Z1659,(R Z5817 u106 106),Z1659,Z1659⟩,⟨(R u113 Z2632 113),(R Z6483 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3489,(R (R Z6990 u70 70) u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3747,Z7151,(R u65 Z118 65)⟩,⟨Z1044,(R (R Z5228 u90 90) u106 106),(R (R Z7794 u116 116) u118 118),Z1044⟩,⟨(R u36 Z2037 36),(R Z6022 u118 118),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2958 113),(R Z6648 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4034,(R (R Z7255 u82 82) u118 118),(R (R Z403 u70 70) u88 88)⟩,⟨(R u24 Z1205 24),(R (R Z5371 u32 32) u96 96),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6135,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u63 Z3136 63),Z6778,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4550 u32 32) u96 96),Z7473,(R u79 Z645 79)⟩,⟨(R u76 Z1440 76),(R (R (R Z5601 u32 32) u96 96) u106 106),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R Z2479 u44 44),Z6270,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3263 127),(R Z6894 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4887 u106 106),Z7669,(R u79 (R u76 Z789 76) 79)⟩,⟨(R u36 Z1771 36),(R Z5840 u106 106),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2705 49),Z6535,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3538,(R Z7021 u70 70),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R (R Z7051 u82 82) u118 118),(R u1 Z9 1)⟩,⟨Z940,Z5083,(R Z7702 u116 116),Z940⟩,⟨(R (R u36 Z1843 36) u44 44),Z5870,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z2806,Z6570,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z200 1),Z3816,(R Z7180 u82 82),(R u1 Z200 1)⟩,⟨(R u24 Z1080 24),(R (R Z5267 u32 32) u96 96),(R Z7841 u116 116),(R u24 Z1080 24)⟩,⟨Z2084,(R Z6055 u70 70),Z2084,Z2084⟩,⟨(R Z3013 u90 90),(R (R Z6703 u116 116) u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z477,Z4262,(R Z7289 u82 82),Z477⟩,⟨Z1295,(R Z5428 u90 90),Z1295,Z1295⟩,⟨Z2343,(R Z6174 u82 82),Z2343,Z2343⟩,⟨Z3198,Z6828,Z3198,Z3198⟩⟩,⟨⟨Z703,Z4764,Z7598,Z703⟩,⟨Z1500,Z5704,Z1500,Z1500⟩,⟨(R u113 Z2530 113),Z6404,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,(R (R Z6930 u70 70) u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3680,Z7108,(R u65 Z31 65)⟩,⟨Z973,(R (R Z5147 u32 32) u96 96),(R Z7732 u118 118),Z973⟩,⟨(R u102 Z1952 102),(R Z5956 u70 70),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2860,Z6600,Z2860,Z2860⟩⟩,⟨⟨Z300,Z3862,(R Z7219 u82 82),Z300⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),Z5303,(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2135,(R Z6080 u70 70),Z2135,Z2135⟩,⟨(R u127 Z3057 127),(R (R Z6729 u70 70) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4422,(R Z7351 u118 118),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1312,(R Z5492 u106 106),Z1312,Z1312⟩,⟨(R Z2370 u38 38),(R Z6207 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R Z3228 u118 118),Z6847,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z731 15),Z4797,Z7633,(R u15 Z731 15)⟩,⟨Z1546,(R (R Z5741 u32 32) u96 96),Z1546,Z1546⟩,⟨(R u49 Z2548 49),Z6447,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3417,(R Z6973 u70 70),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R Z7126 u118 118),(R u65 Z70 65)⟩,⟨(R u24 Z989 24),(R (R Z5197 u32 32) u96 96),(R Z7768 u118 118),(R u24 Z989 24)⟩,⟨Z2013,Z6000,Z2013,Z2013⟩,⟨(R u49 Z2920 49),Z6627,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u24 Z359 24),Z3885,(R Z7238 u82 82),(R u24 Z359 24)⟩,⟨Z1181,(R Z5337 u90 90),Z1181,Z1181⟩,⟨(R Z2212 u44 44),Z6106,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3100 108),(R Z6752 u82 82),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R Z4524 u32 32) u96 96),Z7428,(R u108 (R u76 Z607 76) 108)⟩,⟨Z1388,(R Z5562 u90 90),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6242,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),(R Z6871 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4852 u32 32) u96 96) u106 106),Z7653,(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5822 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),Z6495,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3496,(R Z6995 u70 70),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,(R Z7156 u118 118),(R u65 Z129 65)⟩,⟨Z1051,(R Z5232 u90 90),(R Z7801 u118 118),Z1051⟩,⟨(R u36 Z2047 36),Z6027,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2976,Z6660,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z408 1),Z4142,(R (R Z7262 u82 82) u116 116),(R u1 Z408 1)⟩,⟨Z1259,(R Z5400 u106 106),Z1259,Z1259⟩,⟨Z2300,Z6143,Z2300,Z2300⟩,⟨(R u127 Z3151 127),(R Z6791 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4630,Z7567,(R u79 Z656 79)⟩,⟨Z1468,(R (R Z5606 u32 32) u96 96),Z1468,Z1468⟩,⟨(R u108 Z2497 108),(R Z6282 u116 116),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u63 Z3267 63),(R (R Z6899 u70 70) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4894,Z7674,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1812 u100 100),(R Z5847 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2717 49),Z6540,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3547,(R (R Z7032 u70 70) u118 118),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,(R Z7065 u116 116),(R u1 Z18 1)⟩,⟨Z950,Z5099,Z7711,Z950⟩,⟨(R Z1892 u38 38),Z5883,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2826 63),Z6576,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3829,(R (R Z7186 u82 82) u118 118),(R u65 Z232 65)⟩,⟨Z1086,Z5290,(R (R Z7852 u116 116) u118 118),Z1086⟩,⟨Z2105,(R Z6063 u70 70),Z2105,Z2105⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6708 u116 116),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4272 u32 32) u96 96),Z7296,(R Z483 u12 12)⟩,⟨Z1299,Z5451,Z1299,Z1299⟩,⟨Z2348,(R Z6188 u82 82),Z2348,Z2348⟩,⟨Z3203,Z6832,Z3203,Z3203⟩⟩,⟨⟨Z710,(R (R Z4773 u32 32) u96 96),(R Z7609 u116 116),Z710⟩,⟨Z1508,(R (R Z5729 u32 32) u96 96),Z1508,Z1508⟩,⟨(R u113 Z2534 113),Z6414,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3328,(R (R Z6943 u70 70) u116 116),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3686,Z7112,(R u1 Z36 1)⟩,⟨(R u24 Z977 24),(R Z5173 u106 106),(R Z7739 u118 118),(R u24 Z977 24)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u118 118),(R Z5963 u82 82),(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118)⟩,⟨(R u24 Z2872 24),Z6607,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u15 Z320 15),Z3873,(R (R Z7225 u82 82) u118 118),(R u15 Z320 15)⟩,⟨(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),Z5309,(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118)⟩,⟨Z2144,(R (R Z6090 u70 70) u116 116),Z2144,Z2144⟩,⟨Z3068,Z6736,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4428 u32 32) u96 96),Z7370,(R u79 Z557 79)⟩,⟨Z1343,(R (R (R Z5521 u32 32) u90 90) u96 96),Z1343,Z1343⟩,⟨Z2377,(R Z6212 u82 82),Z2377,Z2377⟩,⟨(R u63 Z3235 63),(R Z6853 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4810,Z7639,(R u15 Z735 15)⟩,⟨(R Z1550 u96 96),(R (R Z5745 u32 32) u96 96),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2575 113),Z6455,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3452,(R Z6978 u70 70),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3724,Z7131,(R u1 Z92 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5208 u90 90),Z7778,(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2024,Z6008,Z2024,Z2024⟩,⟨(R u113 Z2940 113),Z6639,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3998,(R (R Z7245 u82 82) u116 116),(R u24 Z369 24)⟩,⟨(R u24 Z1188 24),(R (R Z5352 u32 32) u96 96),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u108 Z2219 108),Z6119,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3110,(R Z6757 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z4536 u32 32) u96 96),Z7444,(R u108 (R u76 Z611 76) 108)⟩,⟨Z1393,(R (R Z5571 u90 90) u106 106),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6250,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3255 127),(R (R Z6881 u116 116) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4856 u32 32) u96 96),Z7659,(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5826,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u36 Z2657 36),Z6511,(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3505,(R Z7002 u70 70),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3763,(R Z7161 u118 118),(R u36 Z148 36)⟩,⟨Z1058,Z5243,Z7819,Z1058⟩,⟨(R Z2054 u38 38),(R Z6032 u70 70),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2980,(R Z6668 u118 118),Z2980,Z2980⟩⟩,⟨⟨(R u65 Z434 65),(R Z4162 u106 106),(R (R Z7269 u82 82) u116 116),(R u65 Z434 65)⟩,⟨Z1277,Z5405,Z1277,Z1277⟩,⟨Z2317,Z6155,Z2317,Z2317⟩,⟨(R u127 Z3162 127),Z6809,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4650 u106 106),Z7574,(R u79 Z660 79)⟩,⟨Z1478,(R (R (R Z5656 u32 32) u96 96) u106 106),Z1478,Z1478⟩,⟨(R u49 Z2510 49),Z6310,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3291 127),(R (R Z6904 u70 70) u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4900,(R Z7682 u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1817,Z5853,Z1817,Z1817⟩,⟨(R u113 Z2743 113),Z6548,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3572,(R (R Z7036 u70 70) u118 118),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3654,Z7096,(R u65 Z22 65)⟩,⟨Z964,Z5134,(R Z7716 u118 118),Z964⟩,⟨Z1897,Z5907,Z1897,Z1897⟩,⟨(R u127 Z2841 127),Z6588,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3842,(R Z7195 u82 82),(R u65 Z239 65)⟩,⟨(R u24 Z1090 24),(R Z5294 u106 106),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2121,(R Z6068 u70 70),Z2121,Z2121⟩,⟨(R u63 Z3024 63),(R (R Z6714 u70 70) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4326 u32 32) u96 96),Z7333,(R (R Z510 u90 90) u106 106)⟩,⟨Z1303,(R (R Z5459 u32 32) u96 96),Z1303,Z1303⟩,⟨Z2354,(R Z6196 u82 82),Z2354,Z2354⟩,⟨Z3215,(R Z6837 u118 118),Z3215,Z3215⟩⟩,⟨⟨(R Z719 u70 70),Z4781,Z7614,(R Z719 u70 70)⟩,⟨Z1518,(R (R (R Z5733 u32 32) u96 96) u106 106),Z1518,Z1518⟩,⟨(R u113 Z2540 113),Z6422,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3357,(R Z6960 u70 70),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3697,Z7117,(R u1 Z40 1)⟩,⟨(R u24 Z981 24),Z5179,Z7753,(R u24 Z981 24)⟩,⟨Z1978,Z5990,Z1978,Z1978⟩,⟨Z2880,Z6616,Z2880,Z2880⟩⟩,⟨⟨(R u79 Z335 79),Z3877,(R Z7229 u82 82),(R u79 Z335 79)⟩,⟨Z1167,(R (R Z5316 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2154,(R (R Z6095 u70 70) u118 118),Z2154,Z2154⟩,⟨Z3082,Z6741,Z3082,Z3082⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4470 u32 32) u96 96),(R Z7381 u118 118),(R u76 Z599 76)⟩,⟨Z1364,(R (R (R (R Z5535 u32 32) u90 90) u96 96) u106 106),Z1364,Z1364⟩,⟨Z2384,(R (R Z6222 u82 82) u116 116),Z2384,Z2384⟩,⟨(R u63 Z3240 63),(R Z6861 u118 118),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4822 u90 90),Z7643,(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5749 u32 32) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),Z6465,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3464,(R Z6983 u70 70),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z113,Z3741,Z7138,Z113⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z5221,Z7783,(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2029,(R Z6017 u116 116),Z2029,Z2029⟩,⟨(R u113 Z2952 113),(R Z6643 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z397,Z4018,(R Z7250 u82 82),Z397⟩,⟨(R u24 Z1195 24),(R (R Z5367 u32 32) u96 96),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2235,Z6127,Z2235,Z2235⟩,⟨Z3124,(R Z6763 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4544 u32 32) u96 96),(R Z7458 u116 116),(R u15 Z620 15)⟩,⟨Z1403,(R Z5583 u90 90),Z1403,Z1403⟩,⟨(R Z2475 u44 44),Z6258,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3259 127),(R Z6888 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4880,(R Z7664 u116 116),(R u15 Z767 15)⟩,⟨(R u102 Z1757 102),Z5833,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u36 Z2667 36),(R Z6524 u116 116),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3521,(R Z7016 u70 70),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3773,Z7169,(R u76 Z172 76)⟩,⟨Z1071,Z5255,(R Z7827 u116 116),Z1071⟩,⟨Z2064,(R Z6038 u70 70),Z2064,Z2064⟩,⟨Z2987,(R Z6691 u116 116),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z446 65),Z4186,(R Z7274 u82 82),(R u65 Z446 65)⟩,⟨(R Z1286 u90 90),Z5412,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2327,(R Z6160 u116 116),Z2327,Z2327⟩,⟨Z3175,Z6818,Z3175,Z3175⟩⟩,⟨⟨Z682,Z4682,Z7584,Z682⟩,⟨Z1482,(R (R Z5660 u32 32) u96 96),Z1482,Z1482⟩,⟨(R u49 Z2518 49),Z6322,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3296 127),(R (R Z6908 u70 70) u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z886,(R (R Z5062 u32 32) u96 96),(R Z7686 u116 116),Z886⟩,⟨(R u36 Z1824 36),Z5857,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2755,(R Z6559 u116 116),Z2755,Z2755⟩,⟨Z3579,(R Z7042 u82 82),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3596,(R Z7047 u82 82),(R u1 Z6 1)⟩,⟨Z922,Z5072,Z7696,Z922⟩,⟨(R u36 Z1834 36),Z5866,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2777 u38 38),Z6566,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z190 u100 100),Z3810,(R Z7176 u82 82),(R Z190 u100 100)⟩,⟨(R u24 Z1077 24),(R (R Z5264 u32 32) u96 96),(R Z7832 u118 118),(R u24 Z1077 24)⟩,⟨Z2076,(R Z6051 u70 70),Z2076,Z2076⟩,⟨Z2992,Z6699,Z2992,Z2992⟩⟩,⟨⟨Z455,(R (R Z4212 u32 32) u96 96),(R Z7282 u82 82),Z455⟩,⟨Z1292,Z5417,Z1292,Z1292⟩,⟨Z2339,Z6168,Z2339,Z2339⟩,⟨Z3195,Z6825,Z3195,Z3195⟩⟩,⟨⟨Z691,Z4753,Z7593,Z691⟩,⟨Z1496,(R Z5689 u106 106),Z1496,Z1496⟩,⟨(R u113 Z2527 113),(R Z6342 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3320,(R (R Z6916 u70 70) u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3666,(R Z7105 u118 118),(R u65 Z28 65)⟩,⟨Z970,(R (R Z5144 u32 32) u96 96),Z7729,Z970⟩,⟨(R u102 Z1907 102),(R Z5942 u116 116),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2852 127),(R Z6595 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z271 u38 38),Z3859,(R Z7216 u82 82),(R Z271 u38 38)⟩,⟨Z1095,Z5300,Z1095,Z1095⟩,⟨(R Z2131 u106 106),(R Z6076 u70 70),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3050 127),(R Z6724 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R (R Z4380 u32 32) u90 90) u96 96),(R Z7340 u116 116),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1308,Z5484,Z1308,Z1308⟩,⟨Z2364,(R Z6203 u82 82),Z2364,Z2364⟩,⟨(R Z3225 u118 118),Z6844,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z727 15),Z4793,(R (R Z7630 u116 116) u118 118),(R u15 Z727 15)⟩,⟨Z1534,(R (R Z5738 u32 32) u96 96),Z1534,Z1534⟩,⟨(R u49 Z2545 49),(R Z6440 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3395,(R Z6970 u70 70),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3707,Z7122,(R u1 Z45 1)⟩,⟨Z986,Z5189,Z7765,Z986⟩,⟨Z2007,Z5996,Z2007,Z2007⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6623 u118 118),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z346 79),Z3882,(R (R Z7235 u82 82) u116 116),(R u79 Z346 79)⟩,⟨(R Z1177 u88 88),(R (R Z5333 u90 90) u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2162 u44 44),(R Z6102 u82 82),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3095 u44 44),(R Z6748 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4494,Z7424,(R u108 (R u76 Z604 76) 108)⟩,⟨Z1381,(R (R (R Z5540 u32 32) u90 90) u96 96),Z1381,Z1381⟩,⟨(R Z2397 u106 106),(R (R Z6228 u82 82) u118 118),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3248 127),(R Z6867 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4838 u32 32) u96 96),(R Z7649 u116 116),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5818 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6484 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3491,(R Z6991 u70 70),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3749,Z7152,(R u65 Z126 65)⟩,⟨Z1045,(R Z5229 u90 90),(R Z7795 u116 116),Z1045⟩,⟨Z2038,(R Z6023 u118 118),Z2038,Z2038⟩,⟨Z2961,Z6651,Z2961,Z2961⟩⟩,⟨⟨(R Z404 u88 88),Z4038,(R Z7256 u82 82),(R Z404 u88 88)⟩,⟨Z1235,(R (R Z5372 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6136,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u63 Z3137 63),Z6783,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4551 u32 32) u96 96),(R Z7484 u118 118),(R u79 Z646 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5602 u32 32) u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u108 Z2491 108),Z6272,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3264,(R Z6895 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4889,(R Z7670 u116 116),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u36 Z1772 36),(R Z5843 u106 106),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2706 49),Z6536,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3540,(R Z7023 u70 70),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3632,(R Z7052 u82 82),(R u1 Z12 1)⟩,⟨Z941,Z5084,(R Z7703 u118 118),Z941⟩,⟨(R (R u36 Z1844 36) u44 44),Z5871,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R u63 Z2811 63),Z6571,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3817,(R Z7181 u82 82),(R u1 Z201 1)⟩,⟨Z1082,(R Z5285 u106 106),(R Z7842 u118 118),Z1082⟩,⟨Z2089,(R Z6056 u70 70),Z2089,Z2089⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z6704 u116 116) u118 118),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z478,(R (R Z4269 u32 32) u96 96),(R (R (R Z7290 u82 82) u116 116) u118 118),Z478⟩,⟨Z1296,(R (R Z5432 u32 32) u96 96),Z1296,Z1296⟩,⟨Z2344,(R Z6176 u82 82),Z2344,Z2344⟩,⟨Z3200,Z6829,Z3200,Z3200⟩⟩,⟨⟨Z704,Z4765,Z7601,Z704⟩,⟨Z1505,(R (R (R Z5725 u32 32) u96 96) u106 106),Z1505,Z1505⟩,⟨(R u113 Z2531 113),Z6408,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3325,(R Z6934 u70 70),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3682,Z7109,(R u65 Z32 65)⟩,⟨Z974,Z5166,Z7734,Z974⟩,⟨(R u102 Z1955 102),Z5959,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u24 Z2863 24),Z6602,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u15 Z305 15),Z3863,(R Z7220 u82 82),(R u15 Z305 15)⟩,⟨(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),Z5304,(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118)⟩,⟨Z2141,(R Z6086 u70 70),Z2141,Z2141⟩,⟨(R u127 Z3061 127),(R Z6731 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4425 u32 32) u96 96),(R Z7359 u116 116),(R u79 Z550 79)⟩,⟨Z1313,Z5499,Z1313,Z1313⟩,⟨(R Z2372 u38 38),(R Z6208 u82 82),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R Z3229 u118 118),Z6849,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z732 15),Z4798,Z7634,(R u15 Z732 15)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5742 u32 32) u96 96),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2549 49),Z6448,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3418,(R Z6974 u70 70),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3718,Z7127,(R (R Z87 u70 70) u82 82)⟩,⟨Z990,Z5200,Z7769,Z990⟩,⟨Z2015,Z6003,Z2015,Z2015⟩,⟨(R u49 Z2921 49),Z6628,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3886,(R Z7239 u82 82),(R u24 Z365 24)⟩,⟨(R u24 Z1183 24),(R Z5339 u90 90),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R Z2214 u44 44),Z6108,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3101,(R Z6753 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u76 Z608 76),(R (R (R Z4528 u32 32) u96 96) u106 106),(R Z7432 u118 118),(R u76 Z608 76)⟩,⟨Z1389,(R Z5563 u90 90),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6244,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3252 127),Z6873,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4853 u32 32) u96 96),Z7656,(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5823,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2645 u116 116),Z6500,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3498,(R (R Z6998 u70 70) u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,Z7157,(R u65 Z130 65)⟩,⟨Z1052,(R Z5234 u90 90),Z7802,Z1052⟩,⟨(R u36 Z2048 36),Z6028,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2977,(R Z6663 u116 116),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4146 u32 32) u96 96),(R (R Z7263 u82 82) u118 118),(R u1 Z414 1)⟩,⟨Z1260,(R Z5401 u106 106),Z1260,Z1260⟩,⟨Z2303,Z6144,Z2303,Z2303⟩,⟨(R u127 Z3152 127),Z6792,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4634,Z7568,(R u79 Z657 79)⟩,⟨Z1470,(R (R Z5607 u32 32) u96 96),Z1470,Z1470⟩,⟨(R u108 Z2498 108),Z6290,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u63 Z3269 63),(R Z6900 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4895,(R Z7675 u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1813 u100 100),(R Z5848 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2719 49),Z6543,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3553,(R Z7033 u70 70),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,Z7067,(R u65 Z19 65)⟩,⟨Z951,(R (R (R Z5104 u32 32) u90 90) u96 96),Z7712,Z951⟩,⟨(R Z1893 u38 38),Z5890,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2834 127),Z6579,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3830,(R Z7187 u82 82),(R u65 Z233 65)⟩,⟨(R u24 Z1087 24),Z5291,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2107,(R Z6064 u70 70),Z2107,Z2107⟩,⟨Z3018,(R Z6711 u118 118),Z3018,Z3018⟩⟩,⟨⟨Z484,(R Z4286 u106 106),Z7325,Z484⟩,⟨Z1300,(R (R Z5456 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2349,(R Z6192 u82 82),Z2349,Z2349⟩,⟨Z3209,Z6833,Z3209,Z3209⟩⟩,⟨⟨Z713,Z4776,(R Z7610 u118 118),Z713⟩,⟨Z1509,(R (R Z5730 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u113 Z2536 113),Z6416,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3345,(R (R Z6944 u70 70) u118 118),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3688,Z7114,(R u1 Z37 1)⟩,⟨Z978,(R Z5174 u106 106),Z7740,Z978⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),(R Z5964 u82 82),(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R u24 Z2874 24),Z6608,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u79 Z328 79),Z3874,(R Z7226 u82 82),(R u79 Z328 79)⟩,⟨Z1129,Z5310,Z1129,Z1129⟩,⟨Z2145,(R (R Z6091 u70 70) u116 116),Z2145,Z2145⟩,⟨Z3071,Z6737,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z593 76),Z4438,(R Z7374 u116 116),(R u76 Z593 76)⟩,⟨Z1344,(R (R Z5525 u90 90) u106 106),Z1344,Z1344⟩,⟨Z2378,(R Z6218 u82 82),Z2378,Z2378⟩,⟨(R u63 Z3237 63),(R Z6854 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4815 u32 32) u90 90) u96 96),(R Z7640 u116 116),(R u15 Z737 15)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z5746 u32 32) u96 96),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),Z6456,(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3456,(R (R Z6979 u70 70) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,Z7133,(R u1 Z100 1)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R Z5211 u32 32) u96 96),(R Z7779 u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2025,Z6014,Z2025,Z2025⟩,⟨(R u113 Z2943 113),Z6640,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u24 Z372 24),Z4002,(R (R Z7246 u82 82) u118 118),(R u24 Z372 24)⟩,⟨(R u24 Z1189 24),Z5359,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u108 Z2223 108),Z6120,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3113 108),(R Z6760 u82 82),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4538 u32 32) u96 96),(R Z7450 u116 116),(R u76 Z612 76)⟩,⟨Z1394,(R Z5573 u90 90),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6254,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3256 127),(R Z6882 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4857 u32 32) u96 96),Z7660,(R u79 Z757 79)⟩,⟨Z1712,Z5827,Z1712,Z1712⟩,⟨(R u36 Z2664 36),Z6512,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3506,(R (R Z7006 u70 70) u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3764,Z7162,(R u36 Z154 36)⟩,⟨Z1063,Z5244,(R Z7820 u116 116),Z1063⟩,⟨(R u102 Z2058 102),(R (R Z6034 u70 70) u82 82),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2981,Z6671,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z437 65),Z4166,(R (R Z7270 u82 82) u118 118),(R u65 Z437 65)⟩,⟨(R Z1282 u90 90),Z5408,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2318,Z6156,Z2318,Z2318⟩,⟨(R u127 Z3164 127),Z6814,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z669,(R Z4658 u106 106),(R Z7575 u116 116),Z669⟩,⟨Z1479,(R (R Z5657 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u49 Z2511 49),Z6311,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3292 127),(R (R Z6905 u70 70) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5059 u90 90),(R Z7683 u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1819 36),Z5854,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2744 113),Z6555,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3574,(R Z7037 u82 82),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3656,Z7097,(R u65 Z24 65)⟩,⟨Z965,(R (R Z5140 u32 32) u96 96),Z7717,Z965⟩,⟨(R u102 Z1899 102),Z5915,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2846 127),(R Z6590 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z249,Z3847,(R Z7198 u82 82),Z249⟩,⟨(R u24 Z1091 24),(R Z5295 u106 106),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2122,(R Z6070 u70 70),Z2122,Z2122⟩,⟨(R u63 Z3025 63),(R Z6719 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z512,(R (R Z4328 u32 32) u96 96),Z7334,Z512⟩,⟨Z1304,(R (R Z5460 u32 32) u96 96),Z1304,Z1304⟩,⟨Z2355,(R Z6198 u82 82),Z2355,Z2355⟩,⟨Z3216,Z6838,Z3216,Z3216⟩⟩,⟨⟨(R Z721 u70 70),Z4782,(R Z7615 u116 116),(R Z721 u70 70)⟩,⟨Z1519,(R (R (R Z5734 u32 32) u96 96) u106 106),Z1519,Z1519⟩,⟨Z2541,Z6435,Z2541,Z2541⟩,⟨Z3372,(R Z6961 u70 70),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3701,Z7118,(R u1 Z41 1)⟩,⟨(R u24 Z982 24),Z5183,Z7755,(R u24 Z982 24)⟩,⟨Z2001,Z5991,Z2001,Z2001⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z6618 u116 116),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R u79 Z340 79),Z3878,(R Z7230 u82 82),(R u79 Z340 79)⟩,⟨Z1168,Z5323,Z1168,Z1168⟩,⟨Z2155,(R (R Z6096 u70 70) u118 118),Z2155,Z2155⟩,⟨Z3086,Z6742,Z3086,Z3086⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z4472 u32 32) u96 96),(R Z7392 u116 116),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1366,(R (R (R Z5536 u32 32) u90 90) u96 96),Z1366,Z1366⟩,⟨(R u102 Z2388 102),(R (R Z6223 u82 82) u116 116),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3241 63),Z6862,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4823 u90 90),Z7644,(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5750 u32 32) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),Z6471,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3465,(R Z6985 u70 70),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3742,(R Z7142 u116 116),(R u65 Z115 65)⟩,⟨Z1023,(R Z5222 u90 90),(R Z7784 u116 116),Z1023⟩,⟨Z2030,(R Z6018 u116 116),Z2030,Z2030⟩,⟨(R u113 Z2953 113),(R Z6644 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4022 u106 106),(R Z7251 u82 82),(R (R Z400 u70 70) u88 88)⟩,⟨(R u24 Z1198 24),(R (R Z5368 u32 32) u96 96),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2241,Z6128,Z2241,Z2241⟩,⟨(R u63 Z3125 63),Z6767,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4546 u32 32) u96 96),(R Z7459 u118 118),(R u15 Z621 15)⟩,⟨Z1409,(R Z5585 u90 90),Z1409,Z1409⟩,⟨(R Z2476 u44 44),Z6260,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3260 127),(R Z6889 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4881,(R Z7665 u118 118),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5834,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2669,(R Z6527 u118 118),Z2669,Z2669⟩,⟨Z3524,(R Z7018 u70 70),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3774,(R (R Z7170 u116 116) u118 118),(R u76 Z175 76)⟩,⟨Z1072,(R (R Z5260 u32 32) u96 96),(R Z7828 u118 118),Z1072⟩,⟨Z2065,(R Z6040 u70 70),Z2065,Z2065⟩,⟨Z2988,(R Z6692 u116 116),Z2988,Z2988⟩⟩,⟨⟨(R u65 Z447 65),(R Z4198 u90 90),(R (R Z7275 u82 82) u116 116),(R u65 Z447 65)⟩,⟨Z1287,Z5413,Z1287,Z1287⟩,⟨Z2328,(R Z6162 u118 118),Z2328,Z2328⟩,⟨Z3177,Z6819,Z3177,Z3177⟩⟩,⟨⟨Z686,Z4690,(R Z7585 u116 116),Z686⟩,⟨Z1490,(R (R Z5661 u32 32) u96 96),Z1490,Z1490⟩,⟨(R u49 Z2519 49),Z6335,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3298 127),(R (R Z6910 u70 70) u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z887,(R Z5066 u106 106),(R Z7687 u118 118),Z887⟩,⟨(R u36 Z1825 36),Z5859,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2764,(R Z6560 u116 116),Z2764,Z2764⟩,⟨Z3589,(R Z7043 u82 82),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3602,(R Z7049 u82 82),(R u1 Z7 1)⟩,⟨Z934,(R Z5074 u90 90),Z7698,Z934⟩,⟨(R u36 Z1837 36),Z5867,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2778 u38 38),Z6567,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z194,Z3813,(R Z7177 u82 82),Z194⟩,⟨(R u24 Z1078 24),(R (R Z5265 u32 32) u96 96),(R Z7837 u116 116),(R u24 Z1078 24)⟩,⟨(R Z2081 u100 100),(R Z6052 u70 70),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3002,Z6700,Z3002,Z3002⟩⟩,⟨⟨Z459,Z4242,(R (R Z7287 u82 82) u116 116),Z459⟩,⟨Z1293,(R (R (R Z5420 u32 32) u90 90) u96 96),Z1293,Z1293⟩,⟨Z2341,(R Z6170 u82 82),Z2341,Z2341⟩,⟨Z3196,(R Z6826 u116 116),Z3196,Z3196⟩⟩,⟨⟨Z694,(R (R Z4757 u32 32) u96 96),(R Z7594 u116 116),Z694⟩,⟨Z1497,Z5698,Z1497,Z1497⟩,⟨(R u113 Z2528 113),(R Z6344 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3321,(R Z6925 u70 70),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3668,Z7106,(R u65 Z29 65)⟩,⟨(R u24 Z971 24),(R (R Z5145 u32 32) u96 96),(R (R Z7730 u116 116) u118 118),(R u24 Z971 24)⟩,⟨Z1923,(R Z5954 u70 70),Z1923,Z1923⟩,⟨Z2855,(R Z6596 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R Z272 u38 38),Z3860,(R Z7217 u82 82),(R Z272 u38 38)⟩,⟨Z1096,Z5301,Z1096,Z1096⟩,⟨(R Z2133 u106 106),(R Z6078 u70 70),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3051 127),(R Z6727 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4398 u90 90),Z7342,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1310,Z5486,Z1310,Z1310⟩,⟨Z2367,(R Z6204 u82 82),Z2367,Z2367⟩,⟨Z3226,(R Z6845 u116 116),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z728 15),Z4795,(R Z7631 u116 116),(R u15 Z728 15)⟩,⟨Z1535,(R (R Z5739 u32 32) u96 96),Z1535,Z1535⟩,⟨(R u49 Z2546 49),(R Z6442 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3412,(R Z6971 u70 70),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3710,Z7124,(R u65 Z63 65)⟩,⟨(R u24 Z987 24),Z5191,(R (R Z7766 u116 116) u118 118),(R u24 Z987 24)⟩,⟨Z2009,Z5998,Z2009,Z2009⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z6624 u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z349,Z3883,(R (R Z7236 u82 82) u118 118),Z349⟩,⟨(R Z1179 u88 88),(R Z5334 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2189,(R Z6103 u82 82),Z2189,Z2189⟩,⟨(R Z3096 u44 44),(R Z6749 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u76 Z605 76),Z4502,Z7426,(R u76 Z605 76)⟩,⟨Z1382,(R (R (R Z5541 u32 32) u90 90) u96 96),Z1382,Z1382⟩,⟨Z2401,(R Z6231 u82 82),Z2401,Z2401⟩,⟨(R u127 Z3249 127),Z6868,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4845,(R Z7650 u118 118),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5819 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),Z6490,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3493,(R Z6992 u70 70),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,Z7154,(R u65 Z127 65)⟩,⟨Z1046,(R Z5230 u90 90),(R Z7796 u118 118),Z1046⟩,⟨Z2039,(R Z6024 u118 118),Z2039,Z2039⟩,⟨Z2965,Z6652,Z2965,Z2965⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4046,(R Z7258 u82 82),(R (R Z405 u70 70) u88 88)⟩,⟨Z1236,Z5393,Z1236,Z1236⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),Z6139,(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,⟨(R u63 Z3139 63),Z6784,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4552 u32 32) u96 96),(R (R Z7486 u116 116) u118 118),(R u79 Z647 79)⟩,⟨Z1447,(R (R Z5604 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u108 Z2492 108),Z6278,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3265 63),(R Z6897 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4890,(R Z7671 u118 118),(R u79 Z793 79)⟩,⟨Z1791,(R Z5844 u106 106),Z1791,Z1791⟩,⟨(R u49 Z2707 49),Z6538,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3542,(R Z7026 u70 70),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3635,Z7056,(R u1 Z14 1)⟩,⟨Z948,Z5087,Z7705,Z948⟩,⟨Z1871,Z5872,Z1871,Z1871⟩,⟨(R u63 Z2814 63),Z6572,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3823,(R Z7184 u82 82),(R u1 Z206 1)⟩,⟨Z1083,Z5288,(R Z7850 u116 116),Z1083⟩,⟨Z2095,(R Z6058 u70 70),Z2095,Z2095⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6706 u116 116),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4270 u32 32) u96 96),(R (R Z7291 u82 82) u116 116),(R Z480 u12 12)⟩,⟨Z1297,Z5440,Z1297,Z1297⟩,⟨Z2345,(R Z6184 u82 82),Z2345,Z2345⟩,⟨Z3201,Z6830,Z3201,Z3201⟩⟩,⟨⟨Z707,Z4771,(R Z7602 u116 116),Z707⟩,⟨Z1506,(R (R Z5726 u32 32) u96 96),Z1506,Z1506⟩,⟨(R u113 Z2532 113),Z6410,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3326,(R Z6935 u70 70),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3683,Z7110,(R u65 Z34 65)⟩,⟨(R u24 Z975 24),Z5168,Z7737,(R u24 Z975 24)⟩,⟨(R u102 Z1961 102),Z5960,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2870,Z6603,Z2870,Z2870⟩⟩,⟨⟨(R u15 Z308 15),Z3866,(R Z7223 u82 82),(R u15 Z308 15)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),Z5307,(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2142,(R Z6087 u70 70),Z2142,Z2142⟩,⟨(R u127 Z3062 127),Z6732,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4426 u32 32) u96 96),Z7361,(R u79 Z551 79)⟩,⟨Z1314,(R (R (R Z5510 u32 32) u90 90) u96 96),Z1314,Z1314⟩,⟨(R Z2374 u38 38),(R Z6210 u82 82),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3232 63),Z6850,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4802 u32 32) u96 96),Z7635,(R u15 Z733 15)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5743 u32 32) u96 96),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2550 49),Z6452,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3420,(R Z6975 u70 70),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3719,Z7128,Z88⟩,⟨Z1004,Z5202,(R Z7773 u116 116),Z1004⟩,⟨Z2016,Z6004,Z2016,Z2016⟩,⟨(R u49 Z2932 49),Z6631,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z366,(R (R Z3930 u32 32) u96 96),(R Z7241 u82 82),Z366⟩,⟨(R u24 Z1185 24),(R (R Z5341 u32 32) u96 96),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u108 Z2217 108),Z6112,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3107 108),(R Z6754 u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R (R Z4530 u32 32) u96 96),(R Z7442 u118 118),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1390,(R (R Z5566 u90 90) u106 106),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6246,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),(R Z6878 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4854 u32 32) u96 96),(R Z7657 u116 116),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5824,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u36 Z2653 36),Z6503,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3500,(R (R Z6999 u70 70) u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z139,Z3761,Z7159,Z139⟩,⟨Z1053,(R (R Z5236 u32 32) u96 96),(R Z7816 u116 116),Z1053⟩,⟨(R u36 Z2049 36),(R Z6030 u70 70),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2978,(R Z6664 u116 116),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4148 u32 32) u96 96),(R Z7264 u82 82),(R u1 Z415 1)⟩,⟨Z1273,(R Z5402 u106 106),Z1273,Z1273⟩,⟨Z2312,Z6147,Z2312,Z2312⟩,⟨(R u127 Z3153 127),Z6806,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4636,Z7570,(R u79 Z658 79)⟩,⟨Z1471,Z5628,Z1471,Z1471⟩,⟨Z2504,Z6291,Z2504,Z2504⟩,⟨(R u63 Z3270 63),(R (R Z6901 u70 70) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4898,(R Z7676 u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1814 u100 100),(R Z5849 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2738 113),Z6544,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3566,(R (R (R Z7034 u70 70) u116 116) u118 118),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,Z7081,(R u65 Z20 65)⟩,⟨Z952,(R (R Z5116 u32 32) u96 96),Z7714,Z952⟩,⟨(R Z1894 u38 38),Z5895,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2837 127),Z6580,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3831,(R Z7191 u82 82),(R u65 Z237 65)⟩,⟨(R u24 Z1088 24),(R Z5292 u106 106),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2108,(R Z6066 u70 70),Z2108,Z2108⟩,⟨(R u63 Z3019 63),(R Z6712 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u76 Z486 76),Z4294,Z7331,(R u76 Z486 76)⟩,⟨Z1301,(R (R (R Z5457 u32 32) u96 96) u106 106),Z1301,Z1301⟩,⟨Z2351,(R Z6194 u82 82),Z2351,Z2351⟩,⟨Z3210,Z6835,Z3210,Z3210⟩⟩,⟨⟨Z716,(R Z4777 u106 106),Z7611,Z716⟩,⟨Z1510,(R (R Z5731 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u113 Z2537 113),Z6418,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,(R Z6945 u70 70),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3692,(R Z7115 u116 116),(R u1 Z38 1)⟩,⟨Z979,(R Z5177 u106 106),(R Z7751 u116 116),Z979⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u118 118),Z5966,(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R u102 (R Z1976 u70 70) 102) u118 118)⟩,⟨(R u24 Z2875 24),Z6614,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z331 79),Z3875,(R Z7227 u82 82),(R u79 Z331 79)⟩,⟨(R u24 Z1130 24),Z5312,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2146,(R (R Z6092 u70 70) u116 116),Z2146,Z2146⟩,⟨Z3073,Z6738,Z3073,Z3073⟩⟩,⟨⟨(R u76 Z594 76),(R Z4442 u106 106),Z7379,(R u76 Z594 76)⟩,⟨Z1355,(R Z5528 u90 90),Z1355,Z1355⟩,⟨(R u102 Z2382 102),(R Z6219 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3238 63),Z6855,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4819 u90 90) u106 106),(R Z7641 u118 118),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5747 u32 32) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,Z6458,Z2594,Z2594⟩,⟨Z3458,(R (R Z6980 u70 70) u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3735,(R Z7134 u116 116),(R u1 Z103 1)⟩,⟨(R (R Z1020 u82 82) u116 116),(R Z5215 u106 106),(R Z7780 u118 118),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2027,Z6015,Z2027,Z2027⟩,⟨(R u113 Z2946 113),(R Z6641 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z375,(R (R Z4006 u32 32) u96 96),(R Z7247 u82 82),Z375⟩,⟨(R u24 Z1192 24),(R (R Z5365 u32 32) u96 96),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u108 Z2224 108),Z6122,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3116 108),(R (R Z6761 u82 82) u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z618,(R (R Z4540 u32 32) u96 96),(R Z7451 u118 118),Z618⟩,⟨Z1396,(R Z5577 u90 90),Z1396,Z1396⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6255,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),(R Z6883 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4858 u32 32) u96 96),Z7661,(R u15 Z760 15)⟩,⟨(R u36 Z1726 36),Z5828,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2665,Z6519,Z2665,Z2665⟩,⟨Z3517,(R (R Z7007 u70 70) u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3765,(R Z7167 u116 116),(R u36 Z160 36)⟩,⟨Z1064,(R (R Z5247 u32 32) u96 96),(R Z7821 u118 118),Z1064⟩,⟨(R u102 Z2059 102),(R (R Z6035 u70 70) u82 82),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2984,Z6672,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z440 65),Z4170,(R Z7271 u82 82),(R u65 Z440 65)⟩,⟨(R Z1283 u90 90),Z5409,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2319,(R Z6158 u116 116),Z2319,Z2319⟩,⟨(R u127 Z3165 127),(R Z6815 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z671,(R Z4660 u106 106),(R Z7576 u118 118),Z671⟩,⟨Z1480,(R (R Z5658 u32 32) u96 96),Z1480,Z1480⟩,⟨(R u49 Z2514 49),Z6312,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3293 127),(R (R Z6906 u70 70) u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z875,Z5060,Z7684,Z875⟩,⟨(R u36 Z1821 36),Z5855,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2745 113),Z6556,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3575,(R Z7040 u82 82),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3658,Z7098,(R u65 Z25 65)⟩,⟨Z966,(R (R (R Z5141 u32 32) u96 96) u106 106),Z7722,Z966⟩,⟨(R u102 Z1900 102),Z5918,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2847 127),(R Z6591 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z258,Z3848,(R (R Z7199 u82 82) u116 116),Z258⟩,⟨(R u24 Z1092 24),(R Z5296 u106 106),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2125,(R Z6071 u70 70),Z2125,Z2125⟩,⟨(R u63 Z3037 63),(R Z6720 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4377 u32 32) u90 90) u96 96),Z7336,(R u15 Z524 15)⟩,⟨Z1305,(R (R Z5461 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2358,(R Z6199 u82 82),Z2358,Z2358⟩,⟨Z3219,Z6839,Z3219,Z3219⟩⟩,⟨⟨(R Z722 u70 70),(R Z4785 u90 90),(R Z7616 u118 118),(R Z722 u70 70)⟩,⟨Z1520,(R (R (R Z5735 u32 32) u96 96) u106 106),Z1520,Z1520⟩,⟨(R u49 Z2542 49),Z6436,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3375,(R Z6964 u70 70),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3703,Z7119,(R u1 Z42 1)⟩,⟨(R u24 Z983 24),Z5184,(R Z7756 u116 116),(R u24 Z983 24)⟩,⟨Z2002,Z5992,Z2002,Z2002⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z6619 u116 116),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u79 Z341 79),Z3879,(R Z7231 u82 82),(R u79 Z341 79)⟩,⟨Z1171,(R Z5327 u90 90),Z1171,Z1171⟩,⟨Z2156,(R Z6098 u70 70),Z2156,Z2156⟩,⟨Z3089,Z6744,Z3089,Z3089⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4482,(R (R Z7395 u116 116) u118 118),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1369,(R (R (R Z5537 u32 32) u90 90) u96 96),Z1369,Z1369⟩,⟨(R u102 Z2389 102),(R (R Z6224 u82 82) u116 116),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3242 63),Z6863,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4825 u90 90),Z7645,(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5751 u32 32) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),Z6472,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,(R Z6986 u70 70),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3745,Z7144,(R u65 Z116 65)⟩,⟨Z1025,(R (R (R Z5224 u32 32) u90 90) u96 96),(R Z7791 u116 116),Z1025⟩,⟨(R u36 Z2035 36),(R Z6019 u116 116),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2955 113),(R Z6646 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z401 u70 70),Z4026,(R Z7253 u82 82),(R Z401 u70 70)⟩,⟨(R u24 Z1201 24),(R (R Z5369 u32 32) u96 96),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u108 Z2274 108),Z6131,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3127 63),(R Z6776 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4548 u32 32) u96 96),(R Z7471 u116 116),(R u15 Z622 15)⟩,⟨(R u76 Z1428 76),(R (R Z5587 u32 32) u96 96),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R Z2477 u44 44),Z6265,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3261 127),(R Z6890 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4885 u106 106),Z7666,(R u79 Z786 79)⟩,⟨Z1765,(R Z5838 u106 106),Z1765,Z1765⟩,⟨Z2700,Z6532,Z2700,Z2700⟩,⟨Z3525,(R (R Z7019 u70 70) u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3789,(R Z7171 u116 116),(R u76 Z178 76)⟩,⟨Z1074,(R (R (R Z5261 u32 32) u96 96) u106 106),Z7829,Z1074⟩,⟨(R u102 Z2070 102),(R Z6042 u70 70),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2989,(R Z6694 u118 118),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z449 65),Z4202,(R (R Z7276 u82 82) u118 118),(R u65 Z449 65)⟩,⟨Z1289,Z5414,Z1289,Z1289⟩,⟨Z2329,(R Z6163 u118 118),Z2329,Z2329⟩,⟨Z3182,Z6820,Z3182,Z3182⟩⟩,⟨⟨Z688,Z4694,Z7587,Z688⟩,⟨Z1492,(R (R Z5662 u32 32) u96 96),Z1492,Z1492⟩,⟨(R u49 Z2524 49),Z6336,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3316 u96 96),(R (R Z6913 u70 70) u82 82),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z888,Z5067,Z7688,Z888⟩,⟨(R u36 Z1828 36),Z5863,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2768,(R Z6562 u118 118),Z2768,Z2768⟩,⟨Z3591,(R Z7044 u82 82),Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35129 ok35129)
