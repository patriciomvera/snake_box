import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s36677 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375405) (lf 909835981346619428) (lf 57349)) (node (lf 1269903) (lf 119857706909760) (lf 1269903) (lf 1269903)) (node (lf 12027736550504854511682) (lf 9297969753449839362088) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040960235) (lf 1062942977796333610) (lf 16040960235) (lf 16040960235))) (node (node (lf 11342520455) (lf 3408225) (lf 108864805060676) (lf 11342520455)) (node (lf 90068884532267570048622626) (lf 8043537100045640073232) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 131405666967751) (lf 981879283209945132) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153054011731837160) (lf 1062977062656868447) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1224988445433233416) (lf 1080953530431176720) (lf 127557308317756) (lf 1224988445433233416)) (node (lf 12550824083) (lf 94562295316504) (lf 12550824083) (lf 12550824083)) (node (lf 12618104422856248672278) (lf 102261024358458) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259515448) (lf 81373255860236) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5838675991) (lf 837764099630121004) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 9297933718055750565916) (lf 1531963) (lf 1531963)) (node (lf 1925315) (lf 1004393985495842824) (lf 1925315) (lf 1925315)) (node (lf 8658034753) (lf 129752305074196) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1335443) (lf 3277117) (lf 13960003622) (lf 1335443)) (node (lf 10805805200) (lf 113262784675918) (lf 10805805200) (lf 10805805200)) (node (lf 1712327) (lf 954855486422417448) (lf 1712327) (lf 1712327)) (node (lf 7584194605) (lf 15838576703) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476885643) (lf 3457393) (lf 15570960488) (lf 11476885643)) (node (lf 33538124898341) (lf 810727102059282448) (lf 33538124898341) (lf 33538124898341)) (node (lf 63228026216531) (lf 954858784151830574) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880243) (lf 74770817515528) (lf 16577880243) (lf 16577880243))) (node (node (lf 1812111379) (lf 13086752792) (lf 8707809067571555745862) (lf 1812111379)) (node (lf 33538930286613) (lf 927840484519739416) (lf 33538930286613) (lf 33538930286613)) (node (lf 12765696389844702937114) (lf 113257751363648) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16846250203) (lf 111060070252556) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946378251) (lf 878300895061114926) (lf 1946378251) (lf 1946378251)) (node (lf 137451504222362) (lf 837755299040804892) (lf 137451504222362) (lf 137451504222362)) (node (lf 15906709733) (lf 891789698409218060) (lf 15906709733) (lf 15906709733)) (node (lf 3482023) (lf 1044949472692207636) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221568645) (lf 3260743) (lf 101166478721066) (lf 13221568645)) (node (lf 10847144904496058220550) (lf 131952335061104) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7181295691) (lf 783720901215895596) (lf 7181295691) (lf 7181295691)) (node (lf 1957999) (lf 129749620613180) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743115) (lf 3375485) (lf 1044949474705473586) (lf 95117487743115)) (node (lf 15839109290) (lf 954842292282884112) (lf 15839109290) (lf 15839109290)) (node (lf 8929206032956583854226) (lf 837768493180338228) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 112434676557187077582389300) (lf 107761266884616) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 7748434236364146507923) (lf 878297595318222876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296319124) (lf 138546787123224) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16913219740) (lf 1135039055815114816) (lf 16913219740) (lf 16913219740)) (node (lf 17249050869) (lf 882782497342455820) (lf 17249050869) (lf 17249050869))) (node (node (lf 15944730714125) (lf 98960341893155) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311917) (lf 1080949679992864796) (lf 68723839311917) (lf 68723839311917)) (node (lf 16577798375) (lf 1062972117538930708) (lf 16577798375) (lf 16577798375)) (node (lf 3195157) (lf 491556) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208417415) (lf 3195219) (lf 107764488110136) (lf 11208417415)) (node (lf 57727112241161) (lf 79172890460176) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315480589) (lf 837764096744439852) (lf 7315480589) (lf 7315480589)) (node (lf 8855513644349823500462) (lf 945864779774967878) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301739535) (lf 89619861536784) (lf 8707773031077955321912) (lf 5301739535)) (node (lf 131403384938639) (lf 85769960259608) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916693) (lf 954862083492184116) (lf 14295916693) (lf 14295916693)) (node (lf 1135041811574325428) (lf 114358336585736) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 99516339626131) (lf 837761900606865448) (lf 99516339626131) (lf 99516339626131)) (node (lf 135252279607446) (lf 6641584557038233780252) (lf 135252279607446) (lf 135252279607446)) (node (lf 843877) (lf 1135024762163822678) (lf 843877) (lf 843877)) (node (lf 2105591) (lf 114359141695508) (lf 2105591) (lf 2105591))) (node (node (lf 720662262378037388) (lf 963872585778118714) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1597507) (lf 9297933724652820332584) (lf 1597507) (lf 1597507)) (node (lf 13282196222757368004648) (lf 129749620613156) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3473695) (lf 909828284765110308) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1106053) (lf 3408175) (lf 114362765885476) (lf 1106053)) (node (lf 1318945) (lf 6442999872) (lf 1318945) (lf 1318945)) (node (lf 14430101703) (lf 837761897721184296) (lf 14430101703) (lf 14430101703)) (node (lf 16040943819) (lf 14966882372) (lf 16040943819) (lf 16040943819))) (node (node (lf 11342585993) (lf 3514795) (lf 127556503011396) (lf 11342585993)) (node (lf 96218878664843) (lf 9297915697060171284496) (lf 96218878664843) (lf 96218878664843)) (node (lf 8781650092566125297862) (lf 1135001672419639340) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153054011597586640) (lf 76974940848136) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 79724190736521) (lf 107212852920344) (lf 936859786321412164) (lf 79724190736521)) (node (lf 1482805) (lf 1080958476085461016) (lf 1482805) (lf 1482805)) (node (lf 14430134423) (lf 927843784262795322) (lf 14430134423) (lf 14430134423)) (node (lf 2056315) (lf 828739301008506892) (lf 2056315) (lf 2056315))) (node (node (lf 14429642887) (lf 107213926957100) (lf 14429642887) (lf 14429642887)) (node (lf 67624059232283) (lf 783712105122873372) (lf 67624059232283) (lf 67624059232283)) (node (lf 8929278100447367282850) (lf 1004410478170505224) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050865) (lf 828743699323617300) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 872488965) (lf 3440961) (lf 7231952430489609371686) (lf 872488965)) (node (lf 417827) (lf 117660831187030) (lf 417827) (lf 417827)) (node (lf 1630345) (lf 9298122875837170237480) (lf 1630345) (lf 1630345)) (node (lf 132507057873069) (lf 1004411580500721714) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1155085) (lf 3178869) (lf 134154512400466) (lf 1155085)) (node (lf 59927477723179) (lf 8855247882485865283600) (lf 59927477723179) (lf 59927477723179)) (node (lf 102158438002440724053245970) (lf 1135002771931004974) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9224480056519836713138) (lf 1044909887320260616) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570256915) (lf 119859854393368) (lf 1062963874825601098) (lf 5570256915)) (node (lf 64325255864341) (lf 98964099989528) (lf 64325255864341) (lf 64325255864341)) (node (lf 16846119115) (lf 1080980466318344256) (lf 16846119115) (lf 16846119115)) (node (lf 68727732084797) (lf 129751768203276) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 85232590957988797898440714) (lf 963877534318641198) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35738222026781) (lf 927827290380304412) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906676933) (lf 9932890132) (lf 15906676933) (lf 15906676933)) (node (lf 3293449) (lf 8707908119275567382548) (lf 3293449) (lf 3293449)))) (node (node (node (lf 882786900221427845) (lf 3195211) (lf 129753781469226) (lf 882786900221427845)) (node (lf 11342766215) (lf 756683904919994384) (lf 11342766215) (lf 11342766215)) (node (lf 50033081278475) (lf 7600869300864496861228) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584210991) (lf 909834883244310596) (lf 7584210991) (lf 7584210991))) (node (node (lf 95118293082253) (lf 3539325) (lf 1098979471933276216) (lf 95118293082253)) (node (lf 15839109260) (lf 1080943082923098128) (lf 15839109260) (lf 15839109260)) (node (lf 46734814781461) (lf 927840484519837748) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664576213) (lf 127552476479496) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 46731190509587) (lf 89620667170844) (lf 46731190509587) (lf 46731190509587)) (node (lf 12416606375) (lf 1080980466318344216) (lf 12416606375) (lf 12416606375)) (node (lf 794719) (lf 981897974907617358) (lf 794719) (lf 794719)) (node (lf 1056891) (lf 936856484028383244) (lf 1056891) (lf 1056891))) (node (node (lf 10477894764999764770828) (lf 927848737702264884) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 68723570810909) (lf 9298239962830412316700) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040911015) (lf 778276) (lf 16040911015) (lf 16040911015)) (node (lf 3375385) (lf 1703972) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1122313) (lf 3424597) (lf 115461069619256) (lf 1122313)) (node (lf 57728185999369) (lf 6641530507245635469328) (lf 57728185999369) (lf 57728185999369)) (node (lf 182526178574348) (lf 963864884029161516) (lf 182526178574348) (lf 182526178574348)) (node (lf 13577380161132323242088) (lf 1099000917913403462) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731956875) (lf 756694357259911184) (lf 9002956965054864048184) (lf 9731956875)) (node (lf 130853629116558) (lf 810740295393411096) (lf 130853629116558) (lf 130853629116558)) (node (lf 2007253) (lf 981883681256456244) (lf 2007253) (lf 2007253)) (node (lf 8121147479) (lf 7453367386077380771848) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108525670533) (lf 107213658521640) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953542169) (lf 756690505747988508) (lf 35737953542169) (lf 35737953542169)) (node (lf 843811) (lf 1080983765390327898) (lf 843811) (lf 843811)) (node (lf 2056431) (lf 7748380189865518874644) (lf 2056431) (lf 2056431))) (node (node (lf 778273) (lf 107214866743354) (lf 778273) (lf 778273)) (node (lf 680003) (lf 7600842277067709333544) (lf 680003) (lf 680003)) (node (lf 132506789404841) (lf 1004400584578973734) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195173) (lf 1098979471933243428) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3277107) (lf 129756331606052) (lf 1597573)) (node (lf 6509830173) (lf 8053588003) (lf 6509830173) (lf 6509830173)) (node (lf 14430036103) (lf 963862685005905960) (lf 14430036103) (lf 14430036103)) (node (lf 15772246187) (lf 14966931530) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033385995) (lf 3342691) (lf 115462009143366) (lf 5033385995)) (node (lf 102816082649227) (lf 774698307187736592) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092016033906830) (lf 810743596881182766) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679251) (lf 8707493781512778776584) (lf 7852679251) (lf 7852679251))) (node (node (lf 114909770817677) (lf 95668450738200) (lf 1062963874422947908) (lf 114909770817677)) (node (lf 64325255864371) (lf 837765192095219736) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798001593970114710) (lf 102262635233338) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255266907) (lf 114358604824588) (lf 8255266907) (lf 8255266907))) (node (node (lf 18143619751945) (lf 981879287706239020) (lf 18143619751945) (lf 18143619751945)) (node (lf 94905178124558541550600218) (lf 7822230220953321111580) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258181) (lf 114358336872456) (lf 7047258181) (lf 7047258181)) (node (lf 3195139) (lf 7748461254658811691028) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 1062940778772791334) (lf 1409392645)) (node (lf 29140078370853) (lf 119859854442586) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613961) (lf 92367030583336) (lf 1613961) (lf 1613961)) (node (lf 139104396091565) (lf 1062947375842844722) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 24740957921293) (lf 3375481) (lf 828760191998033970) (lf 24740957921293)) (node (lf 59926403915789) (lf 954842291477413904) (lf 59926403915789) (lf 59926403915789)) (node (lf 120410819158163) (lf 963865984212058158) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727329415253) (lf 747672308961034248) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10403094675) (lf 131954482479128) (lf 9003074068540780544074) (lf 10403094675)) (node (lf 64324987297813) (lf 1080966172666970136) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003407855771) (lf 119853210615872) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658419772) (lf 7231952416195958210572) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698127515) (lf 95663954616366) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860085) (lf 85769960554524) (lf 68723570860085) (lf 68723570860085)) (node (lf 7449944167) (lf 1004410478975811604) (lf 7449944167) (lf 7449944167)) (node (lf 3375377) (lf 882796790993436708) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764852231) (lf 3391821) (lf 1062963872678117418) (lf 4764852231)) (node (lf 15503515783) (lf 837748699420622864) (lf 15503515783) (lf 15503515783)) (node (lf 120410416439435) (lf 810742497369554988) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194343) (lf 945863680263340100) (lf 16175194343) (lf 16175194343))) (node (node (lf 774698310208405636) (lf 3506559) (lf 7748515317645549535288) (lf 774698310208405636)) (node (lf 11142112669538808283150) (lf 774704900767711256) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1531287650685304852) (lf 98962489475124) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 139104664461493) (lf 828737102253850632) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 29138736029701) (lf 981891931620196380) (lf 29138736029701) (lf 29138736029701)) (node (lf 16577405095) (lf 131948912312344) (lf 16577405095) (lf 16577405095)) (node (lf 1827035) (lf 981901273442500692) (lf 1827035) (lf 1827035)) (node (lf 1007735) (lf 9002920912068589207564) (lf 1007735) (lf 1007735))) (node (node (lf 10478020867438799912972) (lf 1080962877555081268) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 532543) (lf 6862963506918730334248) (lf 532543) (lf 532543)) (node (lf 9076870068535266164902) (lf 122608700391460) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244315) (lf 16375513124) (lf 3244315) (lf 3244315)))) (node (node (node (lf 22541129293829) (lf 3490135) (lf 13153894460) (lf 22541129293829)) (node (lf 101166412513416) (lf 6346436645261274316816) (lf 101166412513416) (lf 101166412513416)) (node (lf 43435743043599) (lf 94566053576748) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657395039200706664) (lf 1062960569982378058) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 11745222795) (lf 878300893047848976) (lf 114362363183164) (lf 11745222795)) (node (lf 11289920812058490978322) (lf 954855485616750616) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 16443416725) (lf 98964100350004) (lf 16443416725) (lf 16443416725)) (node (lf 2023655) (lf 936859782294880264) (lf 2023655) (lf 2023655))) (node (node (lf 954848892909928580) (lf 107213658783784) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279119897) (lf 6641602571436743295004) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990885) (lf 1135039055815180400) (lf 1990885) (lf 1990885)) (node (lf 1153058960071049438) (lf 101165002326036) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 516111) (lf 1135009371618508858) (lf 516111) (lf 516111)) (node (lf 1728707) (lf 9297942731852075089960) (lf 1728707) (lf 1728707)) (node (lf 15638241449) (lf 1004411579695415334) (lf 15638241449) (lf 15638241449)) (node (lf 3162407) (lf 127550328635428) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 93469628776486) (lf 1597575)) (node (lf 4362346513) (lf 138551552344128) (lf 4362346513) (lf 4362346513)) (node (lf 127007486173319) (lf 92367030321192) (lf 127007486173319) (lf 127007486173319)) (node (lf 8389501035) (lf 14093639762) (lf 8389501035) (lf 8389501035))) (node (node (lf 11476770955) (lf 3342697) (lf 127556905664586) (lf 11476770955)) (node (lf 8633859947400709554314) (lf 783705506442493968) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16174948497) (lf 837765194645454894) (lf 16174948497) (lf 16174948497)) (node (lf 16846332147) (lf 936830095480487944) (lf 16846332147) (lf 16846332147))) (node (node (lf 936836693155233932) (lf 107214866432024) (lf 9003074065242245660740) (lf 936836693155233932)) (node (lf 29140480991253) (lf 1080959575597105176) (lf 29140480991253) (lf 29140480991253)) (node (lf 67626072694811) (lf 1135009369001230394) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980599003) (lf 101164465455116) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330428896601853558792) (lf 94568939716652) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001260109979) (lf 9297969746852769595420) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315693605) (lf 1062972116733624328) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 114359141892116) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 3293509) (lf 7453376409769309945894) (lf 4630683653)) (node (lf 88255274414891845003001860) (lf 10939727968) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1908873) (lf 1134999473396580392) (lf 1908873) (lf 1908873)) (node (lf 1080994218402152620) (lf 114361558097976) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1946263557) (lf 3506553) (lf 936856486578520114) (lf 1946263557)) (node (lf 11068532865973856059404) (lf 79172890787856) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 133605092909203) (lf 1080959576134516782) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528305913909) (lf 765686707470549000) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161207443) (lf 756694358065217564) (lf 14161207443) (lf 14161207443)) (node (lf 134702322573461) (lf 117653516058648) (lf 134702322573461) (lf 134702322573461)) (node (lf 16980336797) (lf 131948912312384) (lf 16980336797) (lf 16980336797)) (node (lf 139105067245805) (lf 7748461250260765179916) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698111115) (lf 95668451344430) (lf 14698111115) (lf 14698111115)) (node (lf 35738221977645) (lf 8855392004271011168284) (lf 35738221977645) (lf 35738221977645)) (node (lf 7449927751) (lf 114359142178836) (lf 7449927751) (lf 7449927751)) (node (lf 3490065) (lf 11408850980) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208302727) (lf 3408207) (lf 13960101938) (lf 11208302727)) (node (lf 22542605918217) (lf 963849490866044944) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173196812426) (lf 837764092986343468) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943791) (lf 1099000917779185732) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171471) (lf 107214463729699) (lf 7453376419664914595896) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 85766202163224) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16443416787) (lf 7822347327737772490804) (lf 16443416787) (lf 16443416787)) (node (lf 1135041812513980596) (lf 8560117987306438590472) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 83418980840616371656237074) (lf 1080953531236483100) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 16577355927) (lf 1135039055815114776) (lf 16577355927) (lf 16577355927)) (node (lf 193520556818464) (lf 1080980466855444564) (lf 193520556818464) (lf 193520556818464)) (node (lf 974911) (lf 9003074034455920082956) (lf 974911) (lf 974911))) (node (node (lf 88521223348365) (lf 102265520652346) (lf 88521223348365) (lf 88521223348365)) (node (lf 11806492703664705601592) (lf 8043555127638289121320) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66528037642341) (lf 13959421988) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490077) (lf 114361155076132) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740061028098951421958) (lf 3473755) (lf 14093533244) (lf 9740061028098951421958)) (node (lf 1044936279962468488) (lf 756683906530738192) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12322920488879339913230) (lf 9298086849239174463532) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 132507057856721) (lf 134155385569396) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13892968591) (lf 963859940119330832) (lf 1098986069003108412) (lf 13892968591)) (node (lf 16308936883) (lf 1134999473395925016) (lf 16308936883) (lf 16308936883)) (node (lf 134704470204565) (lf 1135006070466347060) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926621122665) (lf 1098992667415445512) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 954862087519248516) (lf 783720904101576748) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 66524279021593) (lf 7822194192156302082076) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990887) (lf 630578720997998600) (lf 1990887) (lf 1990887)) (node (lf 8658067553) (lf 111060607123476) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319063) (lf 116553870237760) (lf 1319063) (lf 1319063)) (node (lf 1026937276495052932) (lf 7896017203845363302440) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742795) (lf 11409285162) (lf 7315742795) (lf 7315742795)) (node (lf 3162411) (lf 114362363183140) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 155653) (lf 3391789) (lf 114362497417252) (lf 155653)) (node (lf 1826971) (lf 119859854393408) (lf 1826971) (lf 1826971)) (node (lf 12027664488512300269574) (lf 837761893963087912) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846266603) (lf 1062972119015325738) (lf 16846266603) (lf 16846266603))) (node (node (lf 92918464454789) (lf 3440993) (lf 111063828348996) (lf 92918464454789)) (node (lf 90068884478223274941366282) (lf 756683908678221840) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131405666967695) (lf 981879284820557868) (lf 131405666967695) (lf 131405666967695)) (node (lf 1085498367919587536) (lf 1099008066416705644) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1224996691971784716) (lf 89619862323216) (lf 129756331606076) (lf 1224996691971784716)) (node (lf 16308986035) (lf 954857684640038936) (lf 16308986035) (lf 16308986035)) (node (lf 12618104422856248573974) (lf 1080966172667019322) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872496543863466164280) (lf 666609714691473420) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1237139) (lf 94562295316515) (lf 1237139) (lf 1237139)) (node (lf 33539064487979) (lf 6641611578635998052380) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925283) (lf 9127583752) (lf 1925283) (lf 1925283)) (node (lf 8657969249) (lf 134150351650836) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1597587) (lf 3350935) (lf 127554489745446) (lf 1597587)) (node (lf 303139) (lf 113262784872526) (lf 303139) (lf 303139)) (node (lf 15638077639) (lf 8855392010868080934952) (lf 15638077639) (lf 15638077639)) (node (lf 8389501029) (lf 15839518828) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624369291) (lf 3482023) (lf 15839395948) (lf 13624369291)) (node (lf 24741897609229) (lf 7822230214356251344912) (lf 24741897609229) (lf 24741897609229)) (node (lf 50033618214931) (lf 95663954591790) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315731) (lf 882780298319003656) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422724115) (lf 113262784528408) (lf 8707908146763358076998) (lf 3422724115)) (node (lf 64325524332597) (lf 954862082686615576) (lf 64325524332597) (lf 64325524332597)) (node (lf 14698569931) (lf 1135020364117164096) (lf 14698569931) (lf 14698569931)) (node (lf 16846250171) (lf 13959790604) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959660571) (lf 837765199141748782) (lf 3959660571) (lf 3959660571)) (node (lf 1126002723126591642) (lf 8855274910680699322396) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16443580645) (lf 945832893937762316) (lf 16443580645) (lf 16443580645)) (node (lf 3383707) (lf 1062963871201722388) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 11408998442) (lf 10000375941)) (node (lf 11745435815) (lf 131954482544752) (lf 11745435815) (lf 11745435815)) (node (lf 5302214667) (lf 9297942734051098345516) (lf 5302214667) (lf 5302214667)) (node (lf 7584211051) (lf 134155384815676) (lf 7584211051) (lf 7584211051))) (node (node (lf 95118293049483) (lf 3391869) (lf 891813885987225656) (lf 95118293049483)) (node (lf 129753983303820) (lf 963849491537641488) (lf 129753983303820) (lf 129753983303820)) (node (lf 8929206034056095482002) (lf 8855274923874838855732) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434528969722038816768052) (lf 108860778528776) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1220629) (lf 878300893853155356) (lf 1220629) (lf 1220629)) (node (lf 1098979476296319124) (lf 113257751363608) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 138553096568988) (lf 138546787582016) (lf 138553096568988) (lf 138553096568988)) (node (lf 17249050861) (lf 909804095509331980) (lf 17249050861) (lf 17249050861))) (node (node (lf 33537051025429) (lf 98966985769012) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311901) (lf 85769960816668) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638257863) (lf 1099000914557960212) (lf 15638257863) (lf 15638257863)) (node (lf 3277077) (lf 13153894436) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355901063) (lf 3277139) (lf 108863999754296) (lf 13355901063)) (node (lf 31338833158153) (lf 1134986279256260624) (lf 31338833158153) (lf 31338833158153)) (node (lf 7315431437) (lf 9297996777246626889772) (lf 7315431437) (lf 7315431437)) (node (lf 1974385) (lf 1004418178912763974) (lf 1974385) (lf 1974385))) (node (node (lf 5301723147) (lf 107212047581200) (lf 945870283305795640) (lf 5301723147)) (node (lf 96218677297294) (lf 1134992876326060056) (lf 96218677297294) (lf 96218677297294)) (node (lf 134704470319301) (lf 8855392017465150701620) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023543) (lf 945830694041911304) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670547) (lf 878304193193394216) (lf 117108525670547) (lf 117108525670547)) (node (lf 135251876954262) (lf 6862945485923151052828) (lf 135251876954262) (lf 135251876954262)) (node (lf 942181) (lf 1080983764853325914) (lf 942181) (lf 942181)) (node (lf 2105583) (lf 1098959680723779604) (lf 2105583) (lf 2105583))) (node (node (lf 270363) (lf 963877535123947578) (lf 270363) (lf 270363)) (node (lf 565315) (lf 6641611585233067819048) (lf 565315) (lf 565315)) (node (lf 13282196226605860044840) (lf 129757338239012) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3490079) (lf 114361557778468) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3506479) (lf 1062960569982205988) (lf 1138821)) (node (lf 2214830105) (lf 13087014976) (lf 2214830105) (lf 2214830105)) (node (lf 15503843527) (lf 9297996775047603634216) (lf 15503843527) (lf 15503843527)) (node (lf 16040943787) (lf 13288333382) (lf 16040943787) (lf 16040943787))) (node (node (lf 756683911430455428) (lf 3539297) (lf 129755526299716) (lf 756683911430455428)) (node (lf 129204361732267) (lf 6420241635954756255760) (lf 129204361732267) (lf 129204361732267)) (node (lf 8191291231262545068174) (lf 1080958476622889004) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1990771) (lf 6789032397843495747592) (lf 1990771) (lf 1990771))) (node (node (lf 114908697059469) (lf 107213658325016) (lf 9002920942854914785348) (lf 114908697059469)) (node (lf 33538930286643) (lf 94566053412888) (lf 33538930286643) (lf 33538930286643)) (node (lf 16577650887) (lf 9298086856935755857978) (lf 16577650887) (lf 16577650887)) (node (lf 8389615707) (lf 76969840771084) (lf 8389615707) (lf 8389615707))) (node (node (lf 1761431) (lf 927836092177694764) (lf 1761431) (lf 1761431)) (node (lf 32439015923739) (lf 9297942725255005323292) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876069) (lf 1004411577682149384) (lf 1876069) (lf 1876069)) (node (lf 17249042672) (lf 7231952420594004721684) (lf 17249042672) (lf 17249042672)))) (node (node (node (lf 1409359877) (lf 3473729) (lf 8560118003799113007142) (lf 1409359877)) (node (lf 1368227) (lf 1080981571400237142) (lf 1368227) (lf 1368227)) (node (lf 15637995657) (lf 981877084186689576) (lf 15637995657) (lf 15637995657)) (node (lf 139104127639725) (lf 909824987639660594) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1140957195) (lf 3277173) (lf 129757942218856) (lf 1140957195)) (node (lf 59926403964941) (lf 810727105817378832) (lf 59926403964941) (lf 59926403964941)) (node (lf 102158438020455122562727954) (lf 927837187193028654) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2007157) (lf 1062924286098178056) (lf 2007157) (lf 2007157))) (node (node (lf 5570453523) (lf 10939531288) (lf 1098992671844630602) (lf 5570453523)) (node (lf 33538661720085) (lf 1135006070465789976) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698504347) (lf 116556286296128) (lf 14698504347) (lf 14698504347)) (node (lf 70926889558077) (lf 134149814779916) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10537361555) (lf 981880387217866798) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311931) (lf 954848888547180572) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443547845) (lf 14966489108) (lf 16443547845) (lf 16443547845)) (node (lf 3326217) (lf 11140382756) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3260747) (lf 936856486041649194) (lf 1105927)) (node (lf 15503532199) (lf 774698303697911824) (lf 15503532199) (lf 15503532199)) (node (lf 58829979607051) (lf 7822230229749414133804) (lf 58829979607051) (lf 58829979607051)) (node (lf 7449960527) (lf 1004413780731969604) (lf 7449960527) (lf 7449960527))) (node (node (lf 95118293049477) (lf 3359103) (lf 7305793459875714990136) (lf 95118293049477)) (node (lf 1433647) (lf 79172891050000) (lf 1433647) (lf 1433647)) (node (lf 64327135158293) (lf 954862082686713908) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664576181) (lf 129751499767816) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15944596496389) (lf 107212853215260) (lf 15944596496389) (lf 15944596496389)) (node (lf 12416606359) (lf 116556286296088) (lf 12416606359) (lf 12416606359)) (node (lf 778331) (lf 1080977167783559246) (lf 778331) (lf 778331)) (node (lf 1056887) (lf 9002893890470824935436) (lf 1056887) (lf 1056887))) (node (node (lf 10478020867438799962132) (lf 981891933230809140) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 68723570745373) (lf 1134992876326813724) (lf 68723570745373) (lf 68723570745373)) (node (lf 16577781959) (lf 122607492284452) (lf 16577781959) (lf 16577781959)) (node (lf 3424537) (lf 14093533220) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13745036271623) (lf 3359063) (lf 127555697705016) (lf 13745036271623)) (node (lf 101716168335497) (lf 702640711002193936) (lf 101716168335497) (lf 101716168335497)) (node (lf 182526178525196) (lf 981879282807078956) (lf 182526178525196) (lf 182526178525196)) (node (lf 1657386792662171752) (lf 114362766057546) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9731956871) (lf 774708755769425936) (lf 8707908139066776682552) (lf 9731956871)) (node (lf 1071952929991475342) (lf 837761893560287256) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1745045) (lf 8855419039062914973748) (lf 1745045) (lf 1745045)) (node (lf 16577880279) (lf 8707745983091911983112) (lf 16577880279) (lf 16577880279))) (node (node (lf 117110136348821) (lf 927833887449874467) (lf 117110136348821) (lf 117110136348821)) (node (lf 66524816023605) (lf 8855193845887406506012) (lf 66524816023605) (lf 66524816023605)) (node (lf 106994141370981130044981282) (lf 131949449314400) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056415) (lf 9002758786880050085908) (lf 2056415) (lf 2056415))) (node (node (lf 221207) (lf 1080966176089964602) (lf 221207) (lf 221207)) (node (lf 1614019) (lf 7822203205952626606120) (lf 1614019) (lf 1614019)) (node (lf 15638257833) (lf 1004403883113906214) (lf 15638257833) (lf 15638257833)) (node (lf 3260709) (lf 107756703416356) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3309875) (lf 134154378182692) (lf 1138823)) (node (lf 2214797329) (lf 10939727936) (lf 2214797329) (lf 2214797329)) (node (lf 15503777927) (lf 981877083783823400) (lf 15503777927) (lf 15503777927)) (node (lf 9224444023324234301610) (lf 1703999) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5033517067) (lf 3178857) (lf 129755660517446) (lf 5033517067)) (node (lf 129204361715851) (lf 774698308798349328) (lf 129204361715851) (lf 129204361715851)) (node (lf 16174948559) (lf 810743598491795502) (lf 16174948559) (lf 16174948559)) (node (lf 7852679219) (lf 666607514057605128) (lf 7852679219) (lf 7852679219))) (node (node (lf 720655664502898824) (lf 107214061027352) (lf 1098992671441977412) (lf 720655664502898824)) (node (lf 33538661834789) (lf 95661806960664) (lf 33538661834789) (lf 33538661834789)) (node (lf 1761493) (lf 1135009369001033786) (lf 1761493) (lf 1761493)) (node (lf 8255135803) (lf 1062926485121433612) (lf 8255135803) (lf 8255135803))) (node (node (lf 31337759285257) (lf 94568939520044) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124557991190806554) (lf 810733701276532764) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7047258149) (lf 945830694914506760) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 8707691946493453205524) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 7305793449980110340134) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 119859854639194) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1908945) (lf 1134999473396383784) (lf 1908945) (lf 1908945)) (node (lf 139104127590573) (lf 1062972119552196658) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1946296333) (lf 3408249) (lf 9002839868166017318962) (lf 1946296333)) (node (lf 59927477723149) (lf 963849490866372624) (lf 59927477723149) (lf 59927477723149)) (node (lf 133604958691475) (lf 1080959575597514798) (lf 133604958691475) (lf 133604958691475)) (node (lf 68727597867093) (lf 7305658325498614562824) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013707411) (lf 10939727896) (lf 1044950576230367314) (lf 12013707411)) (node (lf 93091568025198314593222676) (lf 1135009369000722456) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9224371956382669815962) (lf 1080983764853276736) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227619388) (lf 7305739392490930634764) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 12550627475) (lf 107214061436974) (lf 12550627475) (lf 12550627475)) (node (lf 33539064438813) (lf 1134992876326354972) (lf 33539064438813) (lf 33539064438813)) (node (lf 7986815079) (lf 891794096455729172) (lf 7986815079) (lf 7986815079)) (node (lf 3408145) (lf 909818389160312868) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4765048839) (lf 3457357) (lf 101167015591986) (lf 4765048839)) (node (lf 8486285992611741450374) (lf 79169132363792) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053962173398212802) (lf 8855247897879028072492) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194319) (lf 1004418178778546244) (lf 16175194319) (lf 16175194319))) (node (node (lf 774704907479523466) (lf 3539327) (lf 8560172056890246201400) (lf 774704907479523466)) (node (lf 11142328850567594852390) (lf 783712100156669976) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1531287650685190164) (lf 1080962874132135988) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 139104664330421) (lf 7231952413996934955016) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46732801155093) (lf 85768349704220) (lf 46732801155093) (lf 46732801155093)) (node (lf 16577405079) (lf 8053850136) (lf 16577405079) (lf 16577405079)) (node (lf 1827031) (lf 1080980466318442580) (lf 1827031) (lf 1827031)) (node (lf 1007727) (lf 945870280353005580) (lf 1007727) (lf 1007727))) (node (node (lf 86322065875085) (lf 98966986227764) (lf 86322065875085) (lf 86322065875085)) (node (lf 516155) (lf 774711499179786280) (lf 516155) (lf 516155)) (node (lf 1908841) (lf 122608834625572) (lf 1908841) (lf 1908841)) (node (lf 3375389) (lf 828760191729549348) (lf 3375389) (lf 3375389)))) (node (node (node (lf 22541666230281) (lf 3539287) (lf 13288128572) (lf 22541666230281)) (node (lf 127555698237606) (lf 6420223621556246741008) (lf 127555698237606) (lf 127555698237606)) (node (lf 12322920488879339946054) (lf 1135001672419377196) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 132507192107241) (lf 115462680338514) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13892706443) (lf 837759150552727568) (lf 945863679390810172) (lf 13892706443)) (node (lf 92487031319405306755432466) (lf 92365419511832) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443416773) (lf 1135006070466150452) (lf 16443416773) (lf 16443416773)) (node (lf 2023639) (lf 8707773004689676255240) (lf 2023639) (lf 2023639))) (node (node (lf 954862087519248530) (lf 1080956280485314600) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 35737953443865) (lf 6862963500321660567580) (lf 35737953443865) (lf 35737953443865)) (node (lf 1876163) (lf 122606687084582) (lf 1876163) (lf 1876163)) (node (lf 2105473) (lf 9932603412) (lf 2105473) (lf 2105473))) (node (node (lf 778255) (lf 113260637044800) (lf 778255) (lf 778255)) (node (lf 1613893) (lf 6862999535715749363752) (lf 1613893) (lf 1613893)) (node (lf 16175145129) (lf 1004418176765280294) (lf 16175145129) (lf 16175145129)) (node (lf 3227943) (lf 134148203708452) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204363) (lf 3391803) (lf 101166210285606) (lf 1204363)) (node (lf 6509830161) (lf 963883583041880142) (lf 6509830161) (lf 6509830161)) (node (lf 8486466157489704943750) (lf 1134999473396121640) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194661) (lf 14966997074) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624254603) (lf 3285391) (lf 129755928952906) (lf 13624254603)) (node (lf 8633913990596238000266) (lf 8855220860888101011472) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131955422773392) (lf 837765196256067630) (lf 131955422773392) (lf 131955422773392)) (node (lf 16443662547) (lf 747672307484622856) (lf 16443662547) (lf 16443662547))) (node (node (lf 936836693155233928) (lf 4295254040) (lf 936859786455629894) (lf 936836693155233928)) (node (lf 64324987412517) (lf 95665565057048) (lf 64324987412517) (lf 64324987412517)) (node (lf 12765696389844703002698) (lf 954876376337989696) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16980598971) (lf 9395732492) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330428900450345598984) (lf 107213927415852) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 102816283967642) (lf 837755296893321244) (lf 102816283967642) (lf 102816283967642)) (node (lf 7852564549) (lf 122604942032908) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 1098959680723976212) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3342661) (lf 8707755006783841157158) (lf 4630814725)) (node (lf 88255274414894044026257412) (lf 13087211616) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1044949476048404616) (lf 6641611587432091074604) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1135039063399415980) (lf 107758515421244) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 3020136461) (lf 3539321) (lf 9002893911361545863218) (lf 3020136461)) (node (lf 11068532865973856010252) (lf 1134986279256588304) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8929206034056162730178) (lf 9298239972726016966702) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727329300565) (lf 97865662087176) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12013756563) (lf 878294296783290396) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025301) (lf 6442975256) (lf 134702591025301) (lf 134702591025301)) (node (lf 16980287645) (lf 8053850176) (lf 16980287645) (lf 16980287645)) (node (lf 16980599029) (lf 8560117989505461846028) (lf 16980599029) (lf 16980599029))) (node (node (lf 14698373275) (lf 107214061633582) (lf 14698373275) (lf 14698373275)) (node (lf 35738221977629) (lf 9298113862040845713436) (lf 35738221977629) (lf 35738221977629)) (node (lf 7986798663) (lf 122609506353172) (lf 7986798663) (lf 7986798663)) (node (lf 3522833) (lf 114360618139684) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 127555295051826) (lf 13355786375)) (node (lf 57727112241189) (lf 981863889643962384) (lf 57727112241189) (lf 57727112241189)) (node (lf 8634058124478159274122) (lf 7600896322462261133356) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 909835982755938374) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140973579) (lf 13086752803) (lf 8707755016679445807160) (lf 1140973579)) (node (lf 96218744414351) (lf 927827290380009496) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916693) (lf 927840485727911988) (lf 14295916693) (lf 14295916693)) (node (lf 1135041812513849524) (lf 8707691939896383438856) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 83418980840614172431630340) (lf 107212853674012) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101167016493206) (lf 138546787581976) (lf 101167016493206) (lf 101167016493206)) (node (lf 1585337444088922144) (lf 9298239993616737894484) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 909407) (lf 9932406804) (lf 909407) (lf 909407))) (node (node (lf 10805813397) (lf 107214866481210) (lf 10805813397) (lf 10805813397)) (node (lf 96718788228421268288241696) (lf 774711501327269928) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642281) (lf 14966980644) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522845) (lf 1098976173398310948) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9740061028098951421956) (lf 3490139) (lf 15570108476) (lf 9740061028098951421956)) (node (lf 127555698237576) (lf 7600815242275805528080) (lf 127555698237576) (lf 127555698237576)) (node (lf 114912858300615) (lf 954857685445673004) (lf 114912858300615) (lf 114912858300615)) (node (lf 141303419347153) (lf 1044950569250971730) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7600842263877932630150) (lf 963877532305375248) (lf 114362497417276) (lf 7600842263877932630150)) (node (lf 102816485367955) (lf 783720896249823256) (lf 102816485367955) (lf 102816485367955)) (node (lf 1761367) (lf 927843783054721082) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 8707908112678497615880) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1237015) (lf 810742494416699427) (lf 1237015) (lf 1237015)) (node (lf 11511308765289616048152) (lf 774704904257503260) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1892547) (lf 666607518017028104) (lf 1892547) (lf 1892547)) (node (lf 8658067521) (lf 13959856148) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319055) (lf 116561319460928) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 810740298346299432) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 14966669354) (lf 7315742763) (lf 7315742763)) (node (lf 3244331) (lf 1044942872669356068) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155655) (lf 3457325) (lf 945864778902454308) (lf 155655)) (node (lf 1237135) (lf 6442975267) (lf 1237135) (lf 1237135)) (node (lf 12027736546106338197510) (lf 7600896320263237877800) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726091) (lf 778300) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731907717) (lf 3473761) (lf 13960249412) (lf 9731907717)) (node (lf 90068884532266470469812234) (lf 8855193839290336739344) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405532717255) (lf 1080958476085887020) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153054011731837136) (lf 5460866824533992112136) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1224996691971784712) (lf 107212048367632) (lf 134154378182716) (lf 1224996691971784712)) (node (lf 16308920467) (lf 981879282806915096) (lf 16308920467) (lf 16308920467)) (node (lf 14430134471) (lf 102262634971194) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710259417144) (lf 7305577262904345001996) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14429642899) (lf 94568939257900) (lf 14429642899) (lf 14429642899)) (node (lf 33539064422427) (lf 783712101364776988) (lf 33539064422427) (lf 33539064422427)) (node (lf 1990851) (lf 14966390792) (lf 1990851) (lf 1990851)) (node (lf 8657969217) (lf 801722101559345172) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 129753513033766) (lf 7158066364012550996100)) (node (lf 319523) (lf 981902379597906006) (lf 319523) (lf 319523)) (node (lf 14027382921) (lf 954855488033030184) (lf 14027382921) (lf 14027382921)) (node (lf 8389500973) (lf 16375513183) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624500363) (lf 3506545) (lf 16376266868) (lf 13624500363)) (node (lf 59926403964965) (lf 7896017190651223769104) (lf 59926403964965) (lf 59926403964965)) (node (lf 102158438020456222141603906) (lf 1080959575597252654) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315699) (lf 909801896485879816) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570207763) (lf 117658683621400) (lf 945870284513755210) (lf 5570207763)) (node (lf 31339638464533) (lf 98962489376792) (lf 31339638464533) (lf 31339638464533)) (node (lf 16846119123) (lf 963886874261880896) (lf 16846119123) (lf 16846119123)) (node (lf 16846119099) (lf 115458116829196) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107144219) (lf 95668450885678) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026805) (lf 837755300651417628) (lf 35738222026805) (lf 35738222026805)) (node (lf 15638241477) (lf 122605478903828) (lf 15638241477) (lf 15638241477)) (node (lf 3178761) (lf 1098992668220751892) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221601413) (lf 3342663) (lf 13960036394) (lf 13221601413)) (node (lf 96218610196615) (lf 138551552344184) (lf 96218610196615) (lf 96218610196615)) (node (lf 6107521035) (lf 6862999537914772619308) (lf 6107521035) (lf 6107521035)) (node (lf 7584211047) (lf 891820484734795844) (lf 7584211047) (lf 7584211047))) (node (node (lf 86321394720901) (lf 3416479) (lf 114361557811256) (lf 86321394720901)) (node (lf 129753983303820) (lf 981863890047156240) (lf 129753983303820) (lf 129753983303820)) (node (lf 1744981) (lf 837768494790950964) (lf 1744981) (lf 1744981)) (node (lf 112434676543674628493180980) (lf 111059801817096) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 15944596496403) (lf 837759151358033948) (lf 15944596496403) (lf 15944596496403)) (node (lf 134152566751380) (lf 1135020364117164056) (lf 134152566751380) (lf 134152566751380)) (node (lf 16913170588) (lf 954876377143345230) (lf 16913170588) (lf 16913170588)) (node (lf 16980549869) (lf 1062926485121630220) (lf 16980549869) (lf 16980549869))) (node (node (lf 33537050976269) (lf 98960543318068) (lf 33537050976269) (lf 33537050976269)) (node (lf 33538661785629) (lf 1134992876326617116) (lf 33538661785629) (lf 33538661785629)) (node (lf 15638257831) (lf 122606686879780) (lf 15638257831) (lf 15638257831)) (node (lf 3293461) (lf 13288128548) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13356032135) (lf 3293523) (lf 111063023042616) (lf 13356032135)) (node (lf 57728185999397) (lf 6198808649475800924176) (lf 57728185999397) (lf 57728185999397)) (node (lf 182526178574404) (lf 927836086473326636) (lf 182526178574404) (lf 182526178574404)) (node (lf 62129856946281) (lf 1062958370959122502) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301723143) (lf 878287698908119056) (lf 1062963873617641528) (lf 5301723143)) (node (lf 130853629149350) (lf 774711497837576216) (lf 130853629149350) (lf 130853629149350)) (node (lf 134704470319253) (lf 954862085102796852) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121147507) (lf 1044909887320457224) (lf 8121147507) (lf 8121147507))) (node (node (lf 117110136283283) (lf 92363272028195) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515577) (lf 756690503600504860) (lf 1515577) (lf 1515577)) (node (lf 942183) (lf 119854821277786) (lf 942183) (lf 942183)) (node (lf 2105567) (lf 91269397528596) (lf 2105567) (lf 2105567))) (node (node (lf 270359) (lf 981886984287633466) (lf 270359) (lf 270359)) (node (lf 581699) (lf 6862972514117985091624) (lf 581699) (lf 581699)) (node (lf 13282196226605860028456) (lf 134155384815652) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3522847) (lf 1044936275599491108) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204357) (lf 3162419) (lf 115462680231972) (lf 1204357)) (node (lf 2214830097) (lf 131952334995520) (lf 2214830097) (lf 2214830097)) (node (lf 13893165191) (lf 927833887450071080) (lf 13893165191) (lf 13893165191)) (node (lf 16846250187) (lf 14966898758) (lf 16846250187) (lf 16846250187))) (node (node (lf 2885787659) (lf 3162467) (lf 134153572876356) (lf 2885787659)) (node (lf 102815948431499) (lf 6641602564839673528336) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092566125297806) (lf 1135001672419835948) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7986913395) (lf 7231754255613330292744) (lf 7986913395) (lf 7986913395))) (node (node (lf 88520417976457) (lf 94568939094040) (lf 945870284111102020) (lf 88520417976457)) (node (lf 31339638579237) (lf 1135001672419213336) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430036119) (lf 9298113878533520130106) (lf 14430036119) (lf 14430036119)) (node (lf 8389615675) (lf 882782497342259212) (lf 8389615675) (lf 8389615675))) (node (node (lf 13745439023113) (lf 963864889196724268) (lf 13745439023113) (lf 13745439023113)) (node (lf 67623924949035) (lf 6862999529118679597084) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315726437) (lf 909801897895477256) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 7453313349478921994260) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3506497) (lf 882796790993616934) (lf 2483101701)) (node (lf 1400995) (lf 117660831383638) (lf 1400995) (lf 1400995)) (node (lf 1712325) (lf 981877085797302312) (lf 1712325) (lf 1712325)) (node (lf 139104396091621) (lf 114361155444786) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 24740957888523) (lf 3309941) (lf 134155988795496) (lf 24740957888523)) (node (lf 33538124849165) (lf 837748699823554576) (lf 33538124849165) (lf 33538124849165)) (node (lf 102158438020456222074355730) (lf 954858784957300782) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867123) (lf 91268592222216) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 82814444134824463330082835) (lf 13087014936) (lf 8560235117180634153034) (lf 82814444134824463330082835)) (node (lf 64325524299813) (lf 102258876825624) (lf 64325524299813) (lf 64325524299813)) (node (lf 16846119067) (lf 1135023662652096576) (lf 16846119067) (lf 16846119067)) (node (lf 68727329366077) (lf 9002812825677532119052) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361547) (lf 95663954444323) (lf 10537361547) (lf 10537361547)) (node (lf 33539064504365) (lf 85768349941788) (lf 33539064504365) (lf 33539064504365)) (node (lf 1099008067021611204) (lf 122605479100436) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3178765) (lf 828753594659684388) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617319431) (lf 3342667) (lf 8707773023381373927466) (lf 2617319431)) (node (lf 11745419399) (lf 783705503086870544) (lf 11745419399) (lf 11745419399)) (node (lf 99740291233317385788735498) (lf 7896017206044386557996) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 114362363404356) (lf 7449731119) (lf 7449731119))) (node (node (lf 6346382602072256233604) (lf 3383707) (lf 7453367412465659838520) (lf 6346382602072256233604)) (node (lf 25841409253391) (lf 1134986279256850448) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135043605) (lf 963869282075672628) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706483601589) (lf 134149546344456) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 29139004497941) (lf 927848736091652124) (lf 29139004497941) (lf 29139004497941)) (node (lf 16577405107) (lf 119853210615832) (lf 16577405107) (lf 16577405107)) (node (lf 778327) (lf 113257751511118) (lf 778327) (lf 778327)) (node (lf 1056879) (lf 936859782563315724) (lf 1056879) (lf 1056879))) (node (node (lf 10478020867438799962124) (lf 98966986031156) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 95509714816837451367415836) (lf 6420241649148895789096) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16577781927) (lf 14965768228) (lf 16577781927) (lf 16577781927)) (node (lf 3473689) (lf 15570108452) (lf 3473689) (lf 3473689)))) (node (node (node (lf 22541129293831) (lf 3424599) (lf 129754720993336) (lf 22541129293831)) (node (lf 128105521160359) (lf 7822122127965194256400) (lf 128105521160359) (lf 128105521160359)) (node (lf 1695823) (lf 94564442964012) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723052) (lf 122609506795594) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11745239183) (lf 783715955024183312) (lf 891820483057057852) (lf 11745239183)) (node (lf 1466419) (lf 92363272028184) (lf 1466419) (lf 1466419)) (node (lf 16443416773) (lf 981883682867068980) (lf 16443416773) (lf 16443416773)) (node (lf 2023667) (lf 9002893888271801679880) (lf 2023667) (lf 2023667))) (node (node (lf 117110136283269) (lf 927833887450095656) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339638497305) (lf 756690507358601244) (lf 31339638497305) (lf 31339638497305)) (node (lf 1892581) (lf 1135039055815114848) (lf 1892581) (lf 1892581)) (node (lf 2023663) (lf 936842190913880084) (lf 2023663) (lf 2023663))) (node (node (lf 221199) (lf 102265521111098) (lf 221199) (lf 221199)) (node (lf 1630403) (lf 783718700582027304) (lf 1630403) (lf 1630403)) (node (lf 16175145189) (lf 122606687060006) (lf 16175145189) (lf 16175145189)) (node (lf 3309861) (lf 111055640952868) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 1062977062656868388) (lf 1204359)) (node (lf 4362346521) (lf 13087211584) (lf 4362346521) (lf 4362346521)) (node (lf 127008023109831) (lf 92365419708456) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941613) (lf 1704031) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 3211625) (lf 134153707094086) (lf 9597722763)) (node (lf 6862972516324592599178) (lf 6862972500923845558288) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448465) (lf 9297969756748374245422) (lf 14027448465) (lf 14027448465)) (node (lf 7718199347) (lf 81372987424776) (lf 7718199347) (lf 7718199347))) (node (node (lf 7674566190327676371080) (lf 107214463729688) (lf 8707908145663846449220) (lf 7674566190327676371080)) (node (lf 33538661834773) (lf 954858784151683096) (lf 33538661834773) (lf 33538661834773)) (node (lf 1753300) (lf 1080966173204283450) (lf 1753300) (lf 1753300)) (node (lf 16980599027) (lf 93467883945996) (lf 16980599027) (lf 16980599027))) (node (node (lf 31338296188937) (lf 107213927219244) (lf 31338296188937) (lf 31338296188937)) (node (lf 102816351084699) (lf 8855247889082935050268) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852630117) (lf 1044909887320743944) (lf 7852630117) (lf 7852630117)) (node (lf 3227907) (lf 9002839851673342902292) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 7748515307749944885286) (lf 4630618117)) (node (lf 88255274414894044227608610) (lf 131952334995552) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1712265) (lf 1080956277599633448) (lf 1712265) (lf 1712265)) (node (lf 1135039063399416036) (lf 882806688410271800) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 3020038157) (lf 3424633) (lf 882803388063383602) (lf 3020038157)) (node (lf 11068532865973856059428) (lf 79171280175120) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 133605361377491) (lf 95665565466670) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867061) (lf 8560036922513145774088) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161191059) (lf 13087211544) (lf 1099005866386817128) (lf 14161191059)) (node (lf 101716973740181) (lf 113254932676632) (lf 101716973740181) (lf 101716973740181)) (node (lf 16980336853) (lf 119854821228608) (lf 16980336853) (lf 16980336853)) (node (lf 14020102025499227553852) (lf 7453313345080875483148) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 14698111123) (lf 1080959579020197934) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860077) (lf 927827291588378652) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047274567) (lf 1004411578487455764) (lf 7047274567) (lf 7047274567)) (node (lf 3440913) (lf 1044926379994693668) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9597689991) (lf 3490125) (lf 11945869362) (lf 9597689991)) (node (lf 1384489) (lf 927820693310210064) (lf 1384489) (lf 1384489)) (node (lf 981897982089117834) (lf 810742498980167724) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194287) (lf 1044942872669577284) (lf 16175194287) (lf 16175194287))) (node (node (lf 774704907278172292) (lf 107212047671312) (lf 8707746009480191049784) (lf 774704907278172292)) (node (lf 11142328850567594852366) (lf 810733698323546136) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1745107) (lf 98964100087860) (lf 1745107) (lf 1745107)) (node (lf 134705544077493) (lf 7453313342881852227592) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46732801187861) (lf 89620667432988) (lf 46732801187861) (lf 46732801187861)) (node (lf 12013854871) (lf 138546787385368) (lf 12013854871) (lf 12013854871)) (node (lf 1827023) (lf 116556286394452) (lf 1827023) (lf 1827023)) (node (lf 1007711) (lf 1062963870664851468) (lf 1007711) (lf 1007711))) (node (node (lf 10537361557) (lf 107214464286772) (lf 10537361557) (lf 10537361557)) (node (lf 516143) (lf 7600833269868454576168) (lf 516143) (lf 516143)) (node (lf 66528037642343) (lf 111057050353700) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391773) (lf 97860561813540) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740061023700435124228) (lf 3359067) (lf 13556596796) (lf 9740061023700435124228)) (node (lf 127554691580040) (lf 6641584550441164013584) (lf 127554691580040) (lf 127554691580040)) (node (lf 12322848423038629232654) (lf 927836087681400876) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 132507192107217) (lf 122609641062482) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11745222791) (lf 89619861864464) (lf 1044942872669356092) (lf 11745222791)) (node (lf 12550840499) (lf 1080956277062172696) (lf 12550840499) (lf 12550840499)) (node (lf 14295802005) (lf 1080962874669400116) (lf 14295802005) (lf 14295802005)) (node (lf 66528440393833) (lf 1044949471886901256) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 954862087049461892) (lf 92369916461096) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524816023593) (lf 774704902110019612) (lf 66524816023593) (lf 66524816023593)) (node (lf 1876131) (lf 122608834625599) (lf 1876131) (lf 1876131)) (node (lf 8658067577) (lf 107762072190996) (lf 8658067577) (lf 8658067577))) (node (node (lf 86441664369572614215221262) (lf 113262784528448) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 6778691653) (lf 810740296198815784) (lf 6778691653) (lf 6778691653)) (node (lf 1080992019110461608) (lf 1062972118746890278) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3309863) (lf 891820483057057828) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335435) (lf 3506491) (lf 11140562982) (lf 1335435)) (node (lf 6510092321) (lf 113256140750883) (lf 6510092321) (lf 6510092321)) (node (lf 14027382981) (lf 927833888658145320) (lf 14027382981) (lf 14027382981)) (node (lf 8389533805) (lf 15570108511) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476787339) (lf 3375473) (lf 134153975529546) (lf 11476787339)) (node (lf 8633913991695749628042) (lf 783705508053106704) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728595) (lf 9297996778346138517550) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 9127100424) (lf 16443662515) (lf 16443662515))) (node (node (lf 936836693155217544) (lf 10939269144) (lf 1062963874557165638) (lf 936836693155217544)) (node (lf 64324987412501) (lf 1135002771930857496) (lf 64324987412501) (lf 64324987412501)) (node (lf 12765570287405265141786) (lf 113256140750912) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 16846315739) (lf 107761535320076) (lf 16846315739) (lf 16846315739))) (node (node (lf 10330428900450345582600) (lf 1135001675037114412) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 137451504287914) (lf 7600896313666168111132) (lf 137451504287914) (lf 137451504287914)) (node (lf 7852564517) (lf 9396019212) (lf 7852564517) (lf 7852564517)) (node (lf 3326211) (lf 936856484565254164) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9463472261) (lf 3162439) (lf 9002956955159259398182) (lf 9463472261)) (node (lf 1368103) (lf 138549404860512) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 783720897457799212) (lf 1663051) (lf 1663051)) (node (lf 1135037413930598572) (lf 122608834625596) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 80999653353768227677749252) (lf 3187075) (lf 936857586090164274) (lf 80999653353768227677749252)) (node (lf 130303739125901) (lf 927820694518611984) (lf 130303739125901) (lf 130303739125901)) (node (lf 8043744303020015894674) (lf 1135002771931463726) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727329169461) (lf 101164197019656) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161240211) (lf 774708756574732316) (lf 14161240211) (lf 14161240211)) (node (lf 101167217918100) (lf 131948912050200) (lf 101167217918100) (lf 101167217918100)) (node (lf 16913219796) (lf 138546787385408) (lf 16913219796) (lf 16913219796)) (node (lf 16980599021) (lf 8707691942095406694412) (lf 16980599021) (lf 16980599021))) (node (node (lf 8043618171440365453450) (lf 1135002774548742190) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311925) (lf 963856088607408156) (lf 68723839311925) (lf 68723839311925)) (node (lf 6912794663) (lf 945837291984273428) (lf 6912794663) (lf 6912794663)) (node (lf 3358995) (lf 11945787428) (lf 3358995) (lf 3358995)))) (node (node (node (lf 11208351879) (lf 3490127) (lf 129754318340146) (lf 11208351879)) (node (lf 31338833174537) (lf 79171279847440) (lf 31338833174537) (lf 31338833174537)) (node (lf 7315480645) (lf 837764095133827116) (lf 7315480645) (lf 7315480645)) (node (lf 16040911023) (lf 114362497622086) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973575) (lf 117660831105059) (lf 936859785516105784) (lf 1140973575)) (node (lf 131403384971431) (lf 85768349646872) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295916741) (lf 8855364995867386429492) (lf 14295916741) (lf 14295916741)) (node (lf 1103514964915290292) (lf 882780298319200264) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 83418980840616371454885892) (lf 1134996726765027356) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135252279705766) (lf 6346436651858344083484) (lf 135252279705766) (lf 135252279705766)) (node (lf 1585337444088922144) (lf 981902372954128470) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 115457138689183988937637950) (lf 801722100888141844) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10805813389) (lf 927843788759089210) (lf 10805813389) (lf 10805813389)) (node (lf 11806492703664705601568) (lf 8855211866882985787432) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196226605860044900) (lf 115455096930340) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359007) (lf 101159096746020) (lf 3359007) (lf 3359007)))) (node (node (node (lf 92918464454791) (lf 3318163) (lf 15838576700) (lf 92918464454791)) (node (lf 1400875) (lf 7822176171160722800656) (lf 1400875) (lf 1400875)) (node (lf 131405666967755) (lf 8855392013067104190508) (lf 131405666967755) (lf 131405666967755)) (node (lf 141303419314385) (lf 1062964968028889170) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1187857) (lf 89619862126608) (lf 1062960569982206012) (lf 1187857)) (node (lf 133603213615283) (lf 810742494416699416) (lf 133603213615283) (lf 133603213615283)) (node (lf 65426781003847) (lf 954865381221597242) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710259515496) (lf 666609713080860684) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1677910035) (lf 810742501865848876) (lf 1677910035) (lf 1677910035)) (node (lf 12416622761) (lf 8855211860285916020764) (lf 12416622761) (lf 12416622761)) (node (lf 1892515) (lf 1004384089891045384) (lf 1892515) (lf 1892515)) (node (lf 8658034801) (lf 115458653700116) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826977) (lf 117658683621440) (lf 1826977) (lf 1826977)) (node (lf 56630687948871) (lf 8855247895680004816936) (lf 56630687948871) (lf 56630687948871)) (node (lf 8255266891) (lf 909820589593149482) (lf 8255266891) (lf 8255266891)) (node (lf 3260715) (lf 1062957271447273508) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359023) (lf 1062958370958917668) (lf 77978150488493595035746308)) (node (lf 999887088542466190) (lf 10939531328) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 12027736550504384708614) (lf 837761896110571560) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726059) (lf 13154115652) (lf 15906726059) (lf 15906726059))) (node (node (lf 11342520453) (lf 3490145) (lf 115461874925636) (lf 11342520453)) (node (lf 102816082665643) (lf 756683910288834576) (lf 102816082665643) (lf 102816082665643)) (node (lf 131405532717199) (lf 94566053838892) (lf 131405532717199) (lf 131405532717199)) (node (lf 1153054011731804368) (lf 630578717038575624) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1224996691971768328) (lf 1134996725959720976) (lf 9002902928456405270596) (lf 1224996691971768328)) (node (lf 8929061900174174208146) (lf 94564442800152) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16577650899) (lf 1135009369000771642) (lf 16577650899) (lf 16577650899)) (node (lf 13872528070710125199416) (lf 9395535884) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1237127) (lf 94562496806956) (lf 1237127) (lf 1237127)) (node (lf 67624059232299) (lf 783712103512260636) (lf 67624059232299) (lf 67624059232299)) (node (lf 1990819) (lf 882780300131205128) (lf 1990819) (lf 1990819)) (node (lf 8657838145) (lf 9002812830075578630164) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1089541) (lf 3408193) (lf 134151559610406) (lf 1089541)) (node (lf 352291) (lf 117658683703382) (lf 352291) (lf 352291)) (node (lf 1908935) (lf 9298113868637915480104) (lf 1908935) (lf 1908935)) (node (lf 139104396091627) (lf 1004410480989077554) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7453250302387237781643) (lf 3539313) (lf 129756465823826) (lf 7453250302387237781643)) (node (lf 33538124898317) (lf 810727104206766096) (lf 33538124898317) (lf 33538124898317)) (node (lf 102157552558725185994768402) (lf 95665565204526) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16309182643) (lf 114358336389128) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570224147) (lf 117660831105048) (lf 1044949476316086346) (lf 5570224147)) (node (lf 64325255864357) (lf 1080962874132037656) (lf 64325255864357) (lf 64325255864357)) (node (lf 14698569883) (lf 116554675683392) (lf 14698569883) (lf 14698569883)) (node (lf 2072701) (lf 127552744914956) (lf 2072701) (lf 2072701))) (node (node (lf 6107389979) (lf 107214061174830) (lf 6107389979) (lf 6107389979)) (node (lf 35738222026797) (lf 9297996768450533867548) (lf 35738222026797) (lf 35738222026797)) (node (lf 16443613413) (lf 1004393986301149204) (lf 16443613413) (lf 16443613413)) (node (lf 3211529) (lf 8707809040083765051412) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3162443) (lf 127554758180906) (lf 13221666949)) (node (lf 127005338443943) (lf 702640708586242064) (lf 127005338443943) (lf 127005338443943)) (node (lf 58829979639883) (lf 810742495222071340) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211023) (lf 1004411581708681284) (lf 7584211023) (lf 7584211023))) (node (node (lf 95117487743109) (lf 3506557) (lf 1044936275599523896) (lf 95117487743109)) (node (lf 129753983303820) (lf 9298140877041540218896) (lf 129753983303820) (lf 129753983303820)) (node (lf 64327135158341) (lf 9297996781644673400884) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187076642734132) (lf 13959757832) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 46730922074131) (lf 878304192388087836) (lf 46730922074131) (lf 46730922074131)) (node (lf 134152768102548) (lf 116554675683352) (lf 134152768102548) (lf 134152768102548)) (node (lf 1826911) (lf 963883576398102606) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975724) (lf 1098955282677465100) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 85835946946058649289785356) (lf 107214463828020) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570810925) (lf 1080949680529866780) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040911047) (lf 516132) (lf 16040911047) (lf 16040911047)) (node (lf 3326229) (lf 13556596772) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7305658333200028598407) (lf 3391829) (lf 13960151096) (lf 7305658333200028598407)) (node (lf 57727112224777) (lf 6420169578360718196752) (lf 57727112224777) (lf 57727112224777)) (node (lf 182523896823820) (lf 954857684640202796) (lf 182523896823820) (lf 182523896823820)) (node (lf 13577380161132323242088) (lf 1062972120894373958) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301985295) (lf 756683904920084496) (lf 1098992670636671032) (lf 5301985295)) (node (lf 130853629149326) (lf 783718697226534936) (lf 130853629149326) (lf 130853629149326)) (node (lf 1745093) (lf 963869284357554228) (lf 1745093) (lf 1745093)) (node (lf 8121147495) (lf 1098953083654209544) (lf 8121147495) (lf 8121147495))) (node (node (lf 99516339626117) (lf 92363473551400) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953542185) (lf 7600815248872875294748) (lf 35737953542185) (lf 35737953542185)) (node (lf 843843) (lf 1135026961187078234) (lf 843843) (lf 843843)) (node (lf 2056439) (lf 7231871355800711905300) (lf 2056439) (lf 2056439))) (node (node (lf 270351) (lf 102265520914490) (lf 270351) (lf 270351)) (node (lf 614467) (lf 783718698434543656) (lf 614467) (lf 614467)) (node (lf 16175145191) (lf 14966636582) (lf 16175145191) (lf 16175145191)) (node (lf 3178789) (lf 1062950674377408548) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3227955) (lf 127557308317732) (lf 1335429)) (node (lf 4362346525) (lf 131954482479168) (lf 4362346525) (lf 4362346525)) (node (lf 15503909063) (lf 954855485616947240) (lf 15503909063) (lf 15503909063)) (node (lf 16846250155) (lf 13556768842) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033271307) (lf 3309923) (lf 13960265798) (lf 5033271307)) (node (lf 129205167038635) (lf 774698305040252944) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092566125265038) (lf 810743594733699118) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8255348851) (lf 7453115184498247565320) (lf 8255348851) (lf 8255348851))) (node (node (lf 114908697043081) (lf 107213926793240) (lf 1044949475913433156) (lf 114908697043081)) (node (lf 31339638579221) (lf 810743593928343576) (lf 31339638579221) (lf 31339638579221)) (node (lf 16577650839) (lf 1080966172667281466) (lf 16577650839) (lf 16577650839)) (node (lf 8255332443) (lf 909804095509135372) (lf 8255332443) (lf 8255332443))) (node (node (lf 31337759301641) (lf 963877534184423468) (lf 31337759301641) (lf 31337759301641)) (node (lf 94905178124558541550665754) (lf 810733699129049116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852597349) (lf 1004413776705437704) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 936849887495389204) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 1044926379994873894) (lf 4630585349)) (node (lf 1466531) (lf 1135024766928781398) (lf 1466531) (lf 1466531)) (node (lf 1908933) (lf 1080956277062631464) (lf 1908933) (lf 1908933)) (node (lf 132507057823917) (lf 122609506598962) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1140957189) (lf 3252619) (lf 134156257230956) (lf 1140957189)) (node (lf 59927477723173) (lf 837748701971038224) (lf 59927477723173) (lf 59927477723173)) (node (lf 133605361361107) (lf 954858786567913518) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528306159701) (lf 6789149491433807593480) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10134659219) (lf 131952334995480) (lf 8707809069770579001418) (lf 10134659219)) (node (lf 64325524299797) (lf 102261024309272) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003407855819) (lf 117654187327552) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025499227619436) (lf 828739301277106188) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12550643867) (lf 95668451147822) (lf 12550643867) (lf 12550643867)) (node (lf 33539064504349) (lf 1080949679992602652) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892455) (lf 882786897200971796) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 91263491948580) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764803079) (lf 3375437) (lf 945870282366271530) (lf 4764803079)) (node (lf 15503581351) (lf 810727101253746704) (lf 15503581351) (lf 15503581351)) (node (lf 129207314800843) (lf 8043591158634331406380) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 122609506746436) (lf 16175194347) (lf 16175194347))) (node (node (lf 702640716170477700) (lf 3408255) (lf 936856486981173304) (lf 702640716170477700)) (node (lf 61026049810471) (lf 756690501989793816) (lf 61026049810471) (lf 61026049810471)) (node (lf 1531270608053633044) (lf 981883680853590068) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 139104664461525) (lf 936846588155150344) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 46731190542357) (lf 963877533110681628) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416508055) (lf 1080983764853276696) (lf 12416508055) (lf 12416508055)) (node (lf 778319) (lf 1135020364117311566) (lf 778319) (lf 778319)) (node (lf 1056863) (lf 8707773006888699510796) (lf 1056863) (lf 1056863))) (node (node (lf 10478020865789331144716) (lf 107214464090164) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 95509714830349899516968988) (lf 6641602578033813061672) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15503777959) (lf 107758515421220) (lf 15503777959) (lf 15503777959)) (node (lf 3490073) (lf 15838576676) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13745036271621) (lf 3473751) (lf 134152767569976) (lf 13745036271621)) (node (lf 128105521160329) (lf 702640713149677584) (lf 128105521160329) (lf 128105521160329)) (node (lf 61028197556295) (lf 1080958476085624876) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657395039200723048) (lf 945866978798223434) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13892722831) (lf 810737552788455440) (lf 909834881834975292) (lf 13892722831)) (node (lf 11289920815357093109794) (lf 927833887449874456) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 14295802005) (lf 1080962874132398132) (lf 14295802005) (lf 14295802005)) (node (lf 16577781975) (lf 8560181037701221892104) (lf 16577781975) (lf 16577781975))) (node (node (lf 810733704834072708) (lf 963877533915988008) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524279119913) (lf 9297915703657241051164) (lf 66524279119913) (lf 66524279119913)) (node (lf 1925349) (lf 138546787582048) (lf 1925349) (lf 1925349)) (node (lf 1958111) (lf 97866467393556) (lf 1958111) (lf 1958111))) (node (node (lf 188431) (lf 107214866939962) (lf 188431) (lf 188431)) (node (lf 1663171) (lf 783718702192640040) (lf 1663171) (lf 1663171)) (node (lf 132506789388457) (lf 1004410480183771174) (lf 132506789388457) (lf 132506789388457)) (node (lf 3326245) (lf 13959135268) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335431) (lf 3178809) (lf 1099005860212703268) (lf 1335431)) (node (lf 6509830169) (lf 138549404860480) (lf 6509830169) (lf 6509830169)) (node (lf 118211393151111) (lf 1080956277062369320) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584194667) (lf 1827024) (lf 7584194667) (lf 7584194667))) (node (node (lf 10403029131) (lf 3309929) (lf 13960298570) (lf 10403029131)) (node (lf 8633913991695816810658) (lf 783705504295010320) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 132505178595473) (lf 837765192497971246) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577896691) (lf 7231790284410349322248) (lf 16577896691) (lf 16577896691))) (node (node (lf 936828446616682632) (lf 102265520603160) (lf 9003056050843736145988) (lf 936828446616682632)) (node (lf 64325524299827) (lf 95663954444312) (lf 64325524299827) (lf 64325524299827)) (node (lf 1794139) (lf 9298239979323086733370) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 6789167508031340363788) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330428900450345598996) (lf 1080958479508570156) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138001260109995) (lf 810733702887145500) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315693637) (lf 1062924286098661384) (lf 7315693637) (lf 7315693637)) (node (lf 3260675) (lf 909808493555843092) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483200005) (lf 3260741) (lf 9002893904764476096550) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 131954482479200) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638077577) (lf 9298239969427482083368) (lf 15638077577) (lf 15638077577)) (node (lf 9298240007368016167084) (lf 1004411580903374904) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 24740957888517) (lf 3449251) (lf 1098976173398392882) (lf 24740957888517)) (node (lf 11068532857727317475340) (lf 1080943082922835984) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 120410953375891) (lf 1135002771931267118) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528306045013) (lf 93467615510536) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12013723795) (lf 138551552344088) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025331) (lf 116553870213144) (lf 134702591025331) (lf 134702591025331)) (node (lf 14698586269) (lf 1135026961187029056) (lf 14698586269) (lf 14698586269)) (node (lf 14020102025498824900668) (lf 936849886958518284) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 12550627467) (lf 1080971124630487086) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860061) (lf 954848889352650780) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274535) (lf 909808494965243924) (lf 7047274535) (lf 7047274535)) (node (lf 3457297) (lf 1062940778772611108) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134560903) (lf 3359055) (lf 108863597101106) (lf 10134560903)) (node (lf 31338833174565) (lf 954842291477086224) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053955576127045770) (lf 9297969755648862617644) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943823) (lf 1062957271447494724) (lf 16040943823) (lf 16040943823))) (node (node (lf 774704907479523460) (lf 13086515224) (lf 9002893914660080746552) (lf 774704907479523460)) (node (lf 11142328850567594819598) (lf 837755296490422296) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14295916741) (lf 1135006070465888308) (lf 14295916741) (lf 14295916741)) (node (lf 1135041812513980628) (lf 936849886690082824) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 83417800140907063963435012) (lf 107212853477404) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16577355943) (lf 131949449314328) (lf 16577355943) (lf 16577355943)) (node (lf 193522637217886) (lf 1135023662652194900) (lf 193522637217886) (lf 193522637217886)) (node (lf 974959) (lf 1098992667683880972) (lf 974959) (lf 974959))) (node (node (lf 10537361549) (lf 1135014320561684532) (lf 10537361549) (lf 10537361549)) (node (lf 11806208975238779568160) (lf 7895981175048344272936) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 66527500754985) (lf 122609103093796) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440925) (lf 891810587452260388) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9740061028098481635332) (lf 3391835) (lf 1703996) (lf 9740061028098481635332)) (node (lf 1044936279962468488) (lf 6862945479326081286160) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12322920488879339945998) (lf 927836089292013612) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 141303419347177) (lf 127557308317791) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13892706439) (lf 107212047908880) (lf 1062957271447273532) (lf 13892706439)) (node (lf 12148170899) (lf 92367030124568) (lf 12148170899) (lf 12148170899)) (node (lf 16443416725) (lf 9298239976024551850036) (lf 16443416725) (lf 16443416725)) (node (lf 66528440295481) (lf 1062963870396416008) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 7822230220957683957892) (lf 107213658980392) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 66524816023577) (lf 7600833263271384809500) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925351) (lf 14966980671) (lf 1925351) (lf 1925351)) (node (lf 8658067569) (lf 108861583835156) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319067) (lf 116553870213155) (lf 1319067) (lf 1319067)) (node (lf 11953940565910645915652) (lf 7600869298665473605672) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925227) (lf 1099000915765919782) (lf 1925227) (lf 1925227)) (node (lf 3326247) (lf 909834881834975268) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597579) (lf 3178813) (lf 108862791794726) (lf 1597579)) (node (lf 10805813393) (lf 113256140750915) (lf 10805813393) (lf 10805813393)) (node (lf 1630405) (lf 927833890268758056) (lf 1630405) (lf 1630405)) (node (lf 68727060930605) (lf 15571083368) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624270987) (lf 3408241) (lf 14094565458) (lf 13624270987)) (node (lf 1417261) (lf 9297942718657935556624) (lf 1417261) (lf 1417261)) (node (lf 50033618231379) (lf 927837185984954414) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 828737101985251336) (lf 16577880275) (lf 16577880275))) (node (node (lf 1204243) (lf 4496818200) (lf 1098992671576195142) (lf 1204243)) (node (lf 33538930286629) (lf 98960341893144) (lf 33538930286629) (lf 33538930286629)) (node (lf 12765696389844703002650) (lf 1080977167783411776) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16846315707) (lf 108861046964236) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269787) (lf 810743601377476654) (lf 1269787) (lf 1269787)) (node (lf 137451504287898) (lf 7822257242551085383708) (lf 137451504287898) (lf 137451504287898)) (node (lf 6778560549) (lf 14966423564) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 936859783100186644) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3211591) (lf 8707908129171172032550) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 138551552344160) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107553867) (lf 783720899605282860) (lf 6107553867) (lf 6107553867)) (node (lf 1135039063399366828) (lf 111057050353724) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 86321394720907) (lf 3219847) (lf 9002920932959310135346) (lf 86321394720907)) (node (lf 11611226252) (lf 9298086833846011674640) (lf 11611226252) (lf 11611226252)) (node (lf 8929188018558074372242) (lf 837768491032854580) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434676557187077582389332) (lf 9127297032) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161436819) (lf 783715955829489692) (lf 14161436819) (lf 14161436819)) (node (lf 134152768102578) (lf 8053587992) (lf 134152768102578) (lf 134152768102578)) (node (lf 14631469212) (lf 131949449314368) (lf 14631469212) (lf 14631469212)) (node (lf 141304224719085) (lf 9002839847275296391180) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1286173) (lf 837768497676632116) (lf 1286173) (lf 1286173)) (node (lf 35738221912093) (lf 981870487116922908) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040927463) (lf 1062930883168428052) (lf 16040927463) (lf 16040927463)) (node (lf 3178773) (lf 12348489764) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355835527) (lf 3162451) (lf 12348522552) (lf 13355835527)) (node (lf 57728185999399) (lf 1080943082922508304) (lf 57728185999399) (lf 57728185999399)) (node (lf 5033730061) (lf 8855274919476792344620) (lf 5033730061) (lf 5033730061)) (node (lf 16040714415) (lf 122609506762822) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154255887) (lf 13087014947) (lf 8560199078488010473528) (lf 3154255887)) (node (lf 131403384971407) (lf 1080949679992307736) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443416787) (lf 927840487338524724) (lf 16443416787) (lf 16443416787)) (node (lf 9298262528114529304756) (lf 909801896486076424) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 83418980840616371656237060) (lf 774711505823563816) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 135252279705750) (lf 6420223628153316507676) (lf 135252279705750) (lf 135252279705750)) (node (lf 1585337444088922144) (lf 1080981565830070358) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105595) (lf 81367887282196) (lf 2105595) (lf 2105595))) (node (node (lf 10537312397) (lf 954865386523361338) (lf 10537312397) (lf 10537312397)) (node (lf 11806492703664705568800) (lf 774711502937882664) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282160193960349040680) (lf 122609640030244) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3440927) (lf 882806686598234148) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9731907719) (lf 3375457) (lf 16375513148) (lf 9731907719)) (node (lf 32438747504683) (lf 7895963147455695224848) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912858300559) (lf 9298113870836938735660) (lf 114912858300559) (lf 114912858300559)) (node (lf 9445818464107210014928) (lf 1062972121699680338) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10035172900632860393480) (lf 107212048171024) (lf 1098989367538040892) (lf 10035172900632860393480)) (node (lf 133602810945683) (lf 837764092583575576) (lf 133602810945683) (lf 133602810945683)) (node (lf 47834326425623) (lf 963872580610555962) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445950943288) (lf 6124985642184786214924) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1677910023) (lf 810742495423397932) (lf 1677910023) (lf 1677910023)) (node (lf 12416614568) (lf 774704905868115996) (lf 12416614568) (lf 12416614568)) (node (lf 1990891) (lf 122604673597448) (lf 1990891) (lf 1990891)) (node (lf 8658034785) (lf 127553281785876) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269911) (lf 117660831105088) (lf 1269911) (lf 1269911)) (node (lf 47834057990151) (lf 810740299956912168) (lf 47834057990151) (lf 47834057990151)) (node (lf 7181262891) (lf 114360618573866) (lf 7181262891) (lf 7181262891)) (node (lf 3326251) (lf 1098986069003108388) (lf 3326251) (lf 3326251)))))))
set_option maxRecDepth 524288 in
private def p36677 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48ee07a80f100490fde1f183f6a47315ec00c8252a46f15243c3855aa28306dc8a050358f0e053c4b191cb24613da61d4922a897f0fc425f4f679ece3da426690349ecf132c2638f66a46b0efc915523381da05e2918c20f0752068c0e5522f81d2081a916c77f12c6084444581cb0fb720c43ed522b843a484a24fc1a70e26127c28f52298e360e72913d1c30391157e2a4855ea44b19443278588a44715243bf855b0dfa488644188b5916e22d24b1c5490422156a485c96312160ddc4b4496386f20dd4490493b927625a44b889630752484a90fc5c50be9487602c803f01153d4622e84631ea1486e4068832a4330f8c01c815b0ff60fda25fc6a7097d4846908895aa40348045d88ba5074e2dfa81ec1ad0186078281bc7890c621d1a7b5cf6b207a132481b50a9a11a3e0c26490a8897f04fc25f497792ee24d40398904a42f1e248d392050b1148564bb8a1506e624d2909c5490f0e156c8d987a2a42328541d489eea41f0fbc3088588a403480463883a918c12b2e5a98c3100e62b2a3ffc8230ffd483609a84c0a417005404552098aa61452903c5510aa612ea902c5cd0b921dc2901c28707390bc611482f0a4030ecc1df8d04a3ff0acc78351fd87e204d425f51fb8e360e7a8d3c789234d47e61f884be908f225c3d4c87d0f51201e4238806a3ef037c16b51f58e360e828f9c611014a0a6a8f8c7750d6a1cca8f7c21f019204628f6c5910bc147ae32e86590b1147a6113808d0509479e2c883f6a3571ddc3994887844e024c142483990fa20e23e2c87d0f891fee41d87c790461f1a3eac7870752083c0d383d310fe220444388cd118a222440c87d5105a46ac0e5913705da050c1b283408fe705540e547b784361e0c32483d501be0e0443f8885119a228c40387b71142479416b8103020a19b433785b7009a02342fd82850ff622bc3f98240a3cb19241ea80df05a9478e46188c5113d0f763bc83d1043a0f041ee4efd8ef60f6a2aec5490f061572177c0c901863bf402e80248503089c349838305de203c14042838b3217ec113808d23160a0c3fc87e6a3c30fb42aa85530835477e144828b08b1203645e880c823b188430e8c88822f04740fd8116a3bb04fc26151db8f4e20d28d7c3d1235d47661f6805f01f2106a8ebc02522a20c141af51d5813611528e9c5530c7e00940d58206a3a320948e7c8cd100d47362a4855d0392472e44091c9918a1f528dfc7170e2a1622894cfc92042096476340d78c121982069c0d30016035a129c22b04a5444604d84569eab428c22e90969e9b3d3488891bf22113d367a6845f08ba3d527a6d12908c63d328e3c60d08ae114c00e871d0b1147162d185f4a38707b408151c1834a14828dfc46108ba3d228dec6490cdd12362aa80f9091946ee04d8458a37316843028638a36f03b408b51b58a9208748d7855d236720b48d8c889110d46be10e83dea35b010c8af8024a3571c4c0d3838ea3531c8c8d3c64f0ee146962a887250ee1468e18e84cd024605728d0c5930471467e2de8053080d467612c919b846e466603a88bf8fd21e9e45f87a6a32f19543425195865a0abc11d519384461f9c419889304720fdc35c85e0a3231c6c3b8518f84ce08da8c6c78f1065462e1118033056208ea8c4c223065a0a8411d5187819a074c0ec82068f331e6445586c4a30b1bcc0c5835ea30716142b883f8a30319dc3398770a2ff1a943928306a2fb132c092815ca2f708448bcc1f50ab61f74466887ea2ef05748bac7eb0f87226c3e1517383021ba40cd870522e31f3c44488b8a2df13c40b9516d83f607e4174876d06c105e632a82e882e705e40068172a2d70264066468987de45aa341c6830ec61a228b5c611014a115a8b4c7230739459e2c486610d321dc28afc131025e081a3f8d15f0fe1123632f848ca2cb155432f84909dfb074c0ec80c3040e04bc11580cf004a074c0ec8efc8fef1554246479f8f3e1fda8b1c7f5108721f44214847919a227241ec8bd108d1e3e3c7883ca2c320f48afc8bd1125214e451885289f30fac27c515ba2b600b42168fc88ff322f43fc4849907e2122431c79910c545762da8404912b17843c9c793112920463cc8810907f1e4c41f515b805e00b47e144f98b5613e41fc5159917a1fc240bc7f1117a205a407c80f115e1fea8abc10722ab22148a9c8a30f6d18fe0c28189004918ee31f856f0c7545460c381830049453e06f8104a29b189405a8468a2971a142d0868683e307c40f6870d07221cd440c88cd11811e8e1e883dc8f4319243c1854b01be086c2ae887f110a1e8c3d088750f6e2284290810308c219b2370c07d0106009236dc6e10ae21b6a8a4cf15056241228a3cf071f9e0aac7dc50e1835a06c422c50cda28e438423190cca28f118422f90d4a2870fbc1f5914321fa451623190eea287118422f90f6a1931d940ea81db040d08de11182369fd33fa485990c91fe60c3485b51418ebe0a341d04fe99fd20c8c185831f1fb544f689e8323063e3f4289fc1af073d432618883271fa942ce8648fe99fd20c5c1968fd29fd33fa418990b2a27b3efc196906ea1933f74858831b219144ee1b4836b12693bf603082069d2701141fc4177808605da742d13b1d0a00a40168efc9d0b44ec74980331d0944ee0158031006e3a1a89cc2a9055e3ee289bc21d07b5) (ReplayFast.packedGroup 6 0x1e1496c530b85c60ba432c829aa61307b49715307834607348e488810ab14c1611c93038fde20ea980d1550abd4bfe8e787b0a5fb1c4c21f8520a5f70a2c30952f98106031c08b52f581da0d9497a8243010609c297bd29503354bd61b2824305c60ba4144876d25e745441b052f181ce11e2977c7250a654bb62f98686a5d718bc2c452e9818e030401252a18c8e4a82973c0df25c54b9602180cea5c71e8c9558102a5c303ac08d52df8c924b6296ec0ed25b70a1c17352d9a55e4b5e94c866ca56b18743bb81a50e1610fc39a92b50a411f5e3eb87cb032d4b5639a92d38fb623228daccdf0be646d2968c089022d4b3e2f98682a59b03bc08d52cb834e1c4c1c852c9834e1482963c27d05854b1607691ee99cf0164129449f893e339a961c0ef091e1a1c215c42b02354b063bc862524f5470e8e181cca56733549598bfea57f171412952bd8302066a95dc64708ed4ae61008114a56f1c2c29052b59046231a959cb2906fe0dcc83352b18436191c460d2970cd907c6386873503e223048e782d48ce31024245466b8ce21d3433552af841e4ab63c287a2a5571ee441652a981da0b9a953c7870f454a962af91b110154a2e076928aa54746cc2af52a181c211da94fc89b0cdd4a760d181cca537026c06a51cb839a472c2af5299905e229a94bd2910abd4a563e7882c880f101c0828c9301b2038414382e70cbe337a949c6470cdd4a468d888a4a51f215c3d8528d81da0a1c945c65505cd4a2632f82e6a50f193416b52858f8e1f82941c0a92503185416147bb820a1eec337527f90c620da93ec45f1ff149ee2af92798e6a49de4488880a4eb49a48aa8104a4e709847e65271905a46c4935526f90721f7a3ffc7ff0fc149b6836906108c63c62922c05500ae081a90bc79b0fbd48562d085f4a2af455c93451ff820619b43ddc7bb114d47de329848ea3cf004c04551df8b36493a8e6c5a1243d471e329867ea3831c2c45551b58ca61a1a8d3cfc30b363f428d1c7790abd46862638f74903b20743bc919da362157a8c9c4990d05462632a82e4a30f04fc3538306a2f71ccc2ca8734a2bb08ac90b42ef80860bba8a7c59b232544de02191869dfb15248bd490b84224732140c3170501234e016919c91a308ac922455b8efe156a467c3d12369127e2a5849e919b00bc8f348cb8e2e469a462c90b2429230e15791fe917b0f548fb48b787a23bf2141c2b1050522be1f791de9157152c8e048a387ca4572450c59d2311222611191a090fb0fbc8e3487b8072468a119c22304650f7e1e883de85ab0f5416a4285844e0a12226c3e70899101e10c914e88030f94200424187ca101a112c225048108fe112823e85af0f5416b42d187aa0b4216cc3d505b10b4e1ea82d28473088c11c4235844608d211dc22304750bce11482f290630f4489b43db87a20f6a1ecc3d107b10f5e1e883d689530fa4254440387ca100a202c3e5080912961f484a4895b0fa425644a787d2129a28ec54b0a3914862a5852088ef153c23b451b8a96146a3e8c8310fa120be418882e8f7720c43dd41f5911207d23ecc8890fb12156444885490bb222442e4823911221ea3dcc8890f711f3e44487ce800f208c00347ef90461fba3d5c8230f551e6e43e879a8f5f21f43d7486590fa219244dc8a31141216e451885a900b228c4024869916e21a240ac8b7102921b645b886c912323144614877918a21da433c8c510cd214646288509037231440d4803918a200a3f1c8cd0fc51e76466879c825b23340964875919a21d2435c8cd10d5215e46688569033233440c488f913622aa410c89b104106a645781a88ad722f42b5478d917a1e3242fc8bd10bd1d76469875c911b233c3ae47e591a21d723f1c8cb0eb915ae446856a8fc322442b547df911e15aa0fac7e303e91f763f081f48fa31f940fa47bd8fbe07d23cec7dd03e906a63e881a8825b1ef409640078f3a001a3cdc79b000d1e5e3cb80068f2b1e5400347918f22001a3c6c78d000d46561118595232913d602384f507f10e4e1e98392871f0f4c1c7439187a60e4228fc54b0a3d14062a685008a07153428144758a9e11d2239c54f08e511e62a7847889570fa425545578a92155a2acc5490ab1490e1f59242a4d7087491b4e9387d63a4a907c22d241d48361f8920ca4d3086c2ae51af8f0e46ba443c5ff110d47561f791d4a3bb1a9c8ee51bb87de46ea8c5c599231545fe117917ea2230fbc888519f87ca467a8c1c045230512462aa8490852b08b414a4299845a0a6214bc22d052d0fe61f583f888b70fbc22d445587de1152229c3ef08a5122e2aa848a89131554244448f8aaa123a25dc3f109750a6e116829a89870fc426144bd87e212f2288c5530a210c1e1178306853b08b414e441b87da106a22bc3ef08ad11661f7845889830fc426045338aa214ca870c3ef21c148f61f6923ca40f0fc490351f3845a47ca27cc04709f1499e7e884cd1f8549962168116a4c71954343526182360174129525f832e497644187cb916e1f2a92dc1ed038d49662938206a4af00e41fb52558ff60fda438c88910e1494e32a8680a4a30a1c1cd524f8d8649361fb924b907222b27b5c12324313d9e7b38f6aa49313ac0b952478f8a22b2922c05d2476094a921c5a907f14906313862d0b1148fe3b882e1040d48f603285cf0835)) (q (ReplayFast.packedGroup 6 0x10e43434cf5a5ee0f7a678c0452485335601f924500493316922808a98ab49dc2af4b9781ce09f494049d58402046a4e9c7cb119f20a41ef449f8c621a12203c407119e087c24f89d513a6385c83b8b9718aa33541e083a719f233140d7871b073e47d467880bf018a46d414c80ed0236081c9228137004933c638d81af073e087c08b81e10a7600fc649c13302e92e5e20388cf093e03245cb8116919f4de44678cf0972f022495948cf893e4acc203937719aa1e1c5cb93750abe221444d88812392233c1b2937326fa03041d48cc50e36127c4ea89d326b2324c9bf938119ea18c496753839eaa42129c0c6490cde174c13d537f8dc206cc180839ea6fb2e5c24f8f23038a49247bd5379a6f231529bdc56f0afe1b729bccb97093e41dc1df8cd4a6ef2e5c9bb8cf8a6cb0a349b25377893e41dc1e18cd4a6eb083c66a5373893e41da9b8c86d11054a3e9478476a6df1034247536d9f760abc828536b829e07229a2c55f26874554997532990ee2202981c07302094a963d181cd16531f644164aab81c2040a203caab093e27544e98cd5080e315470b9077077e0f041d38b9719f233140d7871b23ea47ec5948099236a0a6495286550f12465c34387710d42170492052a5893e101c62a8cd5155641dc1df8b97074e33140d783c119f247d459491b5013233d40688621004e00f4022804321463f2476390851ef618e42cf85a10b4e42848528267111213348e8d30307ed46d63038ceda1460abc7e44b29893e315405a8f22880f2aac594840719e1337e30e9338880f101c06180cb01524d0c994440799e2127c83b8cd5080e324c9968cc5075633e491b8cf5093e49a429c887f19da21d438981a725fa148466f843d0919101e66a8787093e3c8c9a180df23a233d420387890c621a14162864104fa4a9416a4407893e3c8c9a191d119ea33543c3907719f20eac662855f119e21fc442836510ae454c2039345256601a424f8f23259e18bc9b591b4a68b127c9a28f7aa36b037c24f84f5210a117c9a591b4a6d719dc13d52378f1218c48cb4b29972e335424f907707860ea467c8cc51652324c14391f5040206ec0db82e719da196432f845b19be10fc84b4b299556335459480a926864cbc8a98885246e33c296dc76925b52ca624f8b9701663c8a24fc49f09322ca29b4c86b10fe157a9b3c24d26cb0c040125363835606b4370535b850e47d29acc0ed13aa274c0549335198a4b74143876905c60e8412281b325d1474e06291d2a64309f497ac1a326412ffe034819a965333c4594821d19a92ca624f8cf519e21e0c5948c550c424a5c9ad4b29893e33d46788cd50f0627544e988cf26b2324c97a8bff06e62ca29aec1ab035a00929acc49f26b219243c1849f0abe233c43f8885239e226c336866f0c2a4d729b0c61505814d660739358a6bf06cc103535d8ba60d9416a82d704fa08f412f82c517fe043c13c535b8cda191c9acc49519bd4c861db93208fbb454c3ee535790ee21629a9c89d0cd94d3e0d791f4a6271dec1e09312a65b0a1c15f532999aa1e1c4ea89d303ae07742af888522a6040c06c80e119be1554986d151040d127e9868cf1093e33543c38aab2686157c4429153265a040a986caab26524c32995c27f20854ca6994849f15564d0c9958c93015233c466a921326a64d3a9aac45f21154d4e32a8cd513aa274c1d58cc5035e0a1c92882c505ca0e8435286290c5e093c2c4534f99f218c4164532b81522aac06f8cf12652127c66a87872686157c43f8857269e33e429c932aa6a31bac3b8534f95564d0c06f8cf12652127c66a87870abe22148a9810500d221fc42b91cf119e0d9490983ab198a06bc1648679269e1c941d0827d05a209ec12e8bfea69f2aac06f932b99da4cac9a6c43f2697193423b53498e3e0e7c9a3c6a10ee14a0632682d4893f33c4555934319ea4a043c1849f0936197c07c82e91652157c121888517fe454c0398106a68b064c594449f9556127c986c0b518a9127e5559343250233d467893290936197c07c82e725b63314986849f19f133962f088af8f261fa224fc0f90cbe14ec29c926919ca33b4457887f092221d4204849ea61b1874386930d07563352992c1af26494d0e10c8cd4a5034a0464953418c1e0a7299fc72307414a0667a8aab01be33c43c18cd523a2040c99c92e70f6218548e791e504fa0aa41608c54a3a333543c1864901524a0462a91d10cda227445391cf105e479415392a6a3a30acc15592a723a24792940c7830abe192443f8885239e226c8f2866d04fa4a0299ec78d26771f9c11d533981be19248ff5337850e4b6c10091f4a66b068c1d481cca6670f0c3bd87a2a51f4a3c0815331a2a622142ac5329972e33c455580b3041a4ca466a87870abe22148a9932f1926195410687870abe22148a9932f1926484c08183bf0752036462a92db19894cbe06f8102a65b0384995c49319bd4ca65cb8cf1155602cc1068cf5093649a4442915319aa484c08183bf0752036406f8c55198a324c32f92daa64f221444d915310fe473c06f8649237a22f41308104a64b0a1c96d93238ed20e82990c70d07214c7e3038296a63b02a4234531b8ef64c663d193178e6a4c564488826a627086405a92e2a623090c1b0820502f14c3e8d88556a4bb157c92e819aa61b1e0c93c9268a5b3) (q (ReplayFast.packedGroup 6 0x154c2a891dcaa1b011c2778174a48f491c362550b86be0d8417c824b0b114a060739280aa13540c2af550789321a1aa82c1250d22485a94fd29f07bd540e948866eaa031e141ec529fa53e20aaa7fd3150e6553f62a9855129f1481e34d9206a9f7078429f54f9826a12f28eec3f123b953de1988238a9eb15442aa93098c0a114a39bc7790e6d4a96059820d0eee0f0c98492a4a9e71c940dd83a0a9e30f0c1db8b2ca6331dec38593189e033c047bc845f1ee953be38094eda442157aa75c22b04e553a6249848ea9cf1524359855b24421c028c8c78923214ae60fb92b8a9cb014c11f54e3885e09eaa70c6070c71537e3028456a9bb0a642bb8252a9b7184422c54d980d602f2a6bc53d03621512a6ac53d0a8a534e0d88532a9a316d40278404a99f16dc9cd45e18b6a1782a66c7670ec2532e3688746a9931bcc9ea54c7807608eaa62c033005a3a32146c28d036e0e6aa61c12b06260bcca5b823a902300dc1c18123050a1ff43fc88110fce0bcc2b1823aa75b0ce49d654c180360352a5fc523241952f645d8700a977006c06854b98b3a1a4c11c82f1296f20343f354b5841e4a92a59c12b0d2a12aa36fc7450b4e1b7aa58c3ab188d22ee41788baa95f08541ef54ad8f021c0445d882f07bd52ae3c083dea953493436254a78ade15fc36b54a586ca0cfa3cfc79f1075528e3c687bea943064c90c549f80260342a4ec00d0036033a361c6fb0d85526e1588236a93301d442385dea92f16d42ef54958d3647e2a49c03b23a208da8edc02f07ee476c03a54918b360c9ca33c03b28cd523e16482bf0c0e0a72a46c8430fbd522e3cc88408fff17fc3ff8886a91315dc31e54878f5251c2a42c5770c69520e42d886ea90313ec28a547f8b4e1b5c2bf8634a8fb45c40cb547ba832201c45e54798cc6177aa3bc605222151d62d387450dad51ce29184ba9ed713347b55469807651a411c5471809e01daa37c4c50a2951b637d8406a80f00dc0c98263280d51ae2bf86d8a8d31fa43c991eca8cf474411c5465a4de0fdaa31c04f032601daa30c29d0581517e04c829ca51f00bc231845d0b6a013c3f387ed0fd21e3c3d48793114601dc03a85df04260384332928ea8bb1844052829ca8b717ec2b554598b26339444447a1834e1c4c3d05457917e01daa2ac54f01ce07d2a29c83f0f2151463cd87eca89f18148dd544d8026033aa25c5a509e9512623d8688a88f16d420054458a4646eaa0fc5ab283d51062d59440a8871a6c36b544189e63a4aa1fc6050c694b1e05492c6a87b125c08d48138d26048c1788813101a1f14454815b06ee1b0aa1dc15b248e1b0aa1cc3a9198d50de1c185fb23d150d62d186dc82ef077c0bb54338e8a1b6aa18c5a9283d50be5c78b8d07562e62a16c099052950ae2da804f048150a601b815b22ea08e28f6c5b523d9509e28291fca84b04d40ba54238b5613b4a0f5421911e1faaa0fc04107f1507634986c2a8371a6c90654198c9219b28fbc49723ed505e1de88b6a82b0f4c38687e2a5c708649715413845a08ac1725411897214429a3c6a5268d503e3868734a6b3009491d9358848f0b9c174828b048e1622a06c6070c694d2e073934aa8171d843b68680a8131ba40c08502a713086c07093890abd501e03b88bf047150160c094038efe500610b93ff832e4ff63e588830abd4e163bc9384a7f703a40758024a5574aac1ef438f83461c341c753f98de20d8a9fbc21b15554fd60c086e90a014fce3f787e0a7e3098c7e653ef8b3e0fda9f6d2770e6d4b561db92d4a7d73af483582671f7d4fa64418885116a226c38287570ccd4f9e09c8024a7cb454401282f706bd4f8e17d839ea35b026411691aca7c3026406a53dba7b6047464253df886609ea9eec211034a472a9edc11d0c4a35b29ecc6b324454a4e2ed9292a7af187c39b53d5831614429e9c70b24f54f4610b819aa79f1ba438041ab8356078209cc13d0272081a9e6c6210c3a32329e5cb0d0c3a2c229e4c6250c422d629e3c16b03c14f163bf93c3842e49729e0c009002603529dfc215077a1dec1b483daa77b06bc103536f81ee194c9b753bb835e0e829dcc75f0e3e1c8c8a58588a76f197c07c848e8d7f492c35f53b59f823c6c1519042a54f0e9c13f92ca903709fc1d38713034e4a9c1c8c3911036209a9d9c099100b181c14c48018c920e9c13f82b9100220148e7882b05aa079c95653b1843a4a9a964c71325914ebe0d791faa75b1a7436e53ab843247943c291cf104a0f7a66fc20d0eee02cc66f53538fc64d4a8e1c20d0f721f648e153a781664e9a9d4c0e1274f08349d2d1a327474554081535b835e4d6a9d0c0f5049a0ba23eec7dd02054e7e10d9301020945e62a4818122f14e762d386d8a7370134112537f8cbe4dfa9ccc2e3272f08141b15395884212429c9c14d0416072a9c8c21123454e3e3858734a71b4c9c3db47d78fae07429c5c18306b54e2623b938790b622129c2c55f24ee1cca0f8c27f03e149ee3bc927aa70348ec174537f81f20ba29bec1ef02094de624691f323694dde00a816ea6eb0c1c1af5373836a081a97bc7610ec64bda969d2d30399202640d8808a5ab068c38692d5039945ae021916a819b010c066535985120b9a944c24305ca0b8c3b69288a5ef090c959c2e9251308141b05245850e46d607c928899f3) (ReplayFast.packedGroup 6 0x504c9ac4247a3d6091a9dcc769277145e610b9178a6cf08bc9b351d78b0a475a361c58f0d8552e618d94b8a9cf1dd4a73528f8b2e4a3aa3dc64928f551a62c89468a80f0c94a0353d78eee4f5a96fc78525bd4b9e10c92e6a94316fca5053dd82764f728bbc21b22ed15a62c98568a93700cca4d4de7806e379aaa7c59124ad51561ea9454a86f0aa4a1b534d81ce4d3297ec1a725f9553610c932eaa97086c909455b8a92156aa31c18728c5249e3798926aa930efc957518f805a463a3b2d4410ec9533e13094cea9d3194ca7454c580765312a08c6eb28210e3e1db838ea84f136ca135333841e4cca466c3e3119920c63c38830a7670af49d9541b89ca506a8fbc0ef23ed4dbe249936eaa8f07dc1008118aa8b5514aa389f107522572aa3c3ab07862512aa2c9d9142e0edc4a44df1899637c2aa1c52308b153661f3808f29b21e32aa0d30b052954fe01f8174aa7b16fc2e08770aa771a7419b86dcaa730a1ca7955378132025417344798abe4e1c23c53ed8f0618749f69390aa67006c006811103ba033aa7ac76d0ed21aa491254a18c0216842c4547980be081aa31c24906c1516e9f593f184d24fc223ac0e108e9507e10f80eb040d4f761019347060d4f562aa80ef040d4dce10a8196a6d308ac1f685cf237d249e26c93d4924b24944938588a66b087410a8b52a60b4c1499a8ccb029a2cda99ac155029e2c7a982cad9171e054c5d5524f874a0ea45c952078c22029429c8458a3c3195c2c4517781be4e8c93451578c3e1ddc3364e6781c2191c23c4e63814614ac22c4e3d81320a6a71bc55126e538ce38d82f5073e07fc1ad4e298422072a711c211039937de10793349be71dfc9e74df1806e0cc49234def8efe085c9b493f49bdb0af40684deb806e45dc11c4de99c1210b470b4de7864a08e26e2c4f10a2936663bf93dc9b171a4c1784d81898a48226bad4d11ae7210c3f64cd98056518a3dec5530aaa383491e8de68ed716ac74945d7a8f2126a2b3c5670b6a16dc2d78df71b8a0cb46f68e3c8b5f13a490445678b6a159c719456984ce08e22b3c5b50b6e1dac2b384c5099a13246fb92071bdd159e3b580390b6a16dc6c08d730b6615842b285670ad216bc2a985470aaa175c6fb83f7106620ec42f87c71aea48f48f084290096362c6cc8de923ba0cdc6f78125095612a490c815d0f1a06940c085030322336407187bc9aeb1dac01c85611b0216d42db83f7106620342b28d751be1366601c83f71066203471b4d75869238a22ebc76b0072175c6e24d738aa615546ba923d1ae5175e2b085650bad1dae2da85b70ac215946d58dc50ed6366401d8def1bee131c2ebd24f07ee175c9824dc1a84208e26d3c7a70f8136062db85b51bd615846c091dd1b4e362c6e08def1c66049426494a09bdf154c2aa8df3247a398a6e0cdc11b55369e6c091dd0b6a10a47318dc11b4e399c71185b71bd615842188def23a2388c2b08dc504ca08e266cc55509d23362733c5b50b6e131426484cb1bde507c6fb4e23807210c46f74d819b82369c6c080371b8936066e28dc11b4e16dc2da8deb0ac216bc2a9855504ca08e43f687a91cce48f42148d810326388a733c5b70b6a37ac132856104721f9c4068dc11b4e1594714ce291c6f048c1784e23a3c2012c03b4d8b8aa615546c5923d1b0137060a18dc11c4538ce6f7841f085a397a711cdc50b6e16d46f585610aca154c6fb86fb0a2a13142778def0076493a6f6c5530aaa48f46f64deb8aa6155471b923d1bd5380e8ac87a49bf715fc2b8863c9b8b154c2aa8dc49beb026414c4de38f5621126e0cdab1b3313c490447ad83be1544275853e8bef086c8ab44f5844e1634a2d44c3832e4a541ed40bd9c4653d405e8daa88b7137c90340bd89ea378c7118e1f2a6637eca9b8dc108b602f42618e7e88b7154c2aa85b70b6a399a05ec0bd08b6380c2c982230aa2155471985f708a502f6046845b1c0600cc2c985510aaa1eb43f382372a4a463c12a825b061236646fa803f243a03f405e81bf08aa47a600d816e9c670fa43fc856b23d21a5434883811c66548c741553789ea36aa469c04d11a513d671185510aaa114c2b7846309ea38226fdce2308b637ea701c2b10546380aa99d4f51c4554c6099816e9c4754c47118dab29f654cc7045535886a044aa99c45f1c2154c62308e10847f16dc0268261047d463e2c9918eaa5f164c11b4e679cce48f46fa4dd38c0e0a6a6e2c5b70b6a371491e8dd28dbf1a7427b83390dbd54b61f484c7119949c65e98e69843a1e1c93883de9c8f139c0fe4db589ce14fa6d3c5530aaa16dc2da8da7247a36d26f7c5530aaa16dc2da8def247a391a6fbc5530aaa37dc91e8e68aa5704cc1835529808e490aa93d2910cd954962c980330475548e34e813306720c1aa63c59f298d54862a8855523a92e460e28b90aa3f014c2de8404a48f1a44923917c8ecb011427392430ec91e5e4318796aa3b085c3bf855f2a3748843825513837e544aa8cc4eb0a791ef643687bca9fb13ac904517386f245ca3b5c4db29f91d963b587650aa21d1c29e47998f3220daa44c56d2911545e2cd9218a9f716a427a41fd83fa080c2a894fa8987154c2a8855508aa114c00d857f0985116e2a88555014a184422d55158d3a0c1aa89c7270a8154463a6855eaa1f038c072878ca3bb)))) (q (q (ReplayFast.packedGroup 6 0xfb48f5822b045e0d8ab4ac6590cba1db41f8963b23d608ac1b15693930a4892b48c20f07760f6ab47c7450c795a361158270ad1717cc13d56898436157ab43d4f30a7d5a161b595c6ad0710e408b56818af215fc330567f829a0eecada488d8a9e4bf4389888cab6b082c1ed8829105a1f2c3ec95b4acfb0da42034b7396e62dc41d48c4496e70eec1d28b72acf706bcb33567986be0d740c38252acef461428a5675836e0a62b39c3fd242d59c6102811aacdf081408c54bd86ee4efc35a94bcacdb463c6b9942aacd7108428856698b021982b33c769277659740f047f383460ebc3f9416f808605bab32c1af2cc70bd41cf56518da65942b30c08904f1597e115822f06b959763058df4acb7488438156518ed21d8cb2856598416157c44188810f964724adad5b5032d595e8f8855e911b21dc44656558b7e17d2b29c08904f559463a3964f8c0218e28f0c65b23c1593617e839eac971dd43598700ac83062cb2094c89e8b43f47a290f6ac93004400f80d4ac8f1dbc8af8170ac8b0f245ba44c3842a130ab21c6ab279d59063538362898705341dd84c2ac7f010c0b8563d8ed21d8c3a3563b845e0fc43538588a2db090c8b65639886609d2b1bc90d121e16224cdc999133616224cac993132a1622b1ac2f906bd58ce181839eac6306046f793cf09964ffab17c713034e147a581c22d045655ca1ffc2170ab6220c43687cb0dd2060428193c5032e0ffc0158074833b054c2ed877d0d7206723a5cb7915fa2c0c0aa8ad08e0f1a6c36e47038e0e1d2c381562d8dd21c12b0ad615195158ae3bc8556ac4f0f1cb13562981f6081a951c3bd254622dab13c77f0d6a155c8f8c883110222d444887010ea247c2b12c09d053131ae6368c6518d6085c2ad9623a70e4d32b10d1f90a65587e63a8c5d1902587697e9357a6ae4d32b0dc53303fe1442b0cc153029e2e0ab0bc8810176472494e5615994e1acc65046bd8d7a101ab09c0090026087c06a56118a2648f262acc55281d57be45a88912bdd580e35a9602ab3b0ddcace55ef8d6a57bab07c4d50a65583614c809d0225582e3bc93c2ac1358241bb836b15f958265808371188d37ae0928deaac0f0f0c5bd5605893217b434156038eea312a930cce724c1312e10b8c4aaba302ec1e295d0839f053c0e755fd86fa57f2a3ed47d0e01580621a827aa6634cc407f525fa4be1562aefc14d06e21dfcaef93feabff0bd453b55fd85ea4612afdc18b06c557e629984d50a89338e67395970875312e62a87368fe31fc49854bb998962ee45ca4c4b829a053c6714bb982a62ee25bccc4b16f22dc2625c14d029e312aafbc06904e957d61218272abe7085c1098a82abe3013ca158de39bc601d2af7c7310ea21c02af6c14d032d57ae17a8344ab3706ccacd839eabd30f0cac655e786fa0d1aaf2c2432bc70df413955e185ea47eaaefc1eb1215577617a95dba3f657660ff83628f4f01d43c8c7a70f214a7610883b32539561e0a79586abaf0ee4ac655d58f06155a916c3b32459574e1e28baeaba305340e755cf8b6a5162423c04f108e525aae6c76f0eda0d8cae5c395040d57262048660a19b1e1c9e14f3d8276081a79ad0cd1e7a3cc422e8f34ab8f0eecac655c5987a0ddc57d55c3837606cc2605171833645c438055c183160d82adfc03b047156f68aa80fea9cb16f4a7255bb841e56e61e188b6ab6f21dc413538f834a4b4c9c7530f8cce4c3c45254cb90ea4bf20e7c1cf03c607420f2c7690ec6532a0cec70711721f3c0ccc19d03ca0662916c1a3245956d60f581caa3b348f48ec82e2ab672cf41b88d3eab630de459e500b81360342789cffd1e26117c805559780ca094a3f8c0f12b2d08fe2db823f0f2b1fc42ef41a98d6a53ba0a8c6b50eea03842a782130e0222e445887cf10ba07d4a0a87e3032e066c23b812101221c2c0a6815100d606a43ca558b985e562c60b55af8f4a01d2ad6c0d5022d0cce0a986b9066556ae3ba86b50e0156a602c805706c5569e3bf95a5842e157aad1c36917a51fd63fa8843233d3a9622e8ea4a003118423b4ff59fea117480055a1809e476aacfd50f1151567610a958aab3704dc10355998c3a315aacbc09905c556560cb81eb038d564e2db85deab23457c0b7557faafe563e1028112ab1b49ac8d98830ab171e1c9518830908f211c03a55898cbe126aac3c1a31215561624a811aab0737bc62647d7829a082c3eb4b7982a62de2ac0c47d0d1155fe2b7856d2232044c9ea80ed0cc155f6092878caaf70cd40f05579837614caabbc4cd23b555d630e8be0aae703b41715571910a226c333556f85ba1982a58d4b118c755bc1de83a518c555be62c83b118e555b65e98be107562f42ab5cf4308ba3d027fbc0ed043e046a787cf0f1fee11847864f0f88c611747874f4588be3d12ab4c09901a1528ea51815ca2631254330511983ee08040894f59a23244c422f8f58aacf0e849dd81b701a952c662b94b11889380e017804d047e380c03a5565821e558e01e80d0aac3087c0f04c3797ba189461b555f88fa4442aaecc1b076a300aaadc1812785554e2b7856d2aa5556660d83cb16c9555e10f8112aaab048c6c5555385ba094c0098298aaa30b7414b42ef84560bba8a7c3e3229d491e2659246a9871a54a614811862a20423ffc3e70ffd204e1948812a6b3) (ReplayFast.packedGroup 6 0xce49d7530fadca5b22881d30f220631b46338c592b0e2c02881c621220623041d98d00a61f2eb4bcc8b74a4b35bb4b0b43d78ede062c92c94c8816f0c24320876d07ae48044128827105648ac8e788031136321c6b58621016d3e3e98785d32dfa1e041be8f8f06ee2b74bcc8ad09f1f438c7348f8f219e13245db530f8f0256d41bb8add261e2b42adac7812ed20f7a67fc78116fa48ac6a98b51190a56d45e04c5f8dd233fa5becc5f16fa0e9c5d1579b801e007406a57998c422302bcbccb31a1e352c642827f25015e4610e978b842a24aab69cd3f0c4231c2b1ccb3d2da62eba898d1312f225e2c15f82dd011258e48db57958f0a0f7abc9cf270df63caabc8d1312f160af41219572aa17542c28a578ba262180432a86390b425792a5cc12329715b1e3c2866ca34313ac1a35131a26219ccbc54f7da3423df2948d2910cd5542eb0d853ea263542c04486012d8e44c2bc7c13302e15e36a228510aa175bc4300876d2f1a18cc04496712a155e3630086390b425e2e04496b4a45b31bc5d7922d1a050bf617e9674ac2f31bc5d796171a055e1e3c188c09003082c9b54669af0e2e841d38b7a856b1e1433440b7996a321c6b58bc31a221e14334827f10020b4c15a80b70b6e516262fc3bf0752317abc3c3bf075231725a6c43b2b921452597cb17160e2d349538b2eaa170df4b2f950aaceb48a4b3a91fa822b07e4102811487af5e141eb83652d6248049d892ad1ad50f5e1eb83df0f0a5e1abc4c3bf07522bfabc3cbc7077e322abc2d6e5042a083c56e5783af060eac1e18ba0af07344c1d48bc4af030a1c17e9228aeff02a415f577d850e0b02bbdc65d2eee1b2cb9f42ff8ed21db4012973f0d960bfc1a281350d515de64288880aeef1da43b1874703ca1b2c8f54d19874a34625e5c287277512c60da84b0974b2f2c1d583c317492f2e5e583a91a3112be2578544aecf117c86e55c98b8e5722a0bd767282d06a63bf81a8a9db1dfca768df2aeeb182423e8452ae131dbc305829d2e120274103576b84365daabb9c211103a4bd2bb8c5330a795dbe9a69387a70e1562bb6c6b52ed24efabb5c0b323955da645d8702aecf22ecad55765845a0afa0a8c3710dd206040a84225a30e5322029c05304495d061de9740a643206499057638c3a503abb0c4090a215d7e3658344aebb0ebc1d88bb2aeb70ef41d88d04aeb31f1c44c57178f025c5ababc0e101be32aabaac03d019d5d4e04c82c0955f1c3455741d1829a0742ba8c27b069e09d2ba7c8bb279d5d361958fa4ae97103421d57498c0218d2ba3c21b0ab55d1621094c8a16332a464783b1192d3e267c490b106323f72ba1c21d0abd12e625984b90a295d061d88d02ae7f1804b9ec6330b115cee448872e9e7b3cf401252a3843a1e1c95157398a6614fab9bc4350d055cd69a693870abd56f6ade855eae671da4b67863103ca4892a8dc77f2a355cc6a4e816eae5f10e4138572d827e1302b95d72b2e5a2ae41b88a52ae5b0da41b58a60ae57101c5508377149d5abe17a96af073d5ca63bc8478ae4f1da43b787630eda0b043a3822d0d9647848b3c60b22cd105e20b8066ab2b082c0a69594ae4b18746545723801e00740675721881a019ab8fc3c32b395136004944cae3b13ac0f0571b82c20782b8cc50924b1586e3b4876d2c350b6607382d8ae2f1dd469e571585ea0a32abdc1af2af60e7ab89c5a70c695c4636582f9067d3cf63b781371e795c3eb8790eaa45f1dbcb709709245d5c3e79d846321a55c363c283daae170d7c1358362ae130284b7057078afa160c33057058f020f6ab78c3ed2de1566e3b4876f0582566cb705703975a34041db8d3cae0304d40b856ff8b5210eab7ec50508755bee21d96f98b8e106ab7bc48b0a66102426a8514adeb4564a6744b1896214cab79c61d24f55bc61f796692ddf03bc2454b95972a334c68183af175d5bb63bf87811a7112c62588544add703ac03356e98ed20e7cb7056e7805a466ab72c21d0422085c56c56e3a8c64f92b70c60b05395b7e1a48274adbb087c0648112adb7006c18356d98f065962ad9d5b319a55b5e69c82171679563e0fc958eadab03ac0c38066ad8b15b4b6256d3829e34a2b68cd41175e0edc6814f9d9f3e3e8c22e8f9cad9f1b2c81b51d7a8c6475a89dd6cf2276101c1bb8914ad9f271c50a837112415b361178589060a4ba2b65c3a507760ef45d3567183f259c2b64cb3b04162eb2261c18109855a4611682c283a30eecb488b2903a15b1e2df85c904e95b162b78660a7cf1dbc3b680670a220fc49f34b95ad8a2e541d48cc2ad8b0eec1d28ba2acd315ecb3456c38c12115ab60c76f2d7f025c04a8206ad7b182c14c56bb8142081a987c621261d5a86b5091eaad7316fc2e48278ad6f074c06a56b586fa09eab59c499259d275656e8155164907de0fb89d4ad630bd48fd96af83fe0d7ab56c04301aa5aae00d8170acaf085c1b89656ab6b0ddcada566f83f259bab54c17b06c5561607780892b09595e35a877f2cad3bf60d28efcac2f585c2af56a78c160a5aadac3bf029e56d2b52c87110595a8e34d813506895a86365874686bb0d941ae513f85fa44fab4fc36504e15a7636586a8ad37144c60841bd8a6a06f2b4cc6d30e8d546e2ad86e92a354e66116822b045e4e62b4bc5152d2b1db40c596952992)) (q (ReplayFast.packedGroup 6 0x4c2e2759103868e43a61a483449f6b042c8814ed99d863b047648ebd0df60994a344eb5a8821d1a757c59d215d3aa69398eb91d913a6e7da8eaf1d523a6c12f8e9e9d5f3abc13282571d693abe7578ed89f6b3ac4134825d04c63ed2815c5c9087643a46714eb19d623eb41308fe49d63099c12c902a901331ac4048045169f139c1fc4809ab0a585cb3d8b4f043e14e405f81df03ae3ac424a810b2eea20243b4966526153ac610f80b718d6595436986cb08763ac4b64858316995b26369851507da02fc06284110a0a143401282f702813ac61f6876f0cbe03b48f58207002e1434b7c4b4f98d602dcac2967b2caa5924bcd97772cba2cbc5a7969d1d6249cc9008b7d0bb63b22b4ecbd316ba2f6c7b48bd0ad2b165c2c89014a22b164c2cc859f222959ee05b876f0b9259ec10f81df03ae5a540858207069e0d5419e5695823603b4930567b845659249e097772c4317241295617ab0a58f2ad0d0af099a3e02ac2cc6b2c9d3abe12d8eaeaaef3b247e694c1204543a632f90e8a34f469c2ce859f2119476634891dea1d3172411587690eda0fb48ec91eb0a0a0be4b4e4c6b98d6435e31981e4a1a3434426684c921d1434686b84cb21a1530612c9584a61b144428a4c6b98d60792817c0431ecf1384b804c6b8b52168463580ed1ece0444986902ea54f49cc7648eb91d3949ce95392731f554a9e13382592045380e8cc8fab1f9a380c7e1502f98d603b4817851509d64a9a82bcec904ca3a726c5c23923321f9c002804f101a42546c59056a54f1b441a3834506920bd43f850879f8a56847e1502f8b5216846358f670ade197c076902f0a26440a817c5a90b4231ac2108f678ade197c8888769087659ec10f93c12df2144c28292a69ebf42a426584cd210d31ae2d085a9016e15bc2b680fd27665b140778495023607dc21d8ce30412087cae4848518d53b8e00694c09d73099c12d8eac98d716a42d0876907421b442b8858b0612190477184eb09aa0d1c1b28eb91d6248045be85db21412df65be8c6a9d733ae4b1c8ee724e13ae675f9071005e3ae2773d2012c721dfc7348b052c2d3b8eb4a96210a7d3b7e34886c49d633b7c7728ea104b63ac276fcedf1fe209847d74edf84b2099c8174eb99ebe3b9c7728ea11dc63b7c7588eb9111216dc11183e90d2217fc9f94f5f9ece3d7c7d78ff32aee3faa7b3c23923321fb402688391ece0fdc8165577809a55dab5ed01b1d7a09647df56b9a1460a9482256a1837647eab4cd04720f60a847e6530d8aea15cc3b780c5017e075c9864021804208bc0b88344ad2b1d1429f8533026a04fc1a2567bace207dc08d93d501da5b12b34d5732e0e4f9ab28c6d12ca145763b4876f0eda48e48ae56678ed21d8c3a381e52ca31b2c9124c838752320ab1ccc1516d20ea460355098f065422b0fcc2f2456305aac3c65723765bba9f3c63f27cd5616026919885fb182c14b82fd0b114666016919904713cf61178f3ca66b00e426691dea03f013c026901ea61f0cdc3a346a78d4e5cb274bc0371d2d44c6016807a9ad335a45d640b7816e44c4b594c6b9a722ebc1088c6a9f1f084458240b78ec644c43b480b70cb2197c5818f8f05920794bbb8747019244441f883ed0da6022491692a69f1f02247c753079f920ac479152a783ee5ce27c7c0b722623e3c29d963d03ca14543659694965f34545974f8f816e44c47c78433084210b489c9259aca248b60768b030cbe19643b685150a7e440cac7851107e212d48f551398da216b2881c53f0a2a1dbc08891112e32542a7c7c763016e2c0c32f865922621da408b81f72c924f048888f8f0be25a827c7c65f1f1e144c27396fa9f1f1da428a853f0a6612d40f291ea816f022405b4d15a27241241508fce99ff5e149874b2fa08641f41528fc090371da43b1874703ca48b205bd131016e087c29c9585165e5dd440480c90591202629c963d0c82561c40496a710352cbe05b821f2262561429c8641022e07dc05f81df01924754b5e96671012206a05bc37d27be0df4b5c91312de249640fb811706fa44c498396c52ca25ae406b96c52cba2d3c05487690ec6190428a853f2d5a3a4c29985050876174c3a386ab016e4c3c68a8b2f20ee35a43c19102816f145412a86412f0a02dc9538cff1f1e0ddcbc49076a60f59c40fb8117226203bc3b487632d32195c3b4876d0a2a14fc204978d2ded4a9ebc295b5016d49660f29726a45b1b2c8f05051acd21254b78504d84224c1a6b4cd01076631b268acb9b170a2ebc5ba862104fe4142641c1a3296931ae92c8d3e969f1da43b194f30e8e1b4c29f4b2f9a7e34e4b1c922c960b1e0cbcc481b903634ec69f8b3f2da6229e3c182171181206e40d877d114e155c442889b0cda188461e8c6b1601229e6988d011a3a328c636843f0c4209fc826481b994a347c6998d392dae5bb4b9a480990124cd440d8785114e49ac460887f10ea18846308c7725fa320a453cd651a9a321c688843f074e188487e481b9ad2322c68a8d6b103632e2404c3d10f0220244538549043a49ac73488c110fe22141bb889b0cde1bdc3f18621160a1c4c57f48a7914e5b1c310961f187d229e44e88a7103220bc5978b31842a0ddcbca4809901249ac734887f06ee20645848b3116324a9c5a748099ac6343c6428cb32f2e20249535587acf6) (q (ReplayFast.packedGroup 6 0xf5e05b80210212043403f842922ce1db48d381bd837a062c1a5851509d60d120dec76d2bba1dbc10396c106c604ec17c83d703ae06f28b3c03d0ede0d3cb108349040e035c1a281d309d6591a06bc6d10d961b4cb4b402181ae00848aec499022d3b361ba8b5296d72da47348b64914f176cb8741e58f06549caea411581da044a06bc7690ec6035c45387470da614540f286cb004204542108b6b20a23b340c5915c822b035c0f287690ec61d1c3658021022a46dcb788ecd22bb1dbc3b1876d2cbe0d848f085c922ce0b1a766c7690ec61d1c36581e50eda469c163822b0c16478417e42b5856a5e52453c021022e035c30088a7086645721ebc76d1d9a3b9c28a83d72e59469e36983371d99457608b82bf092a0bf49534b6b81da5b7491648a781ae008416480d7114e2dac24a860100424572756cead2f2945763b6958f057e0bf41b0504985ea48a2453c0b70ed21d8c45385bf238a48543a350178f0655c42af48a781ae008445382c89dcf532428a4ecdabf61452701ce032c725e1c7348c169d63135c1fc48a781ae008415f8601022e125417e8eb122320cd4ab086892eca563c3198615016e3b348288d69114e044c91782fb27f610b402448a780423ac419b9119066a558408b8365016e0c2407e8641041210b44538e03234e3c040e295771e0e3a240ca8f1e9d9b0a1c17c893b23d53ac6010958f117f1db41b142fd8b9255ba140ceb11d7906562c9804f2331035e76680210eda563c06b82fd06c1035e010958f1d9a1db41b08021050206547668b6b054a125405b83090b92035c45f96c50bea0a0ca2d9056917f08ac05b88c52eed0a0e5e98ae506ee2f7a06bd0411f7e3c6414182cb08c2035c83241959d9a00843b6819505fa563c1b042fd845a02dc2e4955305ba414417e41959d9a0a0401080b70612190407e90491e523b2c7e7906d04c60a8c45f8bdd17b60654bc342a5a28e0a948a44ecd96d610b4219849506ca00847668ee7202e457474484631d81457693985c901ae3c3c133908908ba426280bc365202d42b6108814f24bd3b9e01080b7215a0b749538ee6a15b0b2c0108309202e42b4898cf0708c63f0a856d0ad1d120a0c75b50ad84ce3c9c1419046a02f008405b8ee78ffe1884461961e9d9b2dac216842108660a043b487631d9a405c773860b2d4e4c3cb3a501785023fb676c90aa9dcf0a041b28021016e3ca43ff8fcf0546412276ccecb04ce3f3a766c281227203b40108113043e49626b4c5c709021982334c6691ad10ad694c82b49d933ab49564ec3ad8a593a701ce032b153ab694c96c69d533fac22f8fec85032dac24a842d084210cc1404e039c065e1c5b44e03af0e4b6460a4d8b831614523ffcbd31cd22f6a140d64f2d8a0b2c36886010c2a008405b830901fa1da4320876d2232563cabf8209043e0a043ff945b114e0d1c19f84eb026614540b884fb0016009c6c582dd2bba0a6a6c5c3a12d3a5a64af880bb1e3d1ffe7668ed91d390a06b2786d10b16180418486410eda0d94701833523f60d8c27595510a2a14fc28885232e02009c1408d8b1d123b3474e8ec31d7e3aec75b8ec5044616d415683830d261ffa6c5cea91b150a06856907b2d32416c82390990bfe0a02754c2671e0e3f047de8fd11f723f147e3822907061a4c15385b50ffd362eb4e8d8b1dce3f02701d64f0da2162c1848e851d5a13147018e891d3a3b0476483f710761fbca928889054644c47544e0386120d141a48e029d5b593c36883090a2a13ec80b8e891d9a3a747608ec91d2a3b0c266954f106620ec3c787ef233e549475682a32263554c75b5017ac9e162c18490171c0749cc80f8e02a02f593c36890e896d7008408b48a7959e2da44538b6a9f2b16a4b274f91845a0b0245fc02d226222fc1194ce3a98e167c01d91d09037166c80b4021816e1da401086550932206c31896cf206e07940fb967122ba338a7c5d06120da11748324ce38eda03041b083372dd20b025a6cf8b1f2a131c7c8481b80421264b38876d10362d341b04c6b84c63ab25a6c021169a581432a965d0ca2193c1b2963d0d962cbc4ca8e6913125a4a40dc0b700421264b3881f70caa206cb104b4d8042126432a8651016e1db40fb967110362d34b1083eb10112d3624c96710ce6195432880b70eda338c21d83ed1011206e3b7941f278120261b1822f05f2490217fc12509924862010cb4d10120bfc05b8c6b0042595436986cb0192206c828977d254e24ee49d8971043a25a240dc2c10c1608b43b480c707f2032406091eb1036162414e96c30b8e10ec08581112b364f9c29f91f92af12d3640482ff016e31ac5a64fb587e20fbca854b4d8b920b0416e92392e4d0bfe05b8c6b0042595440480c70da60fe406082bd05fe55cc8288b4d092a042c08884212cd214525a6c60116990bfe05b96550da61b2c11585c92d2e0bfa010c8091f6a008217fd0510c02198417f84952e9500863b487630e8e0af4ab9905100421da43b187470182031c2758345045e0bdc8a882f925d24fecb9f85c700cd00863b487630e8e0af4ab99051004156161a3978f067d00863b487630e8e032406080c70eda00848a8836305f20bdcb9f92e90b8e5b527dac7690ec61d1c7da902b89ce33c27dac8090ed21d8c3a382bd0c02032463580b72caa40ac24a84211f6a) (ReplayFast.packedGroup 6 0x5eae3b3839eaecf160c2ba863c9e6f3cdcbb390cead235e7cb4857a98b3e164c869481b8b22206abd3c5a12f4218d2ad8c3752b615e965ab83731a7d356e31086251ab55e8e9e68c8b0c4a35c2bd0c5770ade17d2bcfc5830aea18d2bcec2f706b55e668af953eaf2f085410c8a5cac2f1dfcb0b53dd87324f726e0c59d1b823b7aacdc77b0c3e566c96b55ef8ef60dac45b88292bde209abc6c69109555e262d4943eaf0b0114067578384224e128d9d26923665e52bc0c153042e065abbbd2250d0d472e10891ca837355bc8f741b5837206d2b69c03d2da55da63c78400a5a74b4c39957598f121b5aba7d74f0a295c1639993152e095d3e204974bae36123ab9fc14d19c15cf60dd8725073d22ee73e84c91cad07461b481d08dff22ec37f573983f20782b9ac5750b0e1b5ab96c1d502e15c061f785a72e0106d60da8024a62f4c5c1ed57278816196c247571b840a1442977c7190a651c860dd92ee8e3b1c743908588ae3303bc247527f8b3649fab8bc0a308b15c3e3b684850a215aae00596aaae0f187472b44bb8a0a135429195430afe12eab81c0450136033ab80c6050b115bf62a7854b012617fc22656fb8aee18e2b7bc3290d855bc600a8170addb0cc42b44d478a9e15342a48d46adcb138490654bf89c252fa93fc4c707ee49fcb6bc54b0a9a1a4425256d381360092a23c54f0a9a511a6f3c2651bcd5b3e2a5854d024a129ab64c04f08055b163f7918e85e31a5417856c1805201d28cdc02d01aa033c14f80fd23354e6e2db883322b24e6a9b8c55d26e2140ab4ec3c32a9550a60739428a5d718a49755173842601cc8b954db814a536aa5dc00d29751a6632a81790d320b9235ec6b30d795a5e344967b08ad5a56351869f0ee11bae37587710d461442b49d4df0d1259ee07882e68d3303c414d46978d321a5c3b8566984321e04ba783deac8f08341e580b10399590610c963987821e8ab1ac16102ce48eab0fc39f02821c9438f84baa50f039c9435617905a46c4b4455c18c621a0aacdc7530e61565e32488bcab1718acb9e557f8c8e19b2955c219255555e610c807325574aac0825577aeb20572a2ac1810dd21e041ef88290f9621b445a937327ea132c3805295a52a5e52961c409276d1bf63be96891106221445a889b0dfa3aa63ab866e8a330ddc8d7425f8c9a0f542a58829105a209443694550fc61464280407b8ca6125c3c4821f258501e603d800100f1096e12d8ea904ca097c7d555718c8e4b5a2e5c5cb0ee1201ea0980252476016417442d78c9219b440382d6a85319349a5942905ad1ed645a87b4a2eb4aac0814157806e08e48ba815684b741ac12d8fbeaadf07ec10080c92ac25c6c0b393faa9ff0ef43bd94ff277d557e3068452aaa71da43af8680aaa3179c2f691beaa4f1da43af8684aa4b4a049a5942990ba202a2f7c5e90bde46fa96bc78525ae0f620afc59f09920494a14415982be000c0ac54518b4215dc2fa4233a8a208caa85c43f0c8e1ddc30e870b0cce2294411885d0a4253be0f68476a9b30eac5b1549b8b5218d205bc3ed016d4f8e052945d27c60092a2dcb6518360edc601541187562f229f3d7832e054c3e3c187791a814bc62668ce2a5b34224793845f213137c62ce8df085fb182c17e52998b3e5a52817c1df205d49ce3bf9716a4bf1df4b7647158e2a5b3a92cc6ed2c6947463799640a34f19349784569805a15a28a4c599293544fe38f913ea28f1bccae050a98b9e565a828c6092abd06160c29410a04700a4a6c4fb58eea53ba754d02304ae3f3249dc745068d096e12d901a81af0dcc1ba8b4a816f171c2c44021804210e421a893b01ae021403f80b70eda451c82888c52cbe0d849f2966f01323aa47e48b2f0506099412b90229d5324ec75486d3004210a406b808500fe0b0416480990212043406490a9067a3ed479e5147804210d406b807f016e08ac2e496210cb23aa436886cb0b1223148334ea98ed21d8c3a3893b92761b4c01080d700fe02dc3b68ea92b821452828c021086a035c833493b81ae24ec1a3833f026608bc3188021010a10d48d08171258a47bc82893fa9277035c05b876d127612648a39067118a597cb285147927618b424c86510042180406b80850eda10a419f8347234204ccb1d817103be59bc986493b8c0247440108429086a24ec04280d72cde46843b685150a22593c2b8922d068d24ee06b834709d6077cb5641bd8df6429206bc1bd01ae1264010880988721a0a0dec021016e035c32a8f7d0eda469c01080b701ae19cc24c86551efa19443b695dd037a551cb37836310120cd4ab091c5127506f601080b701ae10a432a8f7d021204340de42a5a28e0a948a482a31e514936a2082c887af182422940d781ae02dc0108f7d07ae1da43b1876d234e1d1a06bc7690ec60f5c06b8746a4835e048f552399f92338c842522f8b4218e2916d20d0a725c028e8c6d10c7142a601f96469efb0164b104f5f842e2c12754c0d72c41380e7548f0a8d8f166c01c84cd249a1b1a3b7cf5f1efa42a21ebc76f004210d41eb966f2a8e10e430a8365016e19043b695dd06c60cd4ab08cff238a380a8b3d16720f51dbe010843507ae59bcaa38429010a01fc05b87690ede1d8c3b69621069248fc06b821f068a13acb808ee6a38b3f24850825b2041459e7e0825b2039))))) (q (q (q (ReplayFast.packedGroup 6 0x286431e8625225d08c62b9858122e618e415980ed08de0fbc29c8a031312606c4fa821f003e160432a9233251650bc14d89692cca4ebc21f8230a2e70acc076846f07de14e45018989303627d410f801f0b0210fc8b9865524664a2ca17829b12d259949d78231938e572c1188dd6a2e7606c4fa8989141e18841f78539140610fc84d512f9312007c2c083ef07e22cbc84d829b0e4210fc501512d81da5b7421a91eea20f084c98147bb8efa038432385db0f753d0e054932890a70fb41f881810e9b532451446b1a2aa4fda28dc21b2f0d11d63be85db22e511be00f85810ed21c6c14d82e687eb191cbc342b3941623dcc0d89f50b0a15cc1f583ed07de0fc410d82b314061c844ed83f508ea28643bc870d0abe22048e488910a3611bc50a85dd129614dc4fd86d70d661cbc22e91068bbb02cc994451b91ee606c4fa821b08ea28643bc855f10fe0fc41f782b314061c844ed854f282a28541f683f10dd253244ff447587e20fbc1598a030e42276c95887890a72252c50a877f300226243189825246d0fd647b821b303627d407083f50e9a4e1c23b43f591ee606c4fa80e10436213c1fa84690c2a0acc50192b10abe21fc4408857239211dc3ab847514321e248cb447587e20fbc39089db2652252c29b94d313f61d7c92985d327b228521fad81b13ea23dc070821b109e0acc50192b111b60fac1f783f10166252c29c853729a628644fd87090ef2157c43f888110ae224423a84770b72192c1fa846321050fd633183e107de0fc4232872f07ea131c35986b10ad644bc89288930cf2177489642b391ee086cc0d89f52562038446d83e10a2e10fc1598615109e11a423280b5015e26243188a190a7a1de48d1870b098a21fc440885710ea224423a84770a361cbc2dc864b0d22166ca32484f909e214c42b88852a2211da159d81b13ea10fc47b821b07de532cc14855f10fe2214c139153131202d47a782b31e8560a63bf8a14b04f606c4fa887525fa276c14382c4a99723dc10d92b1003e004406880cf2996465e8cb98258866494aa65d81b13ea1dcc3af855f179621fca6589da85670acc9fb52b191ee606c4fa8a0f07d60fbc505849b0f064ac430a9382b0470edca075821816617dac0dc65f3035607e4ed870b303b1c84501581b87da0fbc07c8490b0330fb41f7865309214bfe3298488a5034fdc97f9280a2cb03e48b258178c3a5e1a789c2831a2d3c3e7878f12ad970f0c9a85439a6a25b2ca1c581586f20dd45a04fdba1ce404c18f91049ec73d8c1968f869ec73f6c7b183171eb93f6e18a832f1fb5330e6618cd319ee604e1d5958c8a5f1dc4297980cb0231d0c39e8770b01f169cbf8580dad2a1302c05c1e1035e523ac04c2f506fd601e24b8682b00b1e24a44580385ea523ac00c1a3076602ec8e557ff8756503abfec21124f55fee30086030ee111e6073864d08f15fe6af48a64ac535afcb1457f786e22fd2a42c56d2909524e2cf9492afbf1954bef535f85b64d7c6e957f598325fce60483ab18715fc68f585890c0e0b9aae5c3552b955d662d3869b2eb15fbe5dc8adf02aa2c9abf6c33b06fd5b469ae821f040e046405f9150a823180430392a89a2f2f6c5e98b5d2bd22f825d1d6d128222e8c1e18d16a8230ea4a085299a6fe5b0c94c546b8ade51aabf5c1610689437622e90dca5331a2417251158d3613027fed11525323ff42c68ffaafd32d041d88b2cafcf4dfc34457e58792341aba0d74119a55f8e19d8172afaf181cbeb57e181de03a422b57df8f121a1abeec0c32d555d4eba982c88387070c090815cafb71d843b68686afb318c416057d79ba60a5c04e82e8a8cf167ca3357d58e8a50fab7cc7452e2559ce32996f88a3b03b417440e581de194c24b87f681c710fc0d288ab017614743a9870f0e22119c0e48469094611dc23985970072038c07296728a3f069428f57d38c0e0af471e54838dd2060432380e108ee520c2805255a4aa0562461c8c31f9e0ab479455fb8de657eabe8c5230d4d42de26f90b6af9f18342948458af9b536c8da8454acc7027c23f8454a90f14a4aaf5437a90e1fb285bc69b1f37148c2604f8586360cb41988f849f0f3e1c18c832b216d3e1e7cd83131f0d50be12182e8a8371c94b315321841a02cc99c47d3a5aa4ca430a87d326420b02957c3a9255d4ca60d183b70399089611291848a3f08442ae93290a3d4d46a1796cb2eba2e6a920c52328351fe6a1b83130ff21f9c8c550d78aa64d4243cc5710c69216e86b92408a4302eca5a41e7887e1c4c0d392fd0a4221e40f3885b08ed5f2e0c586f3230a0d8cbe4c24306fd50ee348812528753aa627985ab07f1041e31096c6820304040f3810690cf1df4414882b116a226c754870489a7157c269886711015f1e3bd81a529695f1621f8520af871bb41b0836305f20dfa290c55f265214821c8c3a9255e068c1c857c1a72a1232bdfc25d04c21c12b26c71f2c995ef618e8fd0aec71ddcbb142bb8176189415d57bb809a476e2c891daa5234a44934519d8f064672b5dc295013a5aeabdcc25704b23af2635cc6b2035540e32490d18f06540c9344b4da1a22d32bdbc6a729915ed619a837e93a7066410a89d285e304ac17854b7825652dc17857b39e46421422f9096a4fb49f480457b18eda3df41b057af8c0a1162bd6c21528a9) (ReplayFast.packedGroup 6 0xfbc28084a11eda288cc0d89bb07aa1f8c320846f0912124c5214f6d8ef2157c445882f10fe21d442b870b061216142b985810af65f149a6843f25fa07b40cf89bb13de4aec0118a431eda1264482964113360bd49284f6d87d60fbc8958f9f266a44227a9c7cb1106569a517cb29042e1de45174f2da50a0572594c937148a085c3bf8a2f8abe222c4178519003108c61f683f1030208c250cc3ed07e237cc118496f87da0fc4a64896e942b0ddc00c4a0fae762202505d783270a085c4844a038046244a4ffd19d114927ee8bb88fa901f1a5440749f581de12424edc3d107aa008c4d949c78c8e19244dbca21303626ca4d3c647202d268622f90fe93130f0c9c98b29277d25a61568ce292971924bc34921816645da47bc43f2381072e10781a50395236e85f8f2d08be42ea443c3d107aa008c4d0420384061dc243bc59f2b7d203e095838305e6203c4434865835e0e6a42cc023136d12b62a6854b09592136003884d08991e861118033011e4cf23a4c2230b3217e49f9823a8d77086c99840e781c2039c4e4981b134116f6b65943881cf037c07388f103e227222ddc59f046d11be32486471446606c4dd40538b7a014a159c7670e8d08c6a648a2e825319245824019825200640f8c3ed07de08c200cca0b0a92006450c8023134e0f544fa80e703e2280c29c82b31296067c108855910fe1e7423789ff03022482237c3ed07e253220f8c9f5141604a400c8a190046269c21f934d2c3a216442b89db10ee21fc237894b0a7627ec0f884992baa283a237c8ab0e92258a0f8c3eb07de44241f891250a2e006450c8573098a131c264853f22563e7c9d693ae8253282c0948a0f11ee008c4d3917711ee006450c846f140614e40f8446f91ee11bc28b8023134e04a450788f724d221fc8e791e504fa006450c853f0f424d3c4ed446f8032286429d81f18166252a094c1f102510ace1f783f125dd07c647b8a0b043607c401189a708de0accbb78a028567006450c86310046007c2c083ef07e21c84159446f91ee086c01189a707de0fc44c480b5265e4a043d8827f10ae276c9a6981c83e323dc00f8011019e006450c85391406008c4d38a0b04365dbc094c12913e9049e10d81028033282c3bc8023134e049c47b80df0436157c4429153003202a40814127824e00660f880190c2a1c9c011801f0b020fbc1f8853d0c4a1c844c482b3853a0b120f8c0190566252c01189a707de14dc501861d141e11bc47b80e513ea588c0f8446f94160acc4a585371406008c4d387790436157c43f8857269a27d400c861d141e04a632983ef07da11ba093c0190566252c0648625131100664e38a0f0e4e008c4d380190a2e14f40938129015211e44fa934d087e2164428846888f30fb41f792fe825304a40f8d62b141504a64e38a0f0566252c01189a710fe215c9a689f5303208040fd971c824f00644e38a0f024e282c4e38a0f0ef2008c4d3821b0abe21fc42b934d092627d200cca0b0ef20acc4a58969140614dc4fd80190252157c44088910e5e1acc50a41299416271c507821b024f126447b40198566252c501853713f60fbc1f894d30ed2282c4b48023134e236c1f6848913ea006409382171241049e073864d0ef215241ea83e107d60fc42af847910fe220442b87e3112211dc2dd872f08821a3435d87df10ca049c886845f1ea5049e27e84ad024e04a43ce40198046269c159894b07de0fc4a69876907da12244fa80e70c9a14dc4fd872113b6007c2c0829d0362154450587790a9225a41ea8019015207740ef81f1019223dcb14821b02f6157c93d887f11021e74428838508d6413c2648f6c83e3276c0118a0b0ef2269c4c483b503e1271e5058023134e19240f2496987de0fc4386981e88df124c24442b387da11bc4b482b323ee283a4b4ca0b04221de401189a707de0fc44fa855f10fe220442b91c911224d349a58a030e42276c9948461304511be50582110ef206fc39383ef07e223dc2af854111021c848e485dd13b50ace01189a707da0fbc66f88f704631254b7740238462008c4a58a1908de283c159896913b61c3430e97fd141525a61598023046228642378a0f303627d44a583ef07e21c8495a8a02856711bc1598231004628644a58573076e0f2c4ed898925ba5d24bbe446f80460acc1188a19129611bc1db83cb13b64a344c4446f84620acc011894b14160844945827d14320fbc1f8977313b61c849468a0313121c2c96040238566007c2c083ef07e211bc4b48a030e42008c507928b0c620a6a011c96914060fbc1f8853513f611bc3a2872113b608c44a58a0b04220acc07680230022157444091c90fe6271c01082e902e2440a4b4d81b13ea0acc1f7843f12d2283c24c909692d3606c4fa843f08de08c44a58a0b042218542b985810cc6191c3c1855d0c72079c44089db10a20a1cbbf846888df08c44a5981b13ea0acc00f83eb00220fbc505821108de262406a8f4d0932283c3238b0488df282cc0d89f50462252cbbe89db034608441f583ef12d248dc7a68a0f0152191c3c1855d03ce220450191c90a6a11bc4fd4969b03627d4118894b05665df44ed81a30422126450786470f06157444091c903ce280c29a89fb04220b24054846fa6d62482118c2b3043e08c40648115086a4b12118d81b13ea15cc2c089890462)) (q (ReplayFast.packedGroup 6 0x7c44d4892111f5008e5158a1b269a4bf44d489e300465df4aa4898e8173569c442889b1102214443f88571456085c3bf861501ce052c05980b91436191c21f89a708ee11cc2ed801903de57c41bb93c48297606ca0c89a881cf11a421f8a1b303607c44fd89a881c7007c2c0857b002215cc2c28925042e078c29a8a2511ba1dfc26283e107d60fb41f780e3086a11e450d843f0abe14ec88d910910fe253c21c84eb10ea22ac8938f9f0e221c3c2c8954f0b6a49ba071c01f0b0215ec00885730b0a249410b81e30a6a28943bf853b0abe253c441887f034a22d442b80e30932124c47d8a1b01c210fcbe2875308ed038e10b877f07d60fb423c843b1436174c2f997c512de1d441bc8704803f16e4008c1e30a6a0fb41f782310986039c48a89291212052c42b8875125a08440a28881239221440088021003e27d4491401f91ae16142b9858107c215ec07192fd269a58dc48c92dd1225004648488e30166238c29a8929121205144429153042216142b9801f0b0215ec0088d99019e097cb1b80192a9a0ea4489932d1231097e99783bf1405052e43f892d028b1dfc4b140e78986078c29a80e712a2082c0a2887f0a6a156c518414583c614d426180e712a208c443593f50a6a28c439384c5142a1dfc105818127fe53b4a8d81452f1a163c42f88a91dbd039e0738a15003206043c0821519e9039e07387cb1052285400c8781295d039e034814b03c6039c0c0825f00321b4c1bb9373028623fc039874c84bf052c0f180e70302130c37485850ae616042bd83ef0042285400c83d10f0208544ab81f1144210fc12f83ff146e271c44689e925ba2654b248639017618847a743ff803e004424c92372b59097e4d9825f07bd052e0f1818104621ba439384c507d60fb43bf8217029603f47a98853142a066c2ad888310fe222c43688b5239e20bc9fa94090e021c14250804f0ba6163c409843b0d8a126445687a907fe176cbdf91af250e2162429c069011223149e8414b81ce130c11881e3042e06042a6855b029621fc4728853110e1e7407080df129a606c4a04887833e069caf0894690a70f441ea80231281052e10b855b110621b49fa84a309421dfc0c0814b1dfa0f4400c414b842e156c441886d28121c9c262885311aa28540288217030213141f0940329da546c0a5858f1026567c3624853842e156c441886d2812014439380e1142a53b4a8d88138b1e522c45140e78302130c11881e30a6a221c4a18813139623c44e7877f01ce3bf2409c2310986250c0c0820b139e37bc3bf88d9110e078c39384c507c207c44e4913b280653b4a8d814b028a14d4348858f13961b14acf8efc898714ec0f143db843e032408a42318462078c29d8909125a5a1400c423183020dc437481e300321e0410a84c30462233c0cbc3710f9622d40cb832f0e0108c610a878106e20f6c41691b10a7649ac4ab41e39026078c4eb8a45126e006410a8371046228fcac6855b11061f2c45a8197065e2862418c3bd06d620c2409c85303c644ec44e8935125a204cad588b923621dd42ab489d8032078c429913b077a2274ac68a3a913b0ef435a8775297a08543a8970490a7078c48a801903c6101c1bb8e69139d204e2c285730b0215ec1f683f10dd25324492475986da0de42034503a0823efc1518f1888df03b4a17434185ea0cf20f1c1e30682255c2378537146111be1a081e312ae05ac51f8a3b125a1d6451b850312ae006449683ef08de0394510843f10260324411d561223210d4aa34813947e16142b985810af60fbc4ca863d0c4a0f0487e446f8d56285451f877511fe11bcabc874dabce25c2281ca150e16152c3a6877513b61c0445888b30fc6224439786230c32140c10a80188a071d3438088b910e2214c46f8309098a45c4a3e802b0a0616e62898a288a070f849fa8503094612842dc8f2c8eb3078c51d874d147e1dd43ac474d87da0fc4374874c8eb31c2c2a5861d138e276c3f187e5113a1d64510981b283226ca3acc85d104610fca7792b68bbb08f4943434183c60d0451f446f81c2037c4db434183c600641e1877b041e06fc4968a3b06ee0f6c41688270fb222441a085dd13d10d061f783f108dd078e1f783f103c606fc23783411652078c3bc82110abe220444891c910fe20640df84c500320f0caf4959d13de1c34994838f2462282c8bd80b9102517761db9329304618548a143419652078c3bc82110abe22048e481bf07de0fc41a088e30bba2464237c7210a810d061a081f112450d063bc82110abe220444891c910fe21d442b881907de0fc447b89290e4224641db932925ea608cbb1827d08c224c49a5928b1225078e59487790b0a15cc2c0857b0682242429b89290e1611bc491843f0aae21fc42b8875269a4bf495b8913123207b40f18023257624c43ac88e3251a58dc1e092c08eb31de42ab888110a2453448782872efa0afc30a931c88df24d42a485850ae616042bd83ed07de606c48983d50a2607c449288e30dd2086c2af887f0fc619043248489092624c21a0cb2909d228bc4ad816b0a6e28cc1a0851314590d0610b87790abe21fc42b88830f961c2c0c0846f0eae1d641a08a232f8a10fca774341842e1524c0d81f11376241406f879d034e27bc17a834106ca0df44bb93d088df1de42af888310da1c2c43f854907da) (q (ReplayFast.packedGroup 6 0xe3c91488ad130923ee2a481c707aa08bc1158787276220b441281f50e671ccc3f1457b84ae08bc116838f2452071c13f89450af60efc4ec457baf3615ea12bc8ff045e08b41c7922911f60e3c0e3822d0582185431882571292281c290ca0d0422252a12bc38f045a0b0431886150a4224140e3822b120e242410e83a912b224e43248fb92032095c7564907920a08b44834521920a08b42908a07120f25541d490428a4323fc4828521071e08bc11689072eca0b040548631121e252450681a304221e0c2ae890b1102050c8e481cd075e270c3a28344921f18540e3822b043a24241d489590c92233c756810f2d3d24261169042920f23fc117822d071e48a447d4521845e08b41c792290a4223ee47d8984920b23fc117822d071e48a44c0894513ce0844117822d071e48a40e382c10c2a18c44a589ea91ff08bc116838f2452241447f89d8920b08b448283b32085241614f822f045a0e3c91488fb129123fe14f822f045a0e3c91488fb915a410a1c7c38f053e08b4bb38b2e91e320ac44d882d0f72071c11696c725065532476c22f20a923962f9827491bb5e44503821712390e3e46e838f130a26744c089930ef60eac2a4821d276220b441281c707aa08bc115822d203a410c82a82cf059a0e2ca0a81f50e671b8cb54438f91ba0e3c39988e5147a0eac4f348e58e66551411688b3057e1e1c10e81c7015223941d5934511e523960e39345120d1cce4729544871f0e3c399894911cb281c50b8779045a0afc0e380a9019223d446fc0df113b086c9d1855e8e670e3c399895d147a5d940548787038e032497389068e671dec44e882711221cca44ec7a327625e2a399c77b11ba08b439993610e691f6e0b583448e671c34399438f91ba06fcaa2838f03461cde4ec8733a456279a1c7c8dd037e551446f838f0e6620b44639333140e1f6c11689d9140e1c343bc8e2325061cd2399c7d911ba06fcaa288df071e08b43998a072efe388a399c7d9071e08bc1169333104e224447289e71c4638a40548143058e185439b86ab068a26fc7c2889d1fa90e3e11789851302264c3bd93330e1a068c4168825104e1f6440c88911c520e3c3998143063a1aac1a2897c91cb4ccc41388910ef6068c11697ff250652d246fc8dd037e55144ce88df13e1238e416885d2695237e0d18a17045a28f43c3977f29692376117822b045a0e741cd87672bb1236630a933891af06043bc837924b923562ed866e87130e243f148cf845e08b4464d059070641120e3c1c728261db49cc48c583465daa45bc9550752279a456c8ad127a0ea44c048ad874e0efc4a248ab81c221aa3e9c997141a0e9c4f5470b86ea176c25041c7838e233a2bdc22d2769071e0e38979134a0e9c1e089a3110e26f20e3c9a5045a1c2c49f820f038e26f43bd83c3057e22ac05489ab0af61f4c4d141c79162071a455c22d05820afc30a80a9271d223603981988fb71f6c446470b91ae268c0e389a5045a22cc4768219135e1e1c2af888111220b0430a86312ffe26f20e5c70d2635071e462870b134a26f4455893f0786072c4cf88d9105a20943ec8819115a26ac2bd89a3071e071c44ec143063a2272456c9a5034a262448841cb937a2694455893f0786083c385822f115a56e441687d9068a050c0e389a30af6072c4d541c7934a0f0c10781a3038e02a4bb248ad8e1608bca5248ab8e1608bc4568365115626941b48910915b26f446b89a30e1a26941d589b50f0a18744888215262d1c2e4d288c5137a1c2c1e183ab127e235c4d1470b936a231446a89bd0d5626943c2822d0e1624fc46b89a30c3a1c3439888c9105e22b445b821911da032415f48ad845e0d94456833c8e1726d446289bd0d5626943c2820f11be26ac0d2870b11b9237e4d2820f136a23144de86ab0f0a15ec4d181a30e1a237696980a92d2123564d789a5137a267c1de86ab11aa24fc46b89a30e1a23644138891235523664d293bf1221235e117822d10c923564d289bd133e0ef49f648c5936a2314467c9a5245626ba462c9a5045e08b491489a3075224fc4dc8911134a08541bb88b311da46cc4d748b381925d92458c22d2fb122b60b5973491570cfc4cf489d845e3e1c7f9488d8422222c8d1457b837615ea443c22f045a48a2435c78125552076105881d071d216e008885a90b35f9cab941b9802206e2429c39f0736183c6fa4813843a191c250479181de50f23a6c1df0e23026c972470f8cea19ec34b47018caa5ec22dcc59f0b223f322c2c3b719ad1606108820f041a2ad22bdc22f045a1c941d14573842202ccade4521ae465d92261c5330e321512251cf212106118c84d44a18f0a4a7a23cc5a10c6911ce10a929526e50ffe2cd83f687fb013c8ed43f1843e5c721f7cfc928d242121f6d7b918d50fae1e1922a87c31924c0b43d18e3640da12fc0210d0908c60d283bf0a4107c6bff927724d5078e7ac8f51221611847a5401187da0fc4a6480110a29052ea9a811881cf1e4403b40e3842a5e5205cc21b2e8e02d49a14023a2c2178200cc0210a39004600880191475007e1fe84a3242d00660f180190f0e5d0c445882f002224d410b87a3235e0d9489d86d30a760cfc17a92108023144c00f801103c616142b985810af624940718a2b0a6a2894ad3887f1116215c43a882f0a76253c05c80233036) (ReplayFast.packedGroup 6 0x5dea49bc0112da51c76008871c836b00440da493580225dda403c011100d24ce00891d2926300449ae492f802255ba2f7c0110bdd24b6008963492570044979492980225542492c01125d5248e0088f3c923b0044b2849198022599a48bc0112e6524560089364922700449b1491180225b8a487c0112d99243600891e092130044a7a490780225282481c01126b1240600893fa848f004412348ff80224f9247ec011235923ee00891ea91f300449dc48f580224d9a479c01119a923c600892e891a3004446848ef80224892177c01105dd23b600891be91d700448a8463f802218fa370c0110dc1009600880248b1300442c443d78d125f341eb967a91d3060486648e1af7a3ef246ec5db10cd23663b486868a43084429048cf84320f7a460c3c32f8d097612e939a916f08748d948b381325ba2166c587059916ee01d85ba91631954a17481b8b3e206a456c5931bcd21ae10e979690230864bca47db83065e723e9c787261d1cde00882cb038e48ea399c2172c61160e3ba91f08af7086cade45218ef231521f6c77918950e3e10b95de871b085c7da438b8076453a199c4e124590b3eac3971883a308540e842cd8dda475a13fc3692cfd06761bc819c84af0dc419941f5854220420cac2670329069e1d2975c832f03dcb90407b87da3eac7df825d1d390076b5c8fc8801f071c116800f032e4cac0d3800f04ae0e3c00e807b03ea264c475821b242626120fac38f1162069a00ec1a7071e08b4bec838f04ae160c00e84570a72003c4c58991087e41d20d3c1f5034e095c4598997001e26144c993b1105a46c410e855c83eb08b40d38257116615d42c181f4834f08b40d382c10c2a0afc00781c70456410c80e82cf04fe240447a8ec9043a23f213fc27f04360864503427f8456003c80e822d208623b4054827f059a1e0c3c28a06859b28343c38a3484ff071c1668197071a0b3c1c5800f23fe283447d8a34834f003c47681a7032e071c1ea822f045608b44758997130a037c32482190f0a4ab48218e05104a0e2c1c687330f39069e0cb800f038e08b49954197845e08b41c792290e6e003e13f8197034e08bc116838f2452260412b800f038e14e44c8961d092a262a13fc197045e08b41c79229034e233c4c041a7834e198c0cb85750b0608b40fac639165d069e0cb800f04ae08bc116838f245214840d3827f00f615ec29c81f513b208744f3427f838e15d42c1822d13d618e413f936c8af7069c12b838f001e08bc1169229038e01ec29c81f513ce2774bb789e48a43003c0cb822f045a0e3c91484990fa507d60e383a713e6587450041a7832e003c12b822f045a0e3c91481c71302265c03d898b0a7258742bd4197801e22cc12b40b981de1fda007c00f032e148405c83a70fb6152c0d388ad0432071c06f83d5045e08ac48689990f020ddc1ef882d03ea0604afd898c8fb7065c05c83a7071e003c12b85390af722b44c840b98a42003c0e38a07115a261405c8a128a43065c1c7800f045a23d41d397d911d5065e117822d071e48a44f6822f045a0e3c9148197122d128678a82a11e0d065e117822d071e48a40cb878113b1065e250822f045a0e3c914819711e51286117822d071e48a41bb89d8832f08bc116838f245208acafd89e10dd206041098257032e26fc4ec966928aa1aac3ed89de832f084c117822d071e48a40cb882907be27621c4c0b50c4247fa007c389001e12841c4800f045e08b41c79229038e23cc4f589bf043219241dc898111e25e541b589ec8943071c11683a7074a2734477897d13a224242bd400f801e0e261c48a0c801f08bc116838f2452071c115800f1266240c52089ed042619241d3899911e25e541b2833f06bb57ec13bc6d30a29003e1ae822f045a0e3c9148277001e23a44b984a112c1003e00b822b001e022c95344a184321e040e3822d074e12842ed852112bd09de3c0822f045609dc43588e1042a0ddcbca8829116a57ec1be88f92c860cfa435c86b06ca53aa435c1c701be08acafb886a871308bc116838f2452281c4ec88f5123a242450381c701be152432483d5045e08acafd89fd24d2284c8bc86e9071221fa2bdc21d0a435d9416080a911b109de51a8787045e08ac497837d04ee0cf4034814314820ddc4e944a1845e08b482d8383208d0d762e981c7045e23741ae833f06ca14842bd8649094115ee117833f06ca39a451a435d8ba6148435588dd0ba6071c1ae95b506ee24ac4709503125d14860e38a0711ea540c506435d838e28e448195031481095e2bd822d071e095cbec835c84af095c503435d8af6095c11682c10c2a148212bc90704ae08bc116838f2452071c1ea822b116e15244878787122223044a28959070e19242ae887f11161f8c41786e306ba46ba460c22f045a0e3c9148907116e24443c3890f038e0ea44f5864911fe18544604911915a15ea487c21d04222522484c7870f062832483c57b04ae08bc116838f2452071c4838a0713ce25544568a350c921e14957882f045e08acafd8a270a9a08b41c7922913ce071c1ea8a390dd21d741c688ec920f15ec45688ff0c2a48ac29049058c923b22290c1c70a42252247fcf910af522b6458838e8af7095c117822d071e48a40e3822b0af6260449e89930346084445688ed203a0e3416782cd11f62612456c22f045a)))) (q (q (ReplayFast.packedGroup 6 0x1dc46bfd1a50a79155632a928b03ee1554be94d7d954650444df4551af424442066c0990aa203326bbc5052479273e32a9537007a201c00788eb139d33d65168f6099ab43a41bf4cc5aab20efc1e08b6e8baf18e4bef863c8aa302642a881d900c2175a635c5a72d1d290624c8aa28e1f18b43c4870f0e72290262ac8af0ac12896512910498971cfc34b4b298922126a56bc03b0b26525c44b88990f5220e43f79471119a054c2b44aa3808a0342522c00f148929b6022956894d301342db9498947f00f402c8099147e0a52522c8f90741290e3e480d0948313fc2c44a3f801e00940d9830110a528ae099802491c328ac4704a3d947a28fc5278155148d28fe0a7815314d128f652b8aa3029a29b251dc32506523f4251cc3251f9128de3269388946b28bc1b04a33a60e428a518cfc91e460ab483b4a2f8ec21db43424a2d864a0ca48094a2b86623e1a514c59d006e53da513c3e507d24242151cf231f920a8c8224a2586623e62298c5310405288e195832d1f0506de0db8a218366009250dc5a1287d28663d693c0942f060c0a04a15877e335a509c15306d21e1c1dd9658941b0a440db932305cd282e030805d040d281e266803707fe20cc40695549407099ca3344e189c253e2500c26919b1159e2b3889693fb0e5410349fb8b36495a43dc31d2aa91fee266887b0ff60ffa4f9c01b02e91c1e278870689ef13dc0bb49f1807e2742366c6cd128127be07c94e893db028410347038bb60de438149eb86624bc2488c37d122127a608885d680c70b74b70405180a2018a4f3c051198926ce02889b28b9701442e5470f80a21c3a4e8c0512b21273e028935e93970144b1449c780a25fea297c0510a5d26ee028980c93470144c08494380a2572a47ec051128523ce02896ba91970144bcc46eb80a21baa3e4c0512d7d1ef602896948d2f014434b47ad80a2507a3cec0512a791dc602891908ecb01449a3469f80a24ef22ebc05111f904e602881388b5f0144479455580a24d222a9c051247d154602891368a8f014446544ff80a24812177c05105dd12ae0289180895301448d4447180a2457a22dc0510ee1081e028820683834fc482b4121824207040ae42ff8af21a7c1b1970b19cd02b61bb8e6880a337a405684391c3e164421484351cbe35dc03485af0aa6151ca7e8dbb00720bfc28a84c509d213541fb8e791cea20cc41d88370d2204943c7885f0f8e223c254978d02ba5bdc76f84ff034a082c0cd87c910ea1e748e0805108e2228a0fec4f703be5f8a05ec691134502b605681fd1ba210bc2558d9b017a050c72341fd815a35fc2558d9b03fa387c2198dda83fb53f46d283f30052116a056c4ab0b5e36143b287ad29fa02b470f826728ce13140fe40ada9fa0f8c01682230b5e109c706804f2412131427484d527de338c419883b05621f1c6d585510bae39fc056957c8aa313542a885552612384470d808f2af91eb62558d9e8ecb1d94a7e8daa8ecb12ac0a18e471c11175e2d78e7f22fa3a0a255c4ab1b09159e01d883927dd12ae3b285af13ce387c2558e4f1bb6099c6c094668957271c4f38e1f0f7a159c3b285af0aa61eb44e78dab08b6088c2c985690bae1f9c3f687ef10be14541f384c509d2135472c8e531376049425587e108961e6a22dc5af0aa237442c89209098a13a426a88cd1bca377c41d8837139604943e3888f0d8a544c0ae42ff8b5e0bfc73a845b23ba39e44e88e2e93cf10cc70b49c7aa421d946c78e4b1bae39b44e385d78b3e16bc3de8267233203f42cf85af0aaa159c13385690fd21e4c2eb49e58ae217d24f1c02d28b12786530837514a5277e1ba8ba493b7094401249d18b3627422d7c5af13b63794721832b29fa370a4edc55313b6373419889d91b590966016804d04b201da4edc32d065e276a4eec03507ed276ea7e8da493b313ac28a49d780124dda4e9c4eb2a7d274618e8f6a939f273c01c802f1af9273e6d8802b1b11273601c925493971a443498ddf23ba372a4e4c1812801271e2198e1e938715fc2b88638937f16a431c47bd809a013c3de49bd8012527a4ddc6910d26394c8ee8e26885703bc24a842b091d26e61b8976c893f1e2424f49b7a9e22b5c1d58ad88e6b1ddc1e5861f0e6926d600591e6936700f466249afa4c2584c12949ab8f1218c448b8684804750ac134802293530ca40c9943a934b049426484a89347167c01d84c72951267e05893a4933b194c24992ec93331ddc30e9418932f4164852831b1f91264e30e8eac932320b48d89268931f1ba41b895aa931b3e0c7b7831b1eb5262e0c085e293134724b234981a6ae23da031c06328f1258e3c189628e631ddc35a836b0e624c54a80497d8376506a4bcc0a50c220a624bbc0f90cbe5f024b9c495017125c607b802492df07bc0cd4961927e0a3ca66858892bb032c061863e92b71a6c4acd5c323f5255e10d927492ab02646f644e58b46139434d833b0db91b0e2ce832704ca1b0ca10823492a300ec131945710ed253ea468404929b0494255457d8afa17142e180670049252638c874685b3193416c47f5812e5ada2f2d1110e4108ce11182328bc71fd402944e38d36138c8fc45618bca15842f145cb8b8e172a4a3c36b282d004600893e2928b0044bf8494380225b424a0c011301d24fe008958a927b00449c049398022) (q (ReplayFast.packedGroup 6 0x59c495388d708762904a448a1904a5235e12a82910932464c08b92a70aaa1e449f5834903ee2364854928b2a6e0e7c6e9429189321a0ca4482908baf4f9c9008e69160231cc46b8c68852323643418255010a4714673928b282243fc14897d304aa339c945868311b20214a0890ff0522003c03f80ed11fa44942eb518189d25d6477351258d0615c42d3966f2fb61a0c6e9801b224a0dfc9ba5125810a440c2758170947744f482f8a3b1ee51496292853c841f083c1ef4c5d98a20e9462e50d78d2e50d25b8c3c316e1431e1b98e68a12339a4643504fa28e31a217fc6a705fe13027eecb0d07562bfa772d60719113b460b0816700493ad63c0877b19192e061de83bb17012e9e5d38eb51fe2098c7724eb584ca09a47504ba7a18e3f741338ed0969f1e041ec49cf89de13b488148f5988e315caf48b708f5b1bcc28a47918f2231c41b98b0a8f230dd41bc8b0083e32f6c5e98bd10ef207c23a4c6930c070f9c3a445559d6a15543c4800f0c0619cc2f390188c070a7c30184992ce223d475a855503ee28643168789001e4244931893523025f0a301c9cf235a23d40878fb88aab3ad43c886790c0619dc2d088f50bce15549d98fb90f5929a61bf834d02820d1426a86d68f5b3ad43c8867920ed180e3c889cf11ea3ad4084803d0b4219e403f9077001e0a7c31e86032ace23f45d34791a36623d40078eb521220a7c24c88d903ee1e4430393b31c7a03b49198ff714820e7c21d85cf069237ec17a89410f5a070466247ad9f8241c482f912520fd1e468d984992ce207dc46c88f51d6a424414f866301fa4a2cb4c83a114d22e9c10f80c50f5a52243c89477209e10ec2d48b4ea09f236420f90d694d33f0475f904f0b2600b48548a69203946ce8d989cf91ea043475a829f2766273c91951b380fe23d4087928b230246b403f88f5021e5f6c46c8109021a00f400791a9053e559c5d351ad91ea043c83b48f5893228c2148c39f052223d25ccc4a1171e0f045cc51ab87662e3a8d4c0bf018a465a8ced4091821430e8618ed11fba06548634b8d874e0efc5c651918e4a46428cbc8eb004a081c09d8362990730546188c0716d21e0464141c183824faa614cc3915f2306c6138c2906ee5eb28c0ceb521220a7cb1089af300a1a1a3acc6970dad0dbe3ac918106ce0dbc59f5181a302101a377c6ef0ba1464629984d523f1449619384072302449435e9490a3030de41ba8b1ea2e349f47884eb5893245c4341467f8f1219fc3b48eb4a2f71acc607479584c216dc3ca94cea2f30d84c04836294d3098453451738ada15e436b49a9805626a28b8c42723ee10bc24c93830d122cba8b0c37906e62ec28afd21b05e1454604d852b08a943367e49077055e428a5d3d0cd174e2e6c1da8bb2a29f003c01251458b1237a43b29678a2871a4c8094ecd9d9a2cea89dd05f1f7e0abc836512fa25e55aa89bd22b183544be2309144a24f2ba4576836b15ed44966008af906e230e24fec18b13fa4612827cfc120f63afc133904ea217062c37982f506c543fe050829b053206cc32a8806974f0e9c1e08ba6a1fb26dc57150d78876106c28285132ee143361df83cb0766341a85fc24b2031424624c90911f7202242f982752d663e1c12193b2a123126483b50579ee60cc483f504f9f8241ec75f90730b2600b4423504781125a2a51fd4691e3d273e4e78a3e942b0f2c50a4fb99f920a8482244a187720f141e38bb2854f4ed425082ad054e3ee2821d05f1e320ab47df50198c4e18b44768e2e9187230c7e08f1b056241f26b2cd651a9a3444b0e8cb484bf1e2412f4ff38f1200843434fb58f1218b449a4fa58b2216348454f9f9202555a7c8c0391eb53e1e044915c9e970d7c7c287610eda452a757c5991d5d33d60868f4a945b33d451683271f493e166f4835e9edb168431e4f6ba72e05e273fce7f19dd3d66050829a9ea71264b4144af895e15027a8c07f25c13d3e3be87049e97042423886e09e9358645698155161d3cf62d186970db13cb604d84909e43271c31c4f159ca61fd602187f482bf064c0af4efd9bea007238fc2dd04e112a622d84a90e3d05960b280249d071d9c7414933817e24ca741c6131bd139fe5a8814d178139e63c486809ceb17442c446378b4e51ac31b40d58f920352736c7bd23f1397e66886b51a7539663c480212a0d23663af88d897732ee4bf78b489ca7044408582069c9f164c0ab4d8180263602725c5450a8213543904e479dc605ba721c2cb038e38be6f4845a9c533c44a338f489c4f306c57c8c392b3a30ca70fc211041a2a0a70dc6030e3f1c7c2c44d818012360270bd0d70dde1622708c57f0535383624c82209c13085c52940238df6008a6f6c7bd1b4f04e48fc40799b4e01e26f4c6f10dda16226f3c50b24791836306845a8107020c06a4de5807a2552172d7d705c9377e30385889bb7054c0cc4aa5949e2a94a028aa69baf504431e4dd1813a03ea6e6c9c7134618f2286c50d0875372e88c95609b8710ec28285149b7710cc08b4db18d123d326d6c09910a60a526d5c00f0f1224a43a34da5801e1e2448c86809b3f1d941ab89c70b11366e2a085450e3a583a6ccc4c30a7d363e4988d8991d6081a6c0c015100d290602286552a6e29046c04d8583ba075c1034555801e03b42aa89449b0303447fb80d48ee3) (ReplayFast.packedGroup 6 0x18bc11786291bd21c0406080c711d601f415e928b04a247dc85483612f860dfc49282f7083223c2128c70102f608bc31786291bd2251417b82f911e2249447782510bce104c2e8494582f61c0415e928b018208bc06388eb0c5e18a46f4807d06fe0d8470b89450cf619d472993dd08b5385e33986770b8a45124a2c17b0e02030411780c711d618bc3148de900fa0dfc1b0891503ee0af4064863128ee236472c91870a66150248ac22f021a042402c914b040d1c0638091f7092e3e1a380ce170e0205ec317822f0c5237a433986770cf21d94b3789250b8a0d82380c499045e05ec38081b902f6551c46c82bf0d1205ec31889b88e03126470b817b0c5e08bc3148de900fa59bc08b83610e02016415f8085122a475c48180ed049e0c144a251d799ce0a742bc96daa3a70dd41b98b1aa38b2d0c6918ba919f6207459a4b4386ea0dcc5a14ecd9d9a0dcc1bc8d3aa37f3054618837715e5411e7f19493219d385e0bd822f208e19cc33b87651c2d411e1a4834b02f618bc11786291bd201f4be1892511de174424c8f878852045a03ec17b1f0e031c060800f11d60324823837d0be6022424c96b303ee2364bed807d06c6092c124892511e245be25c8a1722de1aa22f4d6d511e101f60bd862f0c5237a406080c7069201f413a85e90ce619dc3b2892480fb0434084807d232d359e6b38d4f196e58746894e5f9cbe34f28d9c7752e0946b66748cdb19225874660492bacbe24aa8a5c13b11e144966478cbf199e587466450ff86e234aa85fc36b06d22d2a7f9c13b040d3f760bd828b25151bae37589249f7706cc7294e5991b23962779c00f120103a6074829c9d6b24bcb6e4e919d6a3a42772c689057d2e865d08ee519a20ebc6804ee5a49e0eec6604ba1975a493c5d04eb5a8b60f0c1d48c0a9d232dbca6c8b649d1f06cc4784e5983ee0e8270bc5e71249366e4dc8e4b26812ffe6688b2519e6330410a83ab1c2d080e6cd8bff0405385e3bd93169293252429f4c5d8e3a1aa25ffc52d0a8116162c28cbe872f0e5c1a241a7834e5f925ebc68905812d76a2e964d241d29060da8540827b04f44784a1994323a3c22e8e909433118c22f8ef2941f028414e49b9abf215024d7c63f0a0a019a4cdc139137515563bc92792c55097e3bc8a0f0abd096e1de8be082f7096c2aa817b04be17cc141417b82f6155412f8e59132b5824585967d18e1097e24c825f20cd05ee0bd923304b615544ca8243050526560bd923301da2c0c12d85550932090c1268fdd1a2d23e65838c8706ee31b20bdc17b0ba6097c12d85550932179c2f9895f17a62b945f08bdf17b60ddcc09951d13722f443718bcf11f25aba0bdc49904be594c341817b132a045ca4489ae932b1a0c0bd948919cd05ee24c825f2cc2096c2aa8bd315ca2f7c75a855504be096c5e98377042a5f6c1ef88290f960d840bd8bff2ce1097e24c825e91eb1e2411590be8747385c22d438f970223d212fc99506ca15544cd825f04d609b4b59811703ee23647f997df01524ecc1a483a314320e3c6368c5d20ed0e3e5208e691602311c1c78b74948339a46384a19932a097c4cd826d069209ac0fb96b3022e59c450c822b1f6a290425c81df142d097e4ca899b04560dfc12f8ff2933726541b28fbb06fe09ac13696b3022e236430a834904864ecc1ce855513362f5c6288c6d042a2d725ebcbd71dca311c6398c632c053b96772959c97af31c45eb8c8c9f770df44ca822b06ca096c2aa8d17043e3d447dd80ed1fbb3fdc04288fc9f77265495f926129121a0a5ebd2a3080d26564ca85f317ad2dc662b8b71188d23860a188e097af0dfc4ca8bd70be6155412d895f04bf00843c484990bce406412f4bd78aaa096c1be8ae517a608545f08bdf132a174c1b28bdb2b3a546c1d58bd722162f42630cc8d075631827becfdd160126564ca827504b615545ed836524e13b966318c57075631125c0cb812c8a31ca290c3b70a412d766368c8716ba32224cac499132a3fcc044837e99f308545aec3bd2bdd2656044899493372c0457e8b0d25462c1a4cac37f04b615545f086830c2a23641b28bd317b657a40f8966516b926165808b071fba563247ac8f518a1235e7ec900d20123eec4078fee915f177c45785ba8b0f3b9463640a381461152148ca0b04a5096e14882550932096c08b85870caa19444d782910932096cb3890ff0b0f1e2434386850bce003c80c425b84aa0a442c380210caa3df421c825506fe096a2c3c2910f12161c0878cf88b0f0a4412a84992cde12643c489850d0e1a1446b85e70b0e40624c2c02106fe1c0246bc4990f12155434386852296179c80c8627133658dc4ca80ad13090a4646b865509320a4408b96710ca209544d790ff8ca2193c3b6825506c65f0c11792a71baf17b42c4429188720a42634c4d509d6285a46bc49911ad290605f80c50049235e46b842f148129a662884072b062bf2520ca692a4e235c2f385ed148207dc634928b270647ccb19920e98d3235c2f38a412ce2045c0fb8a1904aa094c8944a6991ae179c5209671022e07dc50c85ed0c7a095463482530c0a5d9c6cd88d70cee18f44e386f30a2a5d9c6fd85550f222904b38811703ee286412a80bf018a00940b18a692d7931a62d08dd6948310e446b45d799fe175a46bc29104aa12648c9811703ee))) (q (ReplayFast.packedGroup 6 0x154247515daf66181431c85a70c760d141a5834d2f5e537c30295430a6a268cb8785149a2f0a2c68b514fa36a47cc8b2514b898e427a7a5c515230a5f44a644af5a2962bd47a58c16a29756c4bd250dda76e1a221cbc60f072e0a6a84ec1af141d4196a6d973d28b9413683f8f73099a41c27eec979054927962bc89e4980f0eac6034f9995d60eac57c4f87a0c23dc426490689f0b459424d4f7f80425d225ddc2bf0c0e11e25cfcb9f17760eac5d54ac1956239a45604f53a8a248ba7a8d4112552008431a4f4b86ee30d2481d3a112053c8617a839f1d9b1d9c8bc4e598b4e1cfc7904e27a36a42a23fdd08520b242943fd8f7a9bb71fec7de435d866e0d726c0d5fb0a2915b62b696fa9a2f093c2c448798afe21e2602c00d2415015e21a8056971b3dfc7e6831920b52d7690e8b5c97030d243b2881c96e7423484e845f1e552d9e8328f1908be41825aec9b5007e022c49597b52b5127a608589e893c7099c4f149a9899626a24a0c00f12812c0e310959895df2bbc5b944a189422e02577c3b91719256e1b88dda8ff700e43fd41218062048226fc4df12b5216e443885a927b504c49e4939801e24e215dc3cb0575091e0078246941b03c45064a3580764fba516c52309ba15bc22c801b0ae213024f7c0870102453a4e9c62d0c4e273e0078588909b0f9c42647a187ce1e824d5c77d27d125161e0959a836706ccb0f47338efe1cca2c1c6b50b0509863be9292847f098411f48ffacbe23fa48cc00f1231201e26c94428baf3dc48308fbf13d641ba2b9c48d2151015e02b807d136a558c21885732f6507c60f88be08ae701f402b89b51012537c2b984390ca61a1c3c49489001e37ecb80880726fe20149b7808b007e0d94bed8069085253a410081fb040a45e40f082a70a8a345c28985d722cd201e03e936f011600fc66a4573886201f44da88071012015c21c86870f12522403e89b5085215cc48ad4df2f6515cebed936f29d227bc102825306c1016e0ee81d71365015e03e84390ae600f404580591012015c02d97db2f862076317800f124a23bc2e848078ca65b0cbd945738ae60dfc03e843911b2202431889b5100e523cb32897d0a81201e03e88090ae60dfc21c97db0852003c32a86871b02022c01f82bf100e145440e8f6b0ba2213e17c8924903b440c16d824f0d99201e31786290a265324bac9103068a1744b1d461392fa523a2b9c4310ae515f617c833c8ae715cc309807d08722364bed8429101218bc318829f136a003c8b8948f2d5e392c0d7839f06020c0c4e9857d126915ce2b982be8f230de455c457380fa10e44da880929be194c9b7808b007e10a4a7481fb040218c431781e111b2184ca2e839f0d0e1dcc06c97af2fb6022c01f800d085201a4181897d0db2201c28a84c50f22127c1b7972b0ae628b45b048078a263e6cba5461380fa19546c0808b007e10e434388090c5210a44f796970c251e4682f8fbf1e3241847b8832b12d1184e14f91710afb3c0484289eb2302429224cc0fb040d125e01e949f01150a0e3c882828833437487242d982d64b92101d10521e213347cc41b986ce0db45a0417b82f60da41b38af282f72c941b98bfa81cb213c233407d893201f40dc817b05b20af494580c70182003c47580e50c5218bc6f48363215210641bf8497040610ec4e78cf0840703940bd81b905b20af4060807d2516031c00788eb0c5218bc6f48363215247dca6f8631019219cc33b85e704050b660bd82c1232610bc0bd81b9018e03040728499145e179c03e9605092e07dca9382d90afa20741bf42d980fa03940bd81b9018e03042be837f001e3f7432a93a112060b642c445c3a4e61de46a1457d86be597c475449f9d9a46fa24bc1b9021204340bd80c70182003c47582070192039424b86310c5218bc6f495a91481125e0dc810f101106e60dc915c88333e14115835a882714cc26e854483733d4c072807d02f6104c24c807f010a551cb3797db2b8223641af836304560dfc0dc841888571194bbc855e883308ac4dc837f00220afa209cf5301ca01f40bd8b03251648cc7ee8655049e0a2424c9193010a551cb3797db11b23d2c492880706fe0b66b5186a92fda285a128cf23210a118c85140e582f60b6403e91f70ca60944c038497145e0394209842b21523f7403285c31cb21062215c36103f210aa209c34906964dfc8bc945d05810b6624c817b045e106424f82f711e2031c48080c111d609442098915128a15f417a82f9019202a4176807d2a4e28bc4d58361047a09342f688ef0b121a143b9861305b2419a40ecb5d27050b6667f8ecd238a157c43f91cf10ae0b648e98c97170a32a440e8b128c273a447138cff146a46fc8d1887f239e215c5778b6705b30b649a5827d087a184a5b3cae716be20745f24aef95de301440e8b66946b320cac68c03209a2d9224fc251128a05ec11785e70bda127c1818589051e0b0224fc17b0832030411780c711d6104c1288499145e0d8448a81f72a4e03248c382c10d12018c299849f0a8124560bd80c1045e031c475810f122a28d270bc37716c9104e0bd8419045e0d244a28e1708260bdc47884272da939662f6890e9c2f0d241a6817b018208bc063810d021e04247a89196928b09448c94701984a303c1bb8af088330944164817a882701f41bf425182f6) (q (ReplayFast.packedGroup 6 0x557a97ed1f529e6028a979c4eb0a8912a62e884a8a1d7101c668837716492d4e1b58b52a1b70ed41e08cfa974b0cbc5d250d583a601440124f93878e0f045fa4edba1b643ac86a8edb1fce2b5c7c952f197ea300c1d88c1aa5df13ac2748346a5db1dfc51b52ada55a2d041da8b2c8d9f1b243678588a5d729e4ac68a82a2ab15648aa92e9824e4fdc06f8be8a5cf5b1444c52e18196030c49549e184421f2406747019f322bb206bc70101ae2cdc1bc8d2a8f2327841b98790936f2d0c59a43b7876e0de44db52d38caa240a923c16105dd24f632a893c99332e1c64c83a9194543f61ab833c974b1cb492344198832433a4dbc9b721fa2d041d48b32876f2e941db4bddaaea2f72962c4ff05214a160ef80d2a3ef4fdc8aa9688a27b4b1474542eba27a4a148fb907e85270a4c17552c59e76099c78445318a62081a961cfc91d8e098c83352bf9bd20d8295dc0bb016a299295aca49150e0ddc53c52b1a8ce3a72072c43f01c20392956c3c1074e2cca3ddc07304261eea951c4712c7d15ce2b9923c82cb05b40b2529f865a431294ac62120d94a4e24a92c2a51b0fec9b849ff93fe19aa945c90d12e548960769624a3ef0c9c7e04137826e0c1a1b3d22506ce47da942d13d20bd30de3108c36a50713acb96527d89d2151293dd79507be497c6b5525d99820eac67943b7a4ba34141db8d4294435c54510839a85ff062c92b851305fd34361d58d0e973f34345cf8d2d076e33f293ccd01076234f225ed73d097939d6196974c944b28947f74d0d973e0f0c1d48d0c851723ec175828b1bd239d293bc9c708f149d601f81db03aa279a937cd21194e34d4b0e8d04a4c7319c7348c7aa287450c7ec5261a01a131c80950bb865a0c4c85d525d974a2ec292ac2f92ebd494639f87391c5d47feb89915f8f16271a15cc0bb0571414e0ff97389fe7123491e40578872015a7c3c1b50a653a0e09b834493e30caca634497981e39a461040578862015a06ac137271501fe3b68e8280b75edc28a4057892e035402b805b00fe043408480c913e20dfc893906b20c23dc42c88039001e417c4788139026e3e1c834905307ee0c548af4e37a0ee0cac7e448fda3fe3d6a24bc8fd01aa125c02b810f224e419a47ec37f01ab035402b805b0212043403f847111fa003c47848fd801e015c02d810900fe043c01e88fd24ba016c02b803d021a042406a847100fe00943e4810f11fa05c471b807d0c761b4c19f835924a938de06a800f00ae016c084810d00fe043c01e847111e2009449b87c906a649549c142cf8c7e10a42884137826e3fca08cc07d0c75035602d805701aa0304084810d00fe043c01e800f11d623c471b8119059e4e0a08cc05700b6043408480d500fe003c478813924ae0bdc01e80c111d60d142d3811927f25f0c49f8e5989d21b5a08cc5a700b601f408c82770c690b3e8ea8429059d035602d807f24a2035402b810d021e00f472c925d801e015c771893727053966007807d068e0cf417b80250f920d6472c863a81ab016c03f925100ae0434087807d01a9495e21494c881ab003c02b803d1dc6035449b834b06a64e0c31d8e590689495603e8b5d0c75494602b8109021e00f400788fca49f519c7df523f8a2a57ec19b91e0a4771e3ca40919ea46f451c28a4497892e015a919c6d3068d48c6842808ba8ce3f2202dc057007a022ca26805b00ad48b62388174a4132fcc9048bfa99cb164c67282368c1318242294f9b97ea39a45fd499baa8615fc7cd45318a62266a912cc4715fa0dcc5e74057886a015a90ec5db1356569a90dc60908b130161958c0486db1a24251436786da0d9c5804c0586324152251cc050945485e7e0949320e125264a485448c1b0d2482c405780ae449c02b837f20cd1826304860c9fbb0a7c7ee487dad8621f2909cce11cd2332a84ac5230edd3dde7bb9095065e41ca908c5230979483e2629492a41751acb895209980214845b052059ef60c6482c51ff865e3f428fbd5a315c947c60cc821727f928e651c8f7aa3d70c9c85251e7946247868428fc9214a27ac7bd51c5869e154a893c36f224e47148ebc3772cf94716bfb8c18a1bb503415f5057a0ae3f02673c48b09124edc0fd82052e1126367bd8331214918de3a2863691c323844c64613a1ba25e2247cf23212e118485140578862015a08cc5772822339a042c7532635015e8ae84350c26015c184811923ba1814bf091ef2cde0a7c0429259210a123c26294752b09015e02b811923ba10d48e29067014a475a8eec4352f65184e21a8612a3b73c1c7e1845f1f8d184e8ed89b52f665ebc30989b52f66537c21493b6a3b726d408c8057086a471631d97b320ce537cbd791c5100a475e1538282a38b4de417a96a09ae735cc8cf51bf8c220a74b9e94da980b30149aa8f28a32f1a24162487d90fa116a602c45d180946063158de916b945e690d887a9b6336c41624b5d8042268a08cc119086a10a4bd982bf0d12536c0529178891f338c7e4411996ba015c21a842904a25ecc31d86052fc2008408c848f043e537c8c0919389d65aaa8c0c2512f66181431c85a70c760d141a689a296bb26d45ae843508520944bd994df2f5e45e69db8612a2cf1df49904b5d96ba457621a8250980b118478e4b5d80ae30144da800f086a10a4bd994df22ba00fc5ae80250eda) (ReplayFast.packedGroup 6 0x1b2c7b045c9801e440c39f86d326d6145225cc043069e278216bc37d215104f68b782bf027a032406580c3037e0a7c25c920b0b920b5c1a487fa85af185490583650842126c23691b5069208f4007886511c235d40ee81d71a2636243e98e691986036416b90b08b93032406182ef03b204c409a816320e6108477344b9857e04f406580c3001e43d42e4843b0b9e01941a4893f1262009425c8a168b9318ac31980c9001e10841a4922921721722914c0cb0186003c1b288e103ba075c29d873d0e86484c50584ff0ede009425c893ea1eb0afc0ef813ca0e74d1487a84989b830c546028fbc827b04f46e081a729e615026e0c29f027a15142628dc106fd29065208e529b83095490b416f82de5cc409781311ca504f68b7813d06925f24914861506ca370209ec2bf20e604f48b7c27506fd04f6007934906fe45bc21d8515069e0924a64813d1ca545be3158633001e10849b480650692173c0fb88f11bd245bc49f53498c5618cc0078de906920dfc125824911e224fc36784b31fe141ce14f9077093610842368d759f8241ec75f90731aea463a5b1c51526c63602245c3a516c503de245848901ee58829a2c43b236a0d24be5923ca2f3141425f50f5a6be10ea24cca0b069e12627f8c93f11da1aa24d5ce690abe2d945d789ab17613ebe83f8f7320f641c482a858f22f20fda146c28d268d3e7e12182749ec3126c8f04edda72a126a750c20103f607820b4c16302d23e7a701cfc92142099c7634b33a9263f2204fc09f29bd27767f88ce321e91e7e7018b331fe23ebc7f58ea1299e1e7c4ee4b33a98a445c76e45bdafd20e941de8b328b0b0c547b041a78b0a4d442de81a68b0b16f42c29350a1e719243f24d0d9d5a343285dd36108b525c60798970a05b0d243544edd846e524c3f390f5205a5bd476e4dc199fe370285cc6c92172126a7a0d4931e824d224d0c9a116d13d06a4990ba9e1739a467793451921380e78594931e8137065ca8ba11cd25e1c3248c8f192e0ebc5c249a1950630bc5f6916718611bbe4d08e0321f2370487945c98b92145220ac4150ddd4dae2d3862b0e721b2c24d890d07454d9e27f893e8b93169cafd94c90d36510c49f862b0b9249427c9ce631f253d1e32492d69e0739a4bc38cd29343268478189eb1c0526864d08f468d7f0ffc2cd86bea6cb076c0ea820693e7002c4f95363a21253229b0c4ff0cc1235e0f2877d192251ec553480fa4f2235ca49880ea6bf102428a51818c6646029aecb3f16b60f0c5705133a21e44cc2639134a6b30cd4afd5357927e24342e853558f3a4852591cb23199602b467053499fd642d418d90f8a1e343c4a498fee8733081c1cc8136a68f23ac1b15117903616742c99116a4f33fbc67190f0a2c7458c69e97871a81458e7349162a4bb5a94a044d13a4ba49e41de83a51a25497692e8cd0980f30cc6038c148d4753cc353839d07361a8cae153458c923ab28dec5db0cd5461e2ed91bca2c73ab46b649ab8bb626aa886c0092de1442635394f3230d3e5e5fe8bfb14ea2f8c324851a820302cc0804f039e06117c7cb49dd9036277285cc90d24a1412e8b180528b97172c49f480fa09642e4884880f22194d0e3b3876d074539d63029716944b289473a9013065e3d829a0c37515c131e663c8c650756316a99ec1dd03ae282c9975339a30a144c02d4b21880e2c841bb8cc89687323c6538371162526de5a18d2106f226da99ac0d302ce4cc60ec8a42a65f07740eb89ca97e72fcc5b083a917e91c7638e85329d67525c2ef85b71d654ca604e8206a60f30f48d38c64a1d74c1c8759328a6572d940598a78a6470e6c7484587a646161a994ca9101662dea8e3c493238d4c8e9918d3d07962eb2991c3c1077e2f124cfc21b133d4c76227853e923323b43a346858f12246434252b58eca0cfa4f6c09d13d926a637d858f13512d2e5a58b3706d62c8a736c00d1cd91e463c892b4a63710cc128452f8a0e14ba974c21b0ab22204442885122a611a49748127087a03643fb4f9388fe081a12dcf93179e096c5e94c8998e639a4644501bae7a14f220bc189082d3cb604a8f2c9db73b1c7e490a114064212457d01b115e09e476d501b8be6406a976c6052f65406e4578edba28e145456bd2ef224d22be76d8ad7053e0a0433188ae95af3b6c56b906709261084140827900fa198c8308ebd203641ac78c90630b2200a4423823f0596117c05a92ec95af3b6c140866320ce4c6c03e866301a6108414081df15ad4c6e14f88afa0c2406c8358fbf0b7216dc4574ad7a0c23af483590631f7e2b5c7b84f8d950629e4544981314ed3b6e76d867920cd3b6e936930f04f21a0c2108493050244ec76d82c10ffd3b6e7fe807d0cc6026434493171db63e34769845d1da93e367c690d31fbe432c973d2e7292d4c5e0ef92e49f1b117486f90d91f1a2b5c7f0531594f22a0cbfc8a88a61f10cc833441781ee105a7ccca8f1cd22a4222cc09f08b128de9158f9906ee5fca471d303146e2a0c6188bed183a305493988e3119d28de734877914f22f9c51b8c0c95272a3c549837714954c2604f8206a60730cc7348c1a9f273e4c60d83b9180143ae915930296a743ac9848b5316754c261b883691a754c1e05a80bb14de48ac53552ed97be2f345ed8a7125da2f52981cb7501662a3a97fd3bb29e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c0403187090e020c24924470984da1d14470834b0e122892380c06306fa0a7c38084c5086648e2380c173053e1d143804709857e126c211937f28ba523cb84809d09211c0621991e08ddf0d2447046cd8e6e0b8a2e5c253254d17263be866c8b8f101c6488b9319de459c55344b992422fba242cf1b20e2117c83a43179fe610ea0cbc85b266d05d68da94db22c904f632f8e2e80c7065c09e822d057a018c18b8169098a05d4ac791190c0e0a7cb89837f09724a9c7908e910f3d0c5e0ba813d057a018c11683172aae24bc1bf43178a8a065e0ba837f027a018c116918082d344640b4956082eb3e7c031813d057a045c24a868904ea05d43039713032e095488c829f0c2a1e2c1f8837d06920d4485d8709098a0d9426a92491c963a1447081a717fe15543774197827a0af40318117084205d43038f9f092a1e2c13a851506a2532429290ba82eb04f40318275057a045c24a82fd06a2268a0b2cb5d0e864d0a052c3171fa1018e031843b014a059409e86070b8e1984242871080c702940cb813d053e0d9403184c502ea0dfc25c92a7242e190430386152e264c0c27595eb0e0257cc2e48d0d1829172673481e5182d12e61bf84eb0b9505d6052876902ca018c2628197027a0a7c30a825504ea0bf490b847d02ea0d241cf81af1c9505d6320836506fa5d4468997091cd208248b197872e81018e0b28175014a04f43038d69032e0af413e829f06ca18d4b89849b2b02162c2368d7500c64a9c52084b906fe0bd46c044b98a2a0dfc380935906122dcc78084cd0972407c7604063ac42004c1a4901b00c505d60b280a5027a181c6b48769032e0af414f861504ea0bf42368d752e2605d4a6b8349073d12e626681471f86420c3d08f1c82eb09d41b2948f0016006c1be9751069205d468997091ec639a410490b103f7252c669416582ca04f405282dd04ea065c303829f09725c4c0fd44b9898a17241bf41fb84ea12e41bf4165ab1202960cb813d0f16059439f945d014a536c51091be82cb065c392880f0a2610ec09e82bd045a0a7c143828903f6102c20680f926fe5f243668165220507ee262923d04ea4a9c174837f040207ec9e38e9121e1203e392843b027a235c39fc73f0e4b065c09e8725014a536c407945d237e1e2c510c34d2349203e09e87252892065c3039713014a08b494c880f069228849d097c902ca0d12510c37f068a1e2c28a94c9026a14ba407c13d0e4a029412192988e4b065c09e880f09060af476e820103f60274a478a2106fe151429e87252af5308e7e1908904ce3b025f5cc33183630e40568af894832fac6078c23275629f2407c197027a09d41be880f2f920af476e820103f60274510d71d1b35203e09e8275032e120c3c582bd1dba02741a88d7f291d120e2108f84832f120c21d8197027a203c46bd35f0d1112e625c8d80901f120c39fc13d0e230af4bd944b9866a4782241c13d093612e424194db08a20dfc13a8243069246fa241c4b9032e50cc24d8197084212e4388848322ca11b409e82bd053e18544078d750e7e4a9c7cb8b73065a476a39fc65b0c6608b439f890c901f04f40cb849b084212e43888633045a2434241865b22ca1cfc13a44bd8c6608b425e8ff08e7f08f41a4876d0c6608b430a8ff10c820d9428a818b096a14fc9d793652e12238410484071e16235c6694711a2ca04f415e849104020274a47837f0e365b7c1cf44b9893618cc09e82bd045a12e466186cb26fe2434388880f1db912e624d81970c6604f425c880f0e7e4dfa407d4db12fa517239fc42129b608b428a94c9096a345a25cc421093618cc30382bd06ca45941be84b9254e125c3888edd0cb6360419a963b0edd1c461168201013a523c8fd82fb066a01244b844b98842126c8b29103069e12e476e962126ca443225cc201013a5784a474197853e131425c81970b930c2491c41978c6604f4303822d06fe37a413a824b06921b3c0cb44b98c6604f4303822d093642e421084b9261613ac6c444b9845a181c31990b906fe37a413a824b0692065e476893f09aa1aa209ec13d057e003c14f85c9032e030406380c9097209d49538545098a1c4447581f71e423a4490b47118842003c47596d5148112e62e4813d0b96172415f819701924bca0cbc5c9053e12e43888197254e47847e49085241e51fa0cbc711057e12e495382750b9204f414f8421093611b46ba819709d251fa0cbc00f068a0bd41a582f71d22065c39cc0c301960092388c2bf09724a9c2e4813d0e7210ec19a833b0086003c14f871101865fac0ec90d48e730cd49538275053e108424d846d1aea360419a8043001e05aca268a211d2112e62e4813d0972172e1a891ff220512e615f813d248e12e22e4c13d0b92003c8c045c9857e172409e800f053e203c06180cb1ea210ec7b091e10e721cfc36585ca9ec307640b090d49ea3108424d8d89066a05ac6c0480f857e1724953813d053e3d44388923f0da64782388d49d0612010c19a87111ece58fc262880e9ea30afc2e4813d0842126c4328d898c5618cc00792551bd24d5a432d49d10c91726319813d057e003c66185c91ea20b5c21d810b0222440c064847110cb13acb1f45c9857e04f42e4800f10ca330e39c873f0d964d9a432d2472205172609e82bf001e0a7c25c85c90876173c16b893f236a) (ReplayFast.packedGroup 6 0x14ec29c841729c216a42bc824326fe126c8f3457980a253842d089c30c76201498f801b275e13041a48275097b495c28a441780a20bfc31d853b0a723a84153841704860b8a20bc05106ca18ec30a8417151a311c10c81fa882f1d0c47083491d9a0d3428a88d72b92268a17fc0510c7614ec29c8a3b05fe3d4c7f942ff80a2105ca7085a104f609cc12188050a2a006c17f4417854e26547ff4051897a01420bbcf11201a498401a91d8817b15e4376967880a305dc19f82f902ee02f45dd816b00a20cfc315952902ce003c49f8903125614e40b586f1082e5ecc3d0849a92574384495490392060cfa495d5e10de2517415f8417a48e4b82028c0bd02ee2eec0b08167001e014415f8417051200949d0824d0eda24aa20bc0bd02ee2eec028816b2a5205840b3800f13ce5ecc24d851512e2062c9b2405182d654a40b08167001e491c0ec80c303a616bc012827100a25e9c21d84170935279e0bb833f177602f4a1f86050b42279c15f82f528b9279e870816102d6059c007924703b2030c888827313ce009420bc4170a29407e887900f2266524a7abcf572256117c8894bbb868e05de25e81769193232483b4177817a05dc80f8bbb29f6077c29b906716ce3d2e2108f4a82ef2eec0bb9518a03f185400782eb080e449cb958ffb1e063d843be947b047a5cbc1394f619ec2101a5ddcbbb053e3ffe2eb8fab885a419a5ddca3b02ee18540078ffb17753c2e81e980a83f73c2c64781fb19a12eee2038b532e563c0c10d92910a361bec3a9864904be32520bbc4bd02ee18cc00782eb1776015c7d589aa9ff72eec8934fdb884e09e27cbc76126851e8628a840900b519768938b6682ef05dc4f0865c82ef197405e8edd053e3e1491c91e1214a421426284c7213e04d40bb85390f420afa7c2cf851fb60c8c1938fee8cbb18cc175865d0c2a3e5a211c42309212e468938b9092070bdc17c890295cf127c57a894b0aba221444d866b02da176c487d1d3194d05b65738bef06ee2f9a05ec4bd05d605b448797a7097a02f41a38ff393563f8e02b81c0921f02f40b68633097a0d1c89380571f56243a4d5d1271f3502f605e92f28cbb015c7d540bd8e4e1974a7d816d097a18540b984db0a26449cb98814305d602f2487c2eb1f3502f667f8407121e02f492f80b313562e4a32ed2f3097a003c275865c9f57070490f807a9f0b3f6c94f8fe2920718cc47d890282db05b425e82ea941f386c1d0416d82da003c25e8bbb0c2a283c7b1cf632e552eee7c292892bea4bdc3b3876d0c0e17c47174a0f9dba419a4f0c42f086209ea0b6c4bd068e0cfc7d5878b05ea2eec0b682211fe63d944f082bf291e181c5079328977712f45dd8fab897a003cb88893f0bd63eaa7f9c35906aa49dc13940bd9e123cfc79880bd1e712eee1a39585008600fc5dd827a8d871b0c34890789fe31df4333465d8c6618ac6f496b1068e5c44ac296ab127e010ca47865d049e4aca7d5c24b04e53e169448243051209c41b0808711d53d96afa82432e5d3d8e2038f030efa3d449908f6196860ddc5874f51971e0ddc56a4f0399a60ddc5934b9182e62e4482f906f065e3dc25c8d05f20de3c647b89061099a2e4276ec43527bd06b63a992d6814f06b40534ecd869a271a742d3bb2d0d37c66f8909e897b018c21784bc9b372e54bc38ba08b8f3c0c2e340f7891a42a407b44bd80c6139c25e4d89885a018a6bfd141004935d67b283311f55339e01594b88ce310b43cf44bd897a018c2d48cf119ce43741bf95eb0b520fe40058cf1001e18ac92a8de92206523c49f88fb083e174225ec0630b520fe4020827519e2090c12590dd06a20d2403185a9001e23b431583f9001a002c67882bf291e46fc25e91fb040210b43388743217535a619a8c92965310bc031441d883a2ca2177d73102c7058c1774d0d9d8e3f24847966d2141339ea7d806284df09bc02b481ba22e206c7ff858f1ff514c628485070a61330e7e2949321012ffe167851496c74224a498fcc966713247e54aa589924212520c86b26311b3614486cc91b70cb418988da94431a24bd948cb91960782031ca2100c60a7c21a85bb80ae09ac12a90852042423c7e48a410b76131491d87e6926f003ca4e89369483095459940898112015a510c42900c524be17a8ecd073924b68529085017a427a0c2c43320ed018e4968063030a11e414f878b28d649dc37984330a2a13143cf9238925b018c0c2837d2f4d243e55284068e4b4424afd428d86060a32388d45d19cd1c068e88514830b1c9403185eb0e22003c49f85a104da1c043158433084e07dcb3896eb11e2061428a84d509d6243c0a0471180c636ec380c0630e021c4239fd2152caa17044d147018e02003c031826d0e7d1c0603187010e2348542e085a10e211c06380806304da24b415e842706fa14ec5b1492d80c610cc13682bf0e125eca46bc05b1b01216e0b3863f26c9203e4968ea08e03203c3808063242a17048e695dd06fd1e7e3cf9076901f018c1368701001e1cfe31585a10bd61cfc49f47a1a9b65eca3cfd0a5065a3f2239fcde90606576a380c7010e4b003c31580630b4237a4388d65513451c26bf3945c8e03003c03185eb0c561c0418487092e621c9436787108e4b1c0418487092e62018c13685a108662894a9d8d808e2310cc51247098442)) (q (ReplayFast.packedGroup 6 0x12bc21a88d901025d5449b80971371020602882cf060a12bc2758435010e10c404085f302ed12ce7a8840682ef2364262829f001e150426a81b5137210f42eb8cff04aa0a7c30a8b530ab22204428846529262eec0bb430580a217cc25784352fb610a42188081059e003c35d826b103a13ac37580c309660c144f746eb9d420afca748a208d771bac3b88051095e10d4214843100d20b3c14f800f09aa14dc5c080a91476175c7fd8b531ec2037c35d4b818be618a414f8ea129d2114c8338255203e3d5c512946c8ee312bc21a843104aa0b3c262829f2e56411a380d58d14a62ae4b2b8aba8d5319ec33a8421170112be37580510be618a4317800f04f609d41b297c9069237a41258249124a1aa42a084af18b91aa616788e1001e0144492862f0c5237a430a853709663c2c26a82090d521d7c70d899d19824492259c0cb018624c401284b3142d1bae27582ce814b3d047de80a5242d0b3e167837f00a217cc167800f0dd65f6c3b8826b08521c0440e4771801e014416786eb0a2a1dc420f80510be609d4007824b2992249425a853c8ee317cc13a88d92fb62e4421d89250a0a40b2375c5f30cf619d421084350a2a09d4125834f0dd50b3e167912720ce0144314862f001e19ec33a84210a2a3e5c3b88224859f01442f9829f04f63b744f0808711b20b3c15e8f7f02e65d545dd80970742069c10192789eff17cc76e88d905fe4eec1128514859f151402885f31dba5f6c13d808704e60bfc0078515059e414c29e8511096a092c49242cf93e650941674f779d2241da660ce691981374616d8dd09aff0c046bf40a79d42029a660ccf319a2330468981ca8e1f189c3874937a89a24da407c00f101d3d8e34492fe9e231a2497e4ddf82624a0a631c07d1efd24b64968c62882b196c20a42938ef658e2078c0f1052528ae1178a2a87d308b46ef401f87d2007a6c7c7832719281e1158d8e863b0c7450349af801226ba75cc21f2351253e1f2894e802308b40084d9f8f124062387c22b0e1d25861178d9e8e630ef43984887910e258273ac1bb232138a67da86829ba7190c322856a9aeb16842f5c5eb0b110ab61568fc29aab346c69483f51a4d2eee51d95311fd12e462f5843b0b9e09d2573c647195522361bc888c93cf136c8bc41779ff2403c80986fb02ed0ab683882ad1e39172e61e8e69187d0bfe21482fe875b0f1457783ad17350e3e1c785cb1731268600591e8925b0ee41d683c71a0d172e50a838e8667574c63742ff884e09ea09dd2750a1a4d92028c2ff29f601441998f530b9604ec184863b0e4e270c02b843b284e24ae4968fc889072554241433380a218ec4e182ff125600fc19984eb097924ae02889a101a60bfc2e5892b237253ecbd949a182760bfc0b5851500a218ec4e1892b084e2682495d6b50275172e0288ae701a624ac17f813b19fe2e4488696ab0936015c7a9856d08422eec2e589e69777453c17a8906972313ac17f4ae785fe04ec0b58051138618ec2108515134314e44d049e78c2a201457382a70ffd268690694c8925710cc49549718c0e59d498f492b827610d4b5a490782ea5cf48a748d7960239a458342ff80a2235c7a982ff0276241c2d48431085a53841b290451f9241dc850910305423ae43ff4907827601444838971068a24ac17a86892fa65eca4b8c5af120f04ec028849b120e24ae1a2910305ea4dfc98f49078936108421a813b068a014446b8f5305fe0d9431d8615236a440c953892b120e14e402d49078c2a014417f836511ae126c8da8f53086a04ec88192a7120e24ae06989a1054e49c2483c0510a7618ea2ddca310b75120e24185ba91af04ec1be82fe8b8f39a46aa45afa3c2120e7dc907685ff0d1c09dc13b05fe492216fcfd120fe0ab4795413b85be014409d8f5305fe034c30a85af09060a9ca7085a906fe2e42241c40706ce120a2d7c8e114760d2402b92a7144a145421084fb1eee178c6ba902689072bf45e78c51243a314a16fc4c500a204ec7a9837f224e120c02b906114760704927413b80a20b7c09d448380a20b7e2d494e105fe034c16f82a712050b7e2168a2482770bfc02882df090604ea243caef197e46ac62342318f0a08c209dccff0c2a04ecb3b836503f6090c6c0413b844218ec4e18487027648da241c05105be240c17f84c504aa034c31d86150a6a16bc15394db090638a48b882ad21d516be67f8f6303f5121e67f861506ae090c4d18f630c82171a16fc2ff00a2238451d83490b5e28ec47089c30c76088409dc34d069614fc3a189a31d9a0b7c88494f3060e04dc00d813b0986121c22b45af844216ba3d0d7e712f10b7e16f95cd026d0b7e16f96248b5f28ec470834d0696034c4e1863b001e14d44d189070b5e477413a45af9cea4c24bd742ff85fe077c02885af1ea6015c1bf9127147607045fa8a7517fa22dc5fd45af85fe014431d85af2976270c3d0853b19e11e8647084070a762c8c3b78539098116bea5d89c30c760c1c9a793b312aa538404387a085ff014431d82ff1386003ca7d81d503b614e4b72853b13e65ebc32e85af275e374c15388d7120715e420348d79fd214546c097cb0de6062cbb084988b5f270c31d952b02664d3c2d794e1100a1e862d08f9e8cbb0dfc32e457995fa31440568c46882f090c8a342ff85fe0dfc17f80510c76) (q (ReplayFast.packedGroup 6 0x2cc3eb8f0513163bfa309c86b11ea2cea2e8c3a70782302a16cc5d105b2131431b84270612021c9c18613165e48e231bc5d1010e1a0a2e8c37d09d610cc40d80870b5a108421a849305b20c2433184c506ca003c1a2910305f20d3417a88ef0ba216242a392a7130a2cbc1f789150d1218dc9818625211526165e9898517b62f7cab6959c93b3086c8aa480998ea319463c958c8f8320fc3e042d9810e0b6421a88088e13519c1fb8833106a217c3c994971fae52cc80246039fd643bc87690f70b6a180a31bd467119a20d43c994971fea401a16cc0870c6e10cc16082d906920bd4384938285b30b24ba982d9068918de14f83090cc613140438683084218dc40d8b63122a330ca4b8897113220e43f788cd0ad23f0a31bc2c92ea64a9c16c90e886db0db416245bb9dd63ba42308e8c8b7316e47e185932111120e6b9887687df3f34a339088827742841f7908e813f25c415340878c6e04ec04f8429010e120c2dd499d81a607745214637886a027a189c3131edd027e040809f133a276431b4a2184864dfa50aca151731276e7cf8498933b027c02848f584363822471cf73180a3f0204fc13b0be623d433a843b133a276404f862d001e50cc13a834900ca238a47ac13b0be609d409d88f5013d267609d809f0f1226742f9851304ea48f421d867511e90b966248c3b189e5874622409f827617cc172867b144204ec040875f0876276413a8dfb273a151428a850d081214141a494d5013e43244ed4a21827617cc172867b010237ec510939d04ea0d2426284eb11c23b6a380c7011521288609d8309098a17cc172867b1db524569588ec085cb02046fd813b0be6003c4ce82e5087624d434385a70caa09d41a4923d1aee0b5cba8851313b627cc2bc891493b723843b78b23080d0b9617284210cea1454a6485258de6149422d49d986fa04ea172c081027626742f984eb05c915e6069804326610e3e2038afd189a501462842e58cea37ec12a836506fa4e7413a8f9f2ea20d24124835111c2116c2038579290e1314470838f037e4cbc17282ac871f034c1c7848485cb519c1728fd0927b2a847348aa682f30ee4764413b82f204ec49b46d99f92263476d4179881e04ee1bf813b02f2020430085a7001e247431e4179827605e4040800f13b224f42d38dfb0db1276609d817913b21e2436586870bce274a4ecc13b010226e62d38dfb1cb104ee09d837e927b1e2434385e71b3d04ee02b813b001e24f42f386731b3d24f609d862d0f1205e4007843b2fbe38a434382d72f860be40c388e29213311c7348c508277015c09d44118ede484a09dc13b084e104409d8179121219cc33b80811eda181c30289c7231212241a997b3137a4cba484c13b02f202047b680d325d9104609d8677082202047b6441186a2271a09dc13b06fd07c66628f12827705e41b280812912242409d834522060bd41a582f7127a10ec0408515081210440f897d323124cba49ec081291210ec30a85130a6e4a9c7c681f1015226f4a27841b2ce612349748c15180e30cc5208c2a83e3012430a92a7127a4c7c15381f0827705840b389d926b2234409d490982f224241a482f5254e3dda484d2f30689238e48485052ce5175e623958d18a1103e040863a82f302040bc89370c7505e60bc84930cea19ec04080d3084210cc007837f081e175c313862d1b3e49446f491030ba1175e20785d711c5103e1bf833502d6103c99a48e386fe26f488183451d9a0bd41a58699265d05e64718179126f1d1402848e382f219d4040862d0c4e1e240078de91b9923665e68bd117aa58745ec4179810205e431d42e5a8ce376c7ad4179886a10cc249867b0cea0dfc2eb808129122364b4982e5101e05e41a7936521d10b969798e4b22060b9246cc36511b2238c3ff9303087a0ab4153848508be09f41e08a79181a2f9c9408c1491b34a9c129834f00ba440c9b292f28baf169c2eb46298c522abc566484fa14a52fc8a5481d938e42ea132d0a11f920994833409d8caa5882040c09d0e8a02023b8cfc920ee0cac7bd42ff85fe4ce428a46a999e20afa04ec6a9013a51fc040475980c613b4a3f46eb8eea1cba35dc3392ced18be5638a9f269a2afa314ca5d156a53fc56641779a0e32a4691961d1a6d0276040800f013a179c33b86730d2e249204ec62f02ee1aa404086290b4e510c46c97db0a7a534c04e86532e9d1aa627480808c5f02042d3867b0cea175e274875888575cf42a04177a4fa020204ed1111dc90206040863100a102060408051001e02741a2842b02ed12be0d1839282ef05dc2628081013a0d141a3830900a218a4317829f001e37a488182f90d52207420f923882ef020404e834500a2003c0bb842b8bce213a0bbc081013a014400783450c5218bc28a8f9722060be40bb881c881f0d3c6c0409d89d61514028862f0c52003c04085151f2e0274923935925c1027600780510c5e02040b381610a2a0274b32910b2e2a276c70d409d857e020428a818b02ce01440b092d3291e02749b2430584262cea167c21b085505de2078924810302041bf912720ce0b3c040912706fe10b40bb428d94762ba45fa8c0117f6101cb8f8b6082ef0a7c27585d6810301442f984af086a5f6c21480870862095416784c5053e003c182808104d6207414681a7242d020618280510be6) (ReplayFast.packedGroup 6 0x57fc53a48e980fa23a2504c07d2b7620b4474d1b127222a0a423c07d14f20854331877315062a1c3c8926b1392546ca7688e9110600ac2c7886d108e5022135c26b00ad033616d80cc81f701f4043405580aa03ea502d05b1d76099c7de49f5885a021a4eecf071d12099c79349858922241c83241c9841a02cc0e449478c4a2612479cc171cd230ba43ed58f022603b44794603986e2f721b6c36d0c06372a34cd66b0a29180e007836d0bd303142d7c10b017e0ec64758d8486db05a41b2836d07620d141a488c30d310ec61b6816907620d941a282f5069250b49538b2f0ffd0ec61d88021220614721d8c345061205a407e910305ea0ec49538e911f823afca60901c86db16bc216836c8b5f003c1a2842105ee0d242f445ad9f5e41c401c8f7283f701f40fd81b5928e2c9410a8cd082d305a42d78dba82d316bc08b89dd02d201f431d85af036a087c7cf807d2232563c13a93d506a21d0c39e881c836b0df40da89a113ba05a47cf880519fe01f431d86150b5e446413a91f506a210b44d186411d8611f46cd848482d316bc0da837d02d205cc10f811513e6277488c958f04ea230c9ea842d0b5a01f41a483510496206c43e853908aa0b9430185bc90fb1e2ca58887c82d3003c2d7816906fa49240da487d90fa16f24eec07d1b1216bc16448b39e56118c846480986a2116a377c16102ce20222d7c1b506fa16bc0da837d019249222d7c1df1c8d06d60da807d0be222cc4ee94e10dde10bc2d749dd80fa2ca2459c1b5086610bc7e490a320ee0abc8f046ef886606d2118cc5119de33445c9823119d104a673481291211121e31c8605251506d60da8117036a121c064837d1fee07dc13a83650dde0d244ee8dad1f722422243c9f511660df40da84868253334c0948c8e890f09d40fb834923f6238424389dc93eb06d413a822b03ee0d2412488f1142e27d46348dc293eb135c28a84b70a7d22ce13a834900fa22cc31d807d2056018a459c37d036a22cc25089dd84aa415475f8f7320fe339c7e048b3801e4be416082751f3e07dc4599065049202e44788a171aee10ec75884d70ade517cb9e854293b716a403149858c42350248ad0a11f923b1c0ca908e91eb139c21d41b591ea06d403e82751f3e0d4431d807d0e7a1d0c48a4947842e087458f4915892a207247ac1b500fa36221cad5fb03160e5410348dba12231c2458c07d27910fbe1f78915210e519c0ca9080836b0df40da88db022209d41b2807d069222c4ba88f9f11c22cbc72988f3035e33fc0fd8621071d06d616088db0192031c0888275045609541b283492ea23e7c12488e11ca623c40da8fbb2e1210b429f84c5084203241609065053e27d489292171cd22e8246dc37d0592230c458c27506922384481462f96fa0ecc1fa8668876718bc1d98b9d074e2ea21d9c3b3077e33ea309caef075a184c2434137826e0d8a435c5091b4d1e9e1f2804f0f4d130e4d1853f0a0e130a40dd3af2035202677993648faf497c61a8783186116ee50c85ba86db12541b64583809e160a3ccd2211e9d1c267b99079099241c2380cb331f851ad6bdb91848d334a9c3ff4637801e283a317cc6516ee0ea462d439581420e5470881368a573e5c28844a1894214aa314cea51d5514ae50a8b70814714ac051461398b20ebc5ba460391b63c3a0f1c5bd03c60cb478745d799a231441df8b928b7b44bc7a245858b361e621d6c3ad090d160e2ce96e687633abc7e7858d1f990e3e6698e6919dd0bbe478958e8573189415c42d9a40a3f642c28fee82ef23c4089415190d623d2078c86b0c26084c55a40a5985e18746194027810e03c42f9868301e217cc01384352dbd009e21a80f10be6009c28982d9098a054412a8143010e0d94ba88579118602941c74151886a17cc01382d9010e09d417782c881e30b641bf4027804e0b6404386830be60dfa013c2d9086610d42898027092603c40a880d3076214ec4de80d301520d940eb932f0696214c0bb415181e2021c219940b092605443c484b18c12128a0a8c0f1010e0b641bf8513004e124c0a888b11d4215020a8c36502a215047b184a282a30544496860281e3009c29a80f10a6e034a078c513092616f404382d90926009c28984330842160c3b187732816554c29b85d72f921a640788f6b0afe4a6425883068baf128c34482a506ca069c2eb837f04aa1354404870101c21bbc31b4583a4a61a042c185bdae7a53cc18083030d1239d22c1d6a7054a52c41d2d07120fa118c78d402788660b64013837f086a124c00787d70186032c47583a507633e7c1bf43a5a67a09d20bbc1511a26180c2de82170ab221fc442885722a605dc1de83a50c5e553464e417782ee49bc0d483b118bd054630185831ace359435a862902a221ac4a38751236505466978a091946281459d81511a39160eac688f50b05180e8928e692359160eac6855902ee160c93740278866021caa990370fae021c21982d906fe554c7068421086a0a7c2498663289a131400784d5004e026c8a889db04e9009e2a0851704aa392c7c381a7004e206c13a834911c22774384860321f21a4c85a47d7810e124c1b6463799fe289c31b898501661f5c56e4985a5c63cac44e8e5e8c6f18dc3eb8bc3178a2e1c5da8bbd12a605461ea864d02a11f5eac685591766160c5d84637829a)))) (q (q (ReplayFast.packedGroup 6 0x3a6c4d584eb14752ba603e84e700c52b760448ad182d202241384acd958e2b340448fda959b2b1c97784eb084e2b1c1fd853b0112144c03e912719fe0a0451d840717f22ba45fd8bfd03021ba49b84ac7957e2d74275834d06892afe0448aaf82d20dfa554c605137d0d66103835908b5007e2038c51003e31322e8c5d12ad92a4660b8c15181a085c1fa4a6994ea2fec5fe917717c5288e96d920293f702a416449b98e8a26e24d9c347067e010c0ef978e92ff26f499780d292f73ac426e8e6c800b00140358156929f18cc00792be84c713344fd415f84c60c940af42398b3a00b419382630471250e2f0949729a250aca419470927300fc7b348fd809e5b0243dc59304ce4b9a410c0fb00c51ff629194da8e931d241e483c317e91d265b083bd16c91afe82b8a2311f9112e03e842f010d112630393b32c190f363fe88210799106628880e50e9221ec02a851101ca112c3a486bf083210d414f853b0892434c7698515084213ec86585b5009e090442287ef231e3f7a224c0e508961afc28887490832015421a853b0a72250c49c829f08ba437c76a8515084213ec86c85b5009e090442287ef231e112220cc4190a7614e44a1d37b237524e6288874920d91afe29d85150a721d2422580e50e4e461499c86a7084210a487190cf1dae439c348802f098e1afc7c28b2291db032408b487b858a481c79a47f7a40e128a38bc71725f51d2629d87488f7f3d845a1836b06d22c6a3a4c44b0a2203948938515230a105c0c586f328c614e402d8421081236c4064932e897b2d2c25e90bf21fd12f620383771995112e225833d097a14e429d844b068e1d0439d851500b6451c37990a91272116a25ec5390a76112c19e86a700aa09ec29d84bc8cff1444164444b8a22112a28cc00f1d69144604080890e860204064821f0e7a4464ac7800f00aa18cc315863101ca018c1ed827b258a4afa072c0e529f6039404080c91d4214eca1896dc81cb039416485ab09da1462244c8fb2dc10f9e34e93ae81cb0b2429d82b30a7258f41f9805503be14642c5856f237610b433f841f0862122428a80c9144a02a4007829f09f6257428886a7068a101c0728749201e40248088ea72286400c7ec85d507ce17e4a15822929191d263df8ef51de23a647678ef91dee175401b87488f7f00b43df933a81cb2aa466e8ceb19de2c9c10980e48f7f20343c787bf226a3e8443d90c08f7f00b42ea942b223e447488d874921791cfeb1e8e788e2b0b6c160405580aa1c5439f87bf056614e429d800f0a2a23b44ae86a706be09b46c0442388461fda494c4331e991cfe39f87be9233596cad348ed884e14544ae85109153040c09380f08e7f510438a82c1240e1cfa3dfc2c90e2b020406480891b75015638a80c901020152159c7610565015638a80550a725e848dd842f0e7f10cc9c147158e2a168416447158592015439f46538e821cec3ce85f48a33032c1fc4055801e18c44949037249a003c49487890be6179c2f680550c9e116c29d87ac80ab18c400785890e2a0152225c1df059111267f0845d1fcd01561bf84490caa194402a82c900fa07740eb8291136622ba02ad63d0c9e14ec329865500fa0b041649753053a07749d7869d286a09ec13980551285112673c85ed1cf21e2400785e711da38bc3c4800f1cf214ec2f3937b1231111ea5d8306834309cc02b412f825e394a019c033005a3a2203ac2551fc5007e57e82170efe25fc4bd84fb0dd2060428c8c532c12569c534937129da556ca8d940110fe16d42c784cb0d22013c2ed802b024a215c43a84770f4a1efc454807522fa3b7c00f94d1129e2114420800710c606844a6844b256d007e24e854912f6191c9c49415087a31143908c4f0892111c00f4477824a00ac2da878f10be374c2b594d1129a111ca8784768a3301f45468afd188e585c28c4a8198da02ec5d64a7f87760ee44744a7d91d6394a53bc1670091009e03e802694cb020416441378d3e04da09dc26520ce28e409d4a498cf248ba520c1df254510fe21f92a0944f18748de4a1983de4e7a50ac181142a1de410b855f110621b4a0488b51bde1ba4aad951b139237cca7381a900de163ca4b81252aed285603983792c15283e10a86e906ee52b2504c7770c3a55fa42ecead105a1ee442e9001020523a65688b7f11d22dea130c783252e0982474c0ad16e9239e9688057022d05be0ef816e908f136ca124725a992144c39247a780c618ea2fdc06305910a162fd8284899f3bf451940838106015a20dc0650836020424a811688870224966425b80fa2a1c03e825b14fa211c2898a7e84b701f452486830842124c53d879100fa211caa9844314e6494c3c48f8d262a4bacb328bcb04b5110e03e8a830efe569443f8857110621a453f88e7234e4d2c9a684431502532424e88e923e25004267817d005e1e9a474c07d029e054c5328a750a7225f47c6484780fa2a1c541884715121e24340925314f2194c539926b14f621fc42b934b087e2a0429c8a652d0a369453a484780fa1c9c4748681108e2922474c07d0caa29cc1ea86411512554c5078a0911d22992507c07d236258ac5414a09950e1ba43ba854d11721f943868a7714f2599453a836b2b5523a603e8a870dd229e43bd865514e60f5432886410a9a502c4748a090fca0d941b5870d2cf2) (ReplayFast.packedGroup 6 0x276e34d9426937f1cec3a084fe935f1714b3c499b8a0a5252107c785041d0c46188941c92ab1bec13485e0851b064c146494f89d254ea499c4331c9912ee28284ba92273e6403987fe84b7096c54248d588c641c2458c039099a161240ec4d515b91eb62828f5509771354908801b09751d263ab951c8b0b16141ff45f58bea018c2b646c589f651ca361c6c5249623320f5c1eb11024724400465d84fa53ca26ec77d11a90fe651684dd07f2002c006899a8c5f107c9db45eba1321174844842d214104be097963e892f033cba980d2826314ec29c86a6825f04c4097949c891307744358d84890b22c403e93ca802f004c00b44718e8a007a224c22d09110eb614f83ac85730f2c15c43f1821e3792078c15101e1017602e8dd087332554041c07d01050e5651b8e688683086c6c74329a35e49ea145c00f05150b7610f8932802f005c4d742998d4a0e62148c22d1a2d0a3619495168463412ca8f4209922644620d5c07d0355078603e80c903570b2404182be827b07b4bb54129a7221484bb988810c2a09f48e48f430585044e1be834081d34aec47480b314e102862f885ea8107022404180a1164605a476e40a1814203b409e81130412020c59186070c2a04a416e80e9086610b424a80632d2e2d9c5b992d900ea2bd424f86fb07ea307a074c1e10c0e020c4df81ab027a04a405082dd01da044c10480e9164610cc24a96972232185411891fb0c5e1212118c615003e0d240b98075147608c45b08bcf077e12120f0c607010626fc0d5813d0252028416e80ed0226082488c80e90c2a1254b4b84852bc218ba094c0a10356006409e8083164610cc21692a703c2018c09441e18f42197209ec083035602840768b23057a044409e8019003e0e5428a413d857a043c3038a49030a03b4be98111057a007c28a813d13f9020e05080e91646181c0f088e70132020c1468169245e09ea146c0a103c2538459188e70356007c05080e903c25f4c04c8d7d010607dc2d096ad2bc2370c893837f0ede01d424b41e1857a02248db41ab814218ec143829f01d22c8c303949b00c6151423c84c509aa4bbc0d3905f1f8241fc361907a8143028431d80a10c0e11e43038b2301d20284a4d80632ca6151423c92f325de01d414641378e92306c60083bb16dd02860748607026e0a64050931f2bc2492404486070532004c9d98b230c2a112408b8209149215b40c282530d7e4a9c5fe8bfb12962f8a09bc607045a18cc6f487430e7a4ecc30380892b1e045c216849500c620744a740e98c0e03a428881372766427414c931f2ac24ebc27582f513e504de07485110a76270c09b814b8f5a268a09bc0ed043e08b43b6802105ba04dc0c38eb9029503a6074863b01da087c11682bd2dba0a2402b86e108e206aa074c21f0c0e4ecc84e83f10112078431a948510f218ec23c89db2dba09ecbf0853d01d20a4440d87210266451c8fc43f18c0e42749d983f09647181cb7c4afd88963d4a577c08101124992330c00f0c6618ac040965318c603240638d751896007cac246018c0219824d0c9a114552ba610d930111512b76a2285230afe598c260953302712b36184837e958f181429195432eea006c26089bb0ae21d0c33d943e9523013ca29942a926b586ca6984910ece5c6a030d44d00ba01846c246c98f1218b403e800f0be6139c0438edd126a1b2439382eb09aa24aa4d3c4eb12e34c5cbee9284927f46144b09146925f1a6c435492d830e0d6a47ad2ad1ef9234e24d93828e2f196438b46ef9c2e2db22d6ccf1010d162e086810925450d8e9a38363018e563a1feccef00fa2a9a1dacdcb2b1e1bba18bce3d1eb20782166c92d059a335c62b83a7198d0b3639394b1076a0f0465f428185023a7c7f28fdf2f763eb2140d7a929263b4c4699028846301f45488aec830b05a413d416fa18a440437d9104827b0d3c78a8cd482530bac4d5401f8502007c09e8433025104f639e874300fa09b49aa4129803e1684007853b00fa04a44e1848700fa1684a708cff0ba6185404481f723ea16b40c241298e86007c2d082810e7a13fc007808900fa24fc90f92f9022e0304166401f8502003c3a1873d01122b1c00f862b0c6604a447a827b2c2204f48544129801e1cf43a1828109fe007c49f86330c562b1c29d808900fa03f424a8129017209ecb08831700ea08c40b78a3b1f3508c615f828704610c5e27f9681228908c615f807505fa1d947f48b228253008495a40b980fa449c71782432d01007e29d8743158e33fc140873d09fe14d42628615011201f4273801f11ea125427580b929c218e4b27896122d20ff205cccff0c2a01f407e858b127628ec20382310ab6221444d80b9237a0fba05cc07d1e060e3a00fc4e700fa14ec5638cff050214d430a80890842144c275923d127628ec2038231003e24bc05c83170c8204a40f28f02925f536ca2782a2890f01f4243428181122b4414045ad8cd22df44d383b2850301f456e8f5301122b3447a849515ba0a0429d8cff0c2a01f41bf80210032268c1a6835312e224bc1fec4c509ce13ac31785ac850314ec67f807d0ada131430a808901fa139c90a88f5092a0a0424f8af5224e0fd44a58019136e2fa2140c28120c641ac75e83fd20c12b7639e874315ba2ba457e91a115dd2c8e5f990c295fb01f49aa4aef8112)) (q (ReplayFast.packedGroup 6 0x15a4a9d82d883e7169c0f997d48c7320747034453800213c42d3860512de51fc31c871f08a6115c29c96aa903b13e40004403a88e21646ca43a78d2a04ac25643998d3651d215ec3992a9d000670a842d00010ac621a8e14804710d46cb40019c0e008c70a8001025f077c275812e8003008c70a84351c2a389415e927f0002108420140019c4a0af493f8e1500020ac440e8dbc8563133413182b1119620ca000ce25057a000444a84cd074d232e3c788591b2522566df845d1b6d0e9e70a80011c4a0e9c21985eb1d01100e0008e251b66398473284cd0562117472d42bd805e00e46bd42b18a96152426a85231aa1008e6ce80231c2907a623084631c91008e011842d1c0d043e158918e8047043c21080231c4a117c01a800108c639c473283a7098a13346df81350a464844b31853f0a124d92087c0010866118c74040239c4a00d493f800108c639f2000ce25021e0af444a80231c2a07a4000803508be25bc93f8e6f237239ec6ee8421086a39846c985b5288e099c3c7838a8003153c2a68da3098e49fcb6b8001005e21846bc883f084a100c6d041e9821e367415e8e150a9e152c2a488cb12de07a424a85231a9107a629181e892df153c2a4807d03e6124c05a8abc91972254011845f1c1d179e9178f6d0bce1e244e986730f792256712842d085e10c420f8e771b223974a2388450fde53ec6dc96ed1bb1008e7268e250a9e15342a48433084210d472a8e451b0e163c0118e3513ea05a424a8c1d04ce373a425c6752c9d166e47380808acb166c1ff91df106a159444a43f1886a361a15ec2bd01010e9e1ff8399a31a511a15ec10f01060afa087ce25057a0e6470a8df91b9238141d3810f1b0600b445087e7107a5bf4707871f28ed0e9e04083999c2a0e64a3b8495074d0e661d383990c761e5c70383a707e238941cc863b0a9e152c2a48495003e35246a28539099a5ab46d443f1873218ec1d387971cd60fc47264797803e33c21f8ce2507e2131c2668e73205e36e21f8c2bd1bfe5bf441e88331096218c71296d71ce640bc1318db8874f0e6431d80d30a7207a21ccc07d0102385403e82bd01a63814249854f0a96152463a8d490a7253cc1d342bd9c4a232c70a8083057a026455183f10cf20e647038d831b9238740218da9099a1e5a465c08300a11e5e1988a0287135b3c092879683e7153c2a4807d0926020463a41e98eb6152c0f481f30e9e15246408ac50712358a42cc54f0a9a5b2214cc76705320d7a38fc49501011b369ed922b128d19665818c530c4a33da123c057043e091a2f8c143246517961a891c48bb308648ba45c78c3a19aa171cca105c632b228ec96f25550b8e7348caf162a0ddc65040d7968e5cfc5db40198032176406b8af1184202b46124245878248aa06bc5d900320914050807d01ae0ca446e85c6848f045c03e863b150a046a122c07d0bb22d241b982099cd2354a050c21d042a2d1a00cc5d9038e2e4400c820904860914044851d0cb209d4050869b04ea168ca9d80ed0a3a19643b4937f048e1fc42f2839f03ae14fa123c0ed2aae446442c8d98848b0224122827b085e3efc12a906128ce2e04a49424586ca090c38f42099722022412181690e3d00665c881c70be20064104410d81da147417180832c79006612280ed03c22e7c0d580190182031c1239585021a09b40c242478da21b2c1234209848a03b41048b9f0486147417180832c7a1c7c6c0808916c254ea104c0ed043e0f6c0648209119517c65c88243038e2e4428e86cd0eda2e640448f9f06c605a42f8953a97332e6425e905e8e3f03b438f4b9993922e466568b150bb202b46574b818772417a4fcc77725a917662ec8ca117022eac0b9930513f2319c25e807d1a52332c59b8b91048a33f469383af2db12e4625e837f1ee12e064fc912d18cd27e603e8d29166e349c10b862113f24a4c6aa49f980fa34a43108b37042e34940c08f5f1aaa1d5c24a89f88bb3176469549f9a51a4eda4fbc61f2f0d17662ec8ca0939303b4121837d0e3f147438f82e28bb32e0469285d901ae303c6938b3700fa34a42ed82172a351766044807d1a5227e44fb8b3701fa095469385d908ef085c0c086e90efa15749b893c3110621fc02788b510ae11da2ecc365048609c223bc1810dd2085c9b88def0efa4f3ca8d89c927861a442ec802b08ee56ba5c0d29317220df4607807d1a52346c5c08b36972301f469492931a362cdc20b8c0f1703349c10b826096ff53440278de296f715a4016943696ef01d43ff43a7a1b6342c1d38d2290bb086432380e110ba20425bacecb03263e025b8cfcd055e42aa31ec6070106020431e49b5936a5d525b7c26d15f92d862f88f9e8d9b002c366471f81121c7a5a5c081259d1b8636586d10b110916076800f04890356076800f2512090c06a82890a3a1b8438f46cd80361b32086c00f19ea04240868e830dc1210e03e85f30102502a3efd2c725e909063ef8843048113de95383a184aa015a190c13309ed0c2e18f830b06423d72122c28705ce0b8c1228769265a3a3c1d04b438c621cfa511c3d521e50e6e143839b0402288a599c5eb20292ca6ba9975505912c8e85085b5211d0aa683682a920812a160858fc90216428c08582af20ed299612a94dd254d292632a9588946f1d14a3f4a2d811a2a424fec1ab14c9) (q (ReplayFast.packedGroup 6 0x15c0fa8789085e0cfc45785c51b5619cc3b289d283eb016c0fa8227885e4c6a0fac09300a103ce079851115fa03cc288809313ea015c1b2805b1462078e7e48ec72142099c3ff40f383c6015c19a836500b6024c00782c9118658f40ed81d503ea1cfc46b87ff1f32281427b89dd00e6282c74e8ecb1d7e3b1c76887f9093603cc75b8421130907d60f1805b28964c6a0f9cdab0e7d07a604989f5068a04c439381bf00bd078e1a2813101261c9c0df81e313ea017a0f1c34500b604c429d83650e4e06fc16488c300be498c216876e80bf3f247bd8df12149016e0ef81e903c60254007834505ee14e429d802500be016a0f4c1e3012a0814049804500860d141a3834d026214e429d83470a2a1a64043976108aa4e0a0f1c1e30a7626ca0f1c1df068a0d2c6c241098b720fba049c0930212031400785ae8213042421680928213024c41185390a760224aab83b50356598c07680ef0212128a0a0c5bd1e1e078c18f87410e763cd408dc80904e9042603e808313861cf43a28e852a56027c1728aaf1fd1024e473811b012605043cb8a8502123b1c0f9934f01da07a406485390a763a4c2d28fc92142061413388d88283024c0628ea8812707a405f8093212e14e422a4093823603140078901040207cc08481df208a089c7639085040a17fc0498141027e41647e48f7b03ea41da0a0cf7b005e0f8c08f909f028213247e48a3502be20cc833878d0692013481041f3823603240f48083244a1a242b7853b1d264e0a08dc21f0112046a0f4c21f0885043e95d810e817b195405e410f816623a2051c4d9292900c62d186970b11008e26c899a800701f43d340019c2a00042108e0a8003000c70c80a31c0e38542198e1d0062000426c869b05621b740878309288e21143f7800109b23854011856915ba0e646ea845d1bc1043e00084d91c2a008c56e83991b1a11746cb40318002136470a810f288e2124018410f8002168c2d380231d022b742f540318002169c70a9447108a1fbc0878de103d200c473841e980465bf4700812f013239046df89f106560a7c2b495651b2d043ea2388450fde3854011845d006237540978e3f1b6e0abc4f840318002136470a8add0045000e0518003006207a46d7403180625b3c430883f0006043a018c0031c9a13140f48031024a38ec0f98435021e361c422884100561fbc43184ad0ac6373c11d80011c760a7c15789b91cad07ce1958dce821f043c72641e9800639340978022821f21641f840a3800251040114031804600043b58dae8007000c264803101460e9a018cda9004604bc01180011c5a0ce41904003800620cc3c780308007152c2a680a3094e1294001856307ed028e430883f0063511c0188859080610cc6c84031886a10e473b40238a96152416c8023177e153c6a48e151b3a125408740239b3a028c05d803108c6008c70a81e903e636fc0e28e4083e707cc00041e99b3a00c422f80231b6e071471f40a385b238542a78549176a028c24a8a6e81473674018854905b2118c2a78bb512a615345de80231c2a00d41f983e3000203f40558383014607a420485231b7e39f473288bb07120af40278e81086e365a1c1c2d90a92153c5da84931c290b6616c8e1500020e0c3a2845287070b640118e1500620fcc6ce80010a9615342a4849509260e0c6ae8463014636fc23e84570a761cec3a08d5108b6141c45d44578a92152c2a68d5d0a2614f21c1c2d91c2a124c24a80a30a7214dc16c8e1509263674018847b0a46118c011803107e60004355875b0eaa1d3c2a48dbf1cca22ec15e8d531aae199c8f1872e85b3008c01883f31b3a153c2a585491a920b6423185230a6e14e46a28383117636fa1c1ce151b3a13b400042d98a9615242a78d491c2a00c46ce800108be118c738853712de28da011c0311b3a00042a7854900460b6422f84631ce21b7c2d387451c56151440d8e3f08ae342431e83831bf9115e01180011b3a00c422f84631ce21d1470a8453892a124c20740a380623674000845f08c607a473840239c2a367422980011c2a115c23d9241014600c46ce84631cca39f471883a710c220fc42c802288af00049208e1501463674018803507c6153c2a685490d12115c50e846308a610d42198e651cfa38c47008e811b2e04ac51644ed8c0a25bcb89445788423852051ce151b3a00042a5854d0a920ce4a9182d92482324c00580a308f61254a648d5d158602cc5de85390db5028e05184570d124cfa16cc4f10001043e0598ac48063367400082d909da207401884950926102472281e91cae10d42198d870806395442287ef021e373a0f4c745081d00c66ce863905b213b46d785290a92153c55e854b1a92287450f80310a9a126c055896f1cae07a42918e51024a24cc21a84211caa361c5488e448a53367431c82d909da2074294854b0a92153c6a481b12ac114a66d7854f0a9214a444a8bb48a53125400784930002152c2a48895177e29bc5e080b511d21c7c72b81e90c3a11f42278529178a1d0422d83a31c7653346e7832b172522560e28e3a903b0b646ce854d0a9220745de8d47092a02cc561481d89da0b642a5854d0a9235746a38539092a124c6b0840f2e0e357a276c42d05b318e472680012846364427685ab1b7210bc20f8dd91cee39742c99447009e2114a0387ef1c72) (ReplayFast.packedGroup 6 0x4f1216ccbf305b22d941d78c0285b30eec2454291866e253c2d1808905210af611797530582031c6bf829c85230d248b7428180360c0414e42279d360a020f1cae115b20dac56a40e589fe094a049c0df0bb1003600681e306fe015c00580e50126449c89d822680171d140054227844e3af211dcf5b1f020abc7b942279226235a0f1c00d03c6002c36987410e7607740eb8227066e36042f292c4844f078c0eb81dd00161cec3a0800d0da6145411391470de608ea113c00b0da6362a0f1c00b0e8a0394005800d11860a0c02b86d1044e10b4342865303c5089e005873b0e8214e4072800d11860a0c12884a32eea1ffc219845b24da0d4427b41fd927e1452006c00b0e8a0032000c001144507d6000935283d30004a0a41d580021f7208dc0010fa1027e000875c812b00043f2405b80021f8a020c33906bd003629d805b012a00341be809e801b0754005800d0e821cec7548041023609ea0eac05b044d0256006800b0e761d0429d90d700b6116c03f86970dba16ac8ae405b801a002c3a0873b08b614ec072809303ba077c0eb94bb00b6435c03f803d13de55a404a8b2f06b207f203fc27b06a209d202dc0930016039439d800d0e8252ec02d81df08b601fc0ea89ef084a3cb20eac37d21fa09c203fc00b061214e43a0853b001a024c07294bb1376077ca208255213e42147bd8fc90992519a02dc00b0da2024c072800d0e821cec22d8539001e475402d807f2ad200f4b5a405ba88217cc469400d8016024c007876d0ec6003402d891d03ea14e4304849b085e4e0a02dc05b001600342d180e50ec61db404985390c1207540ee944103be52ec0f4934f165e54540b1938314920b920f4c0e50016003cb2e860b062e0f9c47d405b801a16fc00585a301ca003c32f8657121a1b3c34e93af2d4e0a44152899505b207a2006c00b001e016c32d86570d9e07d415e800d05b327cc3b1876d001614e490d84f90945003615e800f0016016c0fa865f01ca003409882d8801b0af4007800b00b607d432d86570d9e0b7c34e890d0b560bfc1a4800d04f50bfe005800f00b60b7c34e890d0b560af40fa865b0cae1b3c13a800d8fee002c34e876d001e4d3c183800d00362ffa16fc00b057a003c02d81f50cbe039416cd3af2d4e0a940fe42bd80b60af42b8829101ca197cb2e934f0126003c00581f5088d0af6007800b121a1a74148c00f0016039432f965d03ea2cbc0ef81fd932a07a20fac6cb0da2243202dc1f504f610c40fa827b03fa00f404980e51dba016a0fec1f504f6002ca1181fc83eb07d43b1876d0a7218240ea41fd8a721db43b184b083eb03943b1876d0016024c29c81fd288218240fa965d12fe4d3c4698da50696058c59782e483eb29249c141f383e63e447e141f3807600dc7ba41e99212058e4718dc106263d6a072c51101ca481c16040e581ca106400581e906765fb428883490592090c9d7816305824deca2f41e98a220b0433f80c3019614e420c800b001e03940f486cb0da21b4c19b93af06fa23ac1a8829105ae517c2bb8253002a445498641e9883203941358511058219fc06180cb00aa002c007837f06923e7c12493af12620094a2f8a1709b24dea072c0550832002c072843504ea0d741bf40e581ca14449c141419eea3de422e8f80813f128c7a5825080b74e0c80582508017016c005853b0a720bfa02fd1b507ad016e02d8727037e07a41a2813100be050402d81e9068a04c429d809f0566414c34c41e98282016c04f82c911860d9416c409f812601440a0805b0e860d940058093001e18c42f981e913ea1a1c71497df05b20a9c04f83032d4d07a602d81e8828305041be800a8283003c0f98099028236141a588eb069e4ebc0659540828303640a080a900b60d9404986bf080e497c49e889d0bb233420f9c1f300b60d941608b2f05b107ce04980510283050400586c9012616b20a0c7890016003c39f85ef0e8d016e02d81df0592016c0a081df086245720eac4a3085a123a0a0c05b03be07cc98d800b1f3e016c29d8093001607cc1be89f303aa076cb1e81df118609d4ba8890309324d943cf847f028107ce02d800b03be230c1be86711205016e04994fb010d002e0f9800b00b607d41b381f500164c3c5bb400b83e6016c0fa800b01260b7c102857905790b7e005805b05be010c0ec84eb24590b7e0f9805b057b449c82142ad8a1e145211dc553258907ce02d837e81e70b6c50340bd91c20d2451d400b83ea002c02d823a8017016c893800b0a7607d404994bb00b607cc07985390e861a9c26089bb13860dfc05e40f399e203ca005c1f500b607cc35f82a705be14ec39e87430c0e481c15692430b52002ca7088050caa390a156c2ad1e02133490941f3857a0c7c29c963d0a7607d402d80932a6e08ec0688045297607cc35f840713560dbc1c792130bb61dbc8268b7113ca130218fc2b303ea016c04982bd015226f435f831f165e55a404c8df5007a151cbd08a6514d10c7e6238a8d18a230ec3c388de857b016c0fa82bc85b31afc48442bd918608ee35f8367121107d602d837f083103ce35f841080b703cc20c81f501e6003c02b823b02d6016c39f85150c4e18b47cb9529115e1e240ed81d50e7a268c32a92c480b7024c02880f300ae07d402d81c111860ac614187fe847703cc1a341f581e6))))) (q (q (q (ReplayFast.packedGroup 6 0x60c0bb410d8bd63ea2072d07520e2117483e40d5a2da0352068c7810ef635c2067c133066a5432022c0e509ed005e2188025002e0114754842f09ce10b40678161021a1d340684161804a10bc216902b0d06005c13d81c109ce460c0228ea9049602a400681df09120d1c51d80d914ea2fec3e98ae8821b04342968d9903be0342086c00f1f0e534ca2640d19ef6419c8508ec7214a26a484f4025885a005c0228ea9085e107c07e9067122a47ac7e44017808a3aa401280fd085e107c273842d002e15140ef86bf1229005e01280451d5205a41bf8045004a10b40678719001a139c74985750ade07dc8158ea902d20d94217841f00425c6488885150a661bcc25b8f6708b624041a2910309ee043400b82ff057a1ffa067c4e71b6a003429e4067885e380a012c067001e0114217841f09ce10b4749902b04ea15bc030851503a6033c06880250c7e00340ee81d70582361429e816105b612dc49a828120c9074e27d8099003a34320b0ca43040e1c544e5406789ce33c4749856f04960a5c0228ea9083e0dfc0b08cd5068a0bdc17a81dd001e1f2452180250582019c07a945e82c3074c0ec8579248e05841038f2105821cdca2f429789ce092c006820503f210b400780451d5210bc0548e9319e215c4341834f14820a5c04d88ea852f13dc10281f910d60a5ca6a8769144a0ba45344297868e0d2c1a2409590e2025214ac18305dd0a26006863a84e724dc207424b808a034c06780812ea5076e9db871083971744aae956c807b00f4164416d964e187459541678a82554c20940a7a85a21f201ac035005e00ec743404985925d4c0658910806300c400983651db9004e009835d0061004e1b2816d0062004c0068049014e059caf281db0c2a09ccae283d505122c046398c5904961dd4386880b052e072c63c864d250e025411e86e9209d072e0b6807d15260a5424981ca852f231c6398775281d0a261bb8288852b08641098b008397004c13981db0c2a05b400680a7039631cc62c870d11f2097c37d90a08397003405381db04e618540b6837715fe2c3447a81ca84e705b400680a718e2318413941db82da003405381db051323d45808273a45623e20edc00d06ca029c01880130092059caf2816d0d065cdc13c823d03b60ddc61e824b10164a1c2498c64849746c4ad388f883b701f45498b0b191a31c46208c6104261dec3d18825239e4a1c2498c7682db01240098031001a0d94053816d02cd06c685786fb215505b6af2807d04e60d1c19f960106aa1a0c98f8579054d059e1b282cd20fe41ec37d82eb080d029e053803100260d94b0040a7835e00c41b28013001a5f6c341931104e6092c6fd8a45276625e41f485a92f65012602480a702d60d9435d40a78062004c1b2827304f6012403e833d06aa029c01e899c814f01241b28013006209cc2be824b04f6003c05397012e6d029e00983650062012419e82f504f65794053931f2e6d029e0248365067a0bdc009803104f6029c4f7404986ca00c4009800d04e609ecafa823d0f7e012403e972b01be01a44ca80f1020a1ec48e782d104fa2cba024c6db063e4e72018c3650062015c457914709ce1452018c36500fa1e44009800d006201d40b680df02ce0124141416786ca449c00981672aa6599403e8791006201d40b680df05925d4c16080a92dc21a043b98ae9093d059e03e808106ca01f43c88031002601d40b680df001a059c141404980fa059c3c8403186ca003489380310506195403e8791002601d402482e701b2059e05a8791093e2fac3bc8ae880930d948938049230a0cf46e2833e8093012430382db06ca449c018824f06aa0bd417c829b128227b40ed9102809309f4009836500ea003489380310506195403e87910d02554c46187732cca03c424f80a9019a157c5748beb072a0cf443f81ed18060bb440c870d072500c6126824f001e00c41448ed10afa0cf449282f70e720b22018c655001e0b9c160820524b22492009c5f306ca449c009816700ae10bc45785c500fa003c024857d067a249417b97530592018401240138be6449c14180130ed2195432786732cca0a5c59740138be60d94141912700ae10bc45785c50062094c00981b105ea0a5459785a10cee25820d8c5f306ca449c0b3833c806317cc1b28057085e22bc018816706ae10cc37981bf0a2a13a43fd40318be6059c03e803105ce03640d88ea0871f605457c8377183506c6006849f03620d0e3c385c28363127c3c880a915d100c62f9842f224e00c4255845b2cca19f48f99382806317cc02b8365224e059c21788af0b8a003c3af860f00620d0c3b28dd682cf0d942f98057085e22bc2e291270bda0e3c141816703f2076492c88c307d20a9a0b3c5f306ca449c02b842f115e05ac21381670b8a0584468851503164ce40d88206871f01f4040838f086628ba1ccd24705910e3e0b381610b8a17cc92392d304a626bc009980287131cec3a0845a87070924496402789d2009a105c20b06e257b21aec07d16950d660f7910686a3455c1e391e327ad0d3604192a882bf419c7638f7b210a057c84f43398ec61db44e3922e86431e042ec400b80fa18c400580d2863f1b246fd4317a4e61c12189c00d01a50c0e0168e968093032c02442ff853e133a172d09f1ef633b4552923885bf1dfc03983791432) (ReplayFast.packedGroup 6 0x109c84781db009e1a248cc97b301fa269a0b0c0131d8e3f2401692c320ce428400890850b564eb482c830d296e22220afc0131d8e3f2401680372586419c0a1819302be10bc85088ad0fda1ea4a3880b6806f00dc84f80131d8e01347bd802b0992049484285ab085e3a4c4a790a120ee3c8c0e28a3120b237047e48e03231e08a472785930fce1fb4a6187af0702232481190970d1218bca2e4037802600dc0b0804d1ef6380c21781d882c300dc00992c2806f00dc7bd84f901174214045804d20ce0c2425e40379c6e00da09dc5ab01d3050c7e48a390632419ca9d9058806f427c0459085006e019621790a0806f022c8428fc90b2637aca2081c48027004c1d08fc90862421401b877128cd00de218908500263dec26284cd0992429484f869b28ea03a403283a11f92004c7bd803704de428421890850ee222243f3878f0992427c135902109f614148cf908e80cb10c403240e9a8e64e0a032c43900b300448424013811210c4842843900264294008804d89e20cec0b9800d0db5004e21c8431210a015c12a8fc90022004c04390cd241d004e01f8429211e10e459190a1086242141f1805704aa3f24008838b04d635a4043878f22b2408482c90a32a3e5394349845d02c100461f9813b0022077c008804d07e604ec275858b10c9004602683f30276068402c803f04ca42847e4803b20ce0944bd984eb1bbe10a43028b23002624e492496ab213e07f4a6f97cf098e4edc8528011057e31aa009c4eb1f92004c5188a37037a3392026c3f3027609947e4906704f60134791811704a25ecc27580e9001a28c4a498013146e21e4427404d809a09941f9813b21423f24112806508750896763859f20ce408412e88cd098a077c02196ab23350136763804d009e4084032908e81d3166c074406587e604ec032827b044a09948338259022e09e40068013081d09e61f98065044a0964bd984bb213e045c79185cf249203a40fe841b098e461436f90a484b313ac4d381df008641dc0fb8083003e5e3c991422587e63d5412884eb0136010c5159676827709948338f7b147204ea101c463010e428a0fec3092461071679181c520ed076621c81830b46421484f84c902863f2471b946704aa44a490f844b05ca41da0c1d0a5213e10e484281831f920cc4264946722520c743064183a10a427c26481251d8e0a34833413b9f92421443b87ed0276428483387a91f92050c763827b02be064c5008259211e408428284bb0ae504ee7e4908510ee04ec85287e70f1e060c26284c9213e10a434d908f164651d49c1825128e6148c04d84fb08aa11b42004183a8ce421209dd0a120ce42140a186fb099a04ec2148eda82cb26fc8b940b9a0b20c3c1b282551d8e00ac0c9827b1f9202e484288770fda1ea42139471211d02e61b294e2816f107c847405185f20d1200fc47101061cf400f84211d0a14543798b5d0449007e0448471003e003c3a1873d030618ac31981fd0a2a014428683a31f2e05940ec8dc32ec202dc89380b904f107f62388183084e14540ecc08308e21cf474286330c56003c0b28224830711c403e87430e7a060c2d0879d067207f20c1c08908e201f4006800f0e8614fc2b6818319e216a45548f9525721c74261897a8307022408b80890876020c238873d1d0a007c00687452d5a0a5c2858b5d030612f41d6820280a3020c354401f8e7a1d0c140801f0c5618cc007805108e2106430a8cff0a2a05941d18173049619041708f7080a3020400fc00d05021d1400f847100a1007e153801f1e5e076479d82810e8a0ad42d494fb2862107ca708f711d163c2451d893b227a3ccc78b82a116f22dea15ac745054e007c79f81d91e760a043938f31057a3ce415a8691098e3dc4028858f0112492474583090d850af6140874500a214fc29182a7003e3cbc1408615010633fc351866916fa3cdc24a83f50765007e14089c303b21d14069801f0f2e3b8c04482bd23f2130429385091ca6370a15ec74501a6007c771963f0f2e2d34771963f147626cc90942b59e7e3cbc7988f39065e1a4445842a78e8a0a040ec82a7001a01444e1800f0c2a11c429f8cff056a3dc416682bd05960064168842d169a2b1c283852709862d74320824b05c33ab45dc42d18e8a0a040ec82a7001a0144238800f13860b3415e82cb00320ad404480a925720b445548f9509850b466e18b4c859b0224243849508125bfa15ec281054e3b0c37989a2856b49243798b5c854f0a043a28051052f11c428a42819f5618b40ec800f050223bc4e98e291346173421a88ae85031d1439e90370c5a0a04425906685031a2c3a281d90e861c9c34387bd0eca10d414041d98e861cf43a287270f3a076421790370ce6189c4e984390bce1a2c3b282819d7a41848379069216600bc263858483b31d14028800d0e861cf43ce921503b20d3423884330ba6185414082a711ce11c414b42a78c2a174c23881d9069a24ec140c17304963dc45dc82810c923d2400c42978cc25ab2125c173260a3dc20ecc5d30e8a185432081d900a20084238824a850333fc15a424b99fe05cc7b89305056a2ee20ecc5a100aa593a0ebc30902e5060e0b98182803b28cc9f0801c83a73f3c18d905c83071d2c4ca8f7082ef187480b86fb07d904ce170876d045609341af81f90265058627a95248267)) (q (ReplayFast.packedGroup 6 0x7ac2ac412b96da306461c83eb1861048e4eb8047134104861a380472b09045e1e582110c3e27dc3a997fc81f710b40084025804a045a074c27d2595033e8eb8b5b06d62caa05cc61d13f102de21a8010812b01f4144408f87f6399c5a2408b8f6e49a2033d5b323ae2c9c1b58b5680cb2b841b48bb080c722cc8574059a9a24222023c04313f900d6147839c805300d4a628ea300523c32020c4e9146d00de18c8e94803b1a243088f9280273dcc7c48325061e3f52008c041002610bc00885f3003a135481782512f66286c3029543001a5aaa009c04700820044009827b04ea01341a490a50f3e00dc82c4047803a010409a84d50022004c28289db083e109c908827b030a021c9c1404180263b1c00e84d51ef600440209067017212fc282908f009e064c7e48a39008e2544842404780222784020cf7b003a135402083f9008e429434d94752882123a023cfc900263b1c015801104aa007424e8e130662167451487e70fd21e3c3c9842f2142107c847806300b22dea020cf7b1f92004412a9085008238dc43b87ed1072011c13190a4808f4214008825504da408400e84d50d3651d4851845d084e425c362804680833dec0098067214a1dc476d80650081019e8428fc90662133476d4059ab9e50aca6894970d1e1a3437c93f50c8e025201bc69300c5004601b801d205e004402c801d085e166cbd986050bcd016601b8011085e00748178250806f0044217908500b2131400e8f7b099a429434d85a3006d011e84784832109004602c80111ef6011c03290a5099a107c8424065898a007434d841f210a51d43d64047802201647bd8771008342847e485930446004c7018ec7211e013c1f2802b003a12747098569122a2dec3f387ed0fd2084c0a3818d0f1e1ea43c9878d1286036c048808f03a90046850801d00263b1c09a8fc91c0600b402390670022421420f908f00820c9c37d95ce808f004c0328043008e3c8c08b82032109019602690a521423f242c980131c06007409a8059098a3b1c70988471ad205c4184907720b200342b486930fd6223c031850500ca1b04396872b0e5215a43f4879313c615842d885b303e9019626286b31851018e0098ec721423f242b487e90f261fb43d487e70f1e164c01682231c06007424e8e13211e2c8c48a83e50bc25344a4b856b12861bd437c864b0bf217f40fa405980c63dec03280592142007409a80131f92380c03390670116010685284e30b561c1c28385090081022e2c9801d00263b1c11c86fb0fd61fa444787930622255482c89e7211d019e0318f7b00ca0164023801d09b604d402690a502e241dc0068c270e5a490c851405980263b6c02c804d0f3d019603280631ef610bc8339085003a136c0098fc92586022ca4890a480cb004c76380631ef610bc842802f003a13948528fc9146a20ec3f7806520ee1e7c4b488a128ce338c791904522520a7c9d98083019901960098ec7210a00bc851919520ed018e0098ec700ce064c83380651f9210bc8428e3728ce44a40318fc9219a338a032c0131d8e019c0c8818d003a127470990a11f92019405b87c3211e2c8c06780e90ad224544f187e70f1e50aca6893f501c221bc43991530236048408140e9803a135c0a1813b1319033e009843a816f050c05b905900263f2418c841f1db502de00e8505002604fc25f802309ae1b62033c0131d8e00ac03287c31f92050c033898d02b6048c82c80b715e244a41a492c2816f135400e40678026050c03385ab0b461dc476d4067803a136403287c300263b1c01580e902b6048c82c953b25862bc2032c8370fd600740098ec71f92019c85284d9016e16ac074856900c902de51a908480cf3f2441b87eb00263b1c0158a291c0610bc1ff9084806f50d436b94750d0a194a00ec01d006e13a48524037803a004c01b8fc9016e13bc7bd8067145102de7e486ab003a131400984eb1ef626340c18eda80c703ec8e640378fda20e4355801d006e018c0c184eb1ef5018e273801c806f007426280131d8e428446684e72109007684f80131d8e00dc85286911f9200b42ce801d1ef6263409284cb00c61f9c3f687eb10be1f14447894d02ba3b7c28b81bf0e4e150a031c01d1ef63f2401b90a5002628a40958e02803b004c7638fc9006e007485080630f3e15a2031c01d214200dc852909f00263b1c3f387ed1072018ca96908480c72034031909f006e033c82c899705e1018e01b801d214242947e4859d00263b1c8338011047242143f4879312aa02da00ec0131f9200dc852909f085e42142638063132e00748949466803b004c84f8037214a10bc0318161069e09b484284c7132e057c0218fc91256338c393829f16de0074123857882c3421426381a11f91057e217908500263f2408b8251010e0682031d09f006e42942179085098e05842e281bd045e10bc12897b30b4218142c486a10d4a12ac8dc8a1b00c61c9c0af41bd885e42147e490a50026010c6b481a1a0ce4b0ca484161a14a10bc84284c71f92004c8948161008635a4a48906682c3004c894842f210a3f24bd99493053e1e84151415fa13e429434880131d8e421401784c720ee419c1918584825710bc0c14037806e419c84f80131d8e3f24961815f1ef6058421785a3210a4eb42cf9059061a04ac34a88770fce203417983811192) (q (ReplayFast.packedGroup 6 0x8ac153837d0ffd020e35986ea80f3003411582a70112020c03c80950bd20a8a04ad68d12bd020e153811880f302241da800d054e01f404a82a901060a9c044807916ea05ac3fa89e91ca6062428a4079885a422c0448ecb023a08b405f80c502160034115821f037e0c24956913f0d3e18fc03c81df1f0101e603c84c50992369c853407981fa01e40ac42a99a2a047683e800d054e01f43664095a7b612144a380ad2f45020e1538083057e140c08e809505510afe15182a7012a01f411c800d20da4f6c30e8e6918e504760068095023a41b2041d30f011209ec04182a704560034150906c857b229c46d42b580120224219836c8457022411581df076908ae21988230216031405f84f704560ec2153c0890a31047603e811c854702241da42a180fa180a14cc07d15be2b644098ada852f252c1fa8c9e851f24145738ec8823b0a3c08e8238851f0a7c366428d89f650aa144c00d02e5052e0ef804309d65612046c08d02950a1603e823917920efc6a0428196a6019c03287bf12425caa13cc0df12ad047608e861d245631ca137ccd107fa2414648426d975a0534668413f9e52002409f41e3842204a2032c4b303c60dc403242658c3a4a42126c9b71819009606f88cf0bb20094412422793aa053c0a98b92841303e42114047808e27420fdc009059107d632381f483ef49ccb448c148037148c85b801b08a907d63be866e82df05bc1048d28808308541e180411182118498c41e180120b120b7cd2916920ddc6ac400981f600220afc61f16e9052e30e83cd050904ce24980108103000c04040f795b24d0456740ef86ca056a075caf511e5021e10a925d295501060fa9332804b473c96382d4803f191c3c19388802b10cc0084009810e000e001807d0081000e0448009085a07dc01281e1011201f4004842d0006007c13d85a9290a020c31b80eb019201d4748801481d707845778008802b2e9c0b7813a801301f400f80150f16145400f807d00125d24001808903c2009413d9485069a0a7c30a822712c23fa419f912703f5005603e8025003e0024ba494850f1624fa004c01f03c202240048513002a0f6c2a24015804a03dc00480030112108428981e104f615bc077807d003e5214300813304a64614ba286b50de60054075878b02be42ec10f812122fd04ce0129147001303dc0f080250112020c132851500120d340768133049a0afc06380c10222248a004c025003e01f4001878b011209ec07794850c02094c00480eb030e052c136835708b64bbc14c89ab043e2eea136cfe9067e26aa132c003011200940f0827b053e1454113c08901fa131456b822681ef000c04481e1004a09ec077801f087603dc91e8e9b0a2a3e1497789aa81ef022428988ed0a8903be00f80ef08a6000c044807d2dde5e2421d40ef804a078400f8089000609ec03e979f081a0094229800301ee0224077861523de166cb3884f7018e0304478835b14560c043ed8a3b241103de22980030112020c03e80f72f12389c21d41e180fa18ec00fc025003d052e012800300e9009601281e1157e0084238814a804b04640448821085a00920f0c74500fa18ec03e8758800707842d0808900fa000c0b4842f0be9000e21781e10e8a000a0f0c01f0232078421985a10112020c03e80fd053e007c13682650ec2170490a8f3d04aa2b444fe81f70c6a50fc064933f12e6069c6f390fb220a3b842c18fee84db007c2d0807d2e91099600f807d22be007c03e847883c3007c03e863b00fa010497781e10241097603e8b3d175e05346694239990a31bc11c8e6884b34c040804247a6fa4f1211ccc6f16120ddc645413d879204f2117cd5b18fa356c30e8c7e8173083405980b884533d24171422586ea176c38583df0eae1bfa102c3770275080e41792ae83fb0ddc42e41f5ab6e470209ec779027a4e9a0d9d1f9097e06ca0f5c0170875076e17a81132e2a0e0c02181b72f5623fa0ecc4072eb6101c68c8d42838b126c00841bd8d7a539c3a8825e8343087410d8ab8830b01f4189403b805e00ec74e41838efa461a04ac0c9012900d6391803481a31e14068417180760c0a0aec4d902b905863158716816302c41069226800b01b4002415f8a6237b20aec205125d051e1db8e90827f5e4c78c4085810a3b2209dc0f5186104ae4cf939103da262444040f5827603d4095413b81ea2db409f814717be306409d828724560eec8248406827704ec0ae8c35150e03d425c8b6c82bb04fc0a38bdf02ba306407a8b6d02be571c203415f828e2f7c60c813b186a03d45b68211027e05741948825239e008496e8bef0c920584169815f047a577482483530de25f0c443416184fa41220afc2d3047a38ca0aec365224e056eb5890490de21bb4443414782761f5c61a80f516da08440a3888b0abd051e4179549183104fe6048c1901ea3da45b6413b82761e2407a8b6d12ea2bdc60c813f184a40d45098c09080e0f4438d89170da241241478e2e827f30643c3813b01ea2db4108813f0a6a1b4c61683d10abe1f54604413f983203d45b68407224e571a09dc0f516da2f7c91a8c1881eb306407a8bdf001a091461c40f59832003409d8bef01ea48aa09dcc19043a04ec61a800d07c230e207acc19187225d4bfa83bd07364c9420382fb01ea1ce4407413b983200c47344135a15a) (ReplayFast.packedGroup 6 0x155208ecb3b0c4a079208cc041078e007408bd22b16a503b612f8753302d010600e8995010a000c020906c817f01f44a38003003a128483e408586ca0074044807d155e1aac05f8085128e4f6caeb8658810b00740448aaf0d560dfc1b2807d01da021408b83c101a20f644138891128a2d446778cf91ad5045e1b28089003a2abc355837f01da021403e8cd11a72125468e864706a1021600e807d1cd2045c08c8cd3010a2c7a08cce692c4e045e00e807d080e2cfc69f83c7042e0d443a996f281db007408b80ed080e575c6a14117803a01f46b68d3d19e60ee47a392d7196e190423740ed803a01f408b80ad01da350208bcb412bae2caa076c217015a03b205fc01d00fa08e402089091912236c05f8c6d010a2c0205fc731077a06b2042c38d0eae0792020c07d047218746444021805e0fda00ec041003a1b4c010851500971cec3a086f308b50076025801d017e002421684a2809704bc15a80be803b02fc00480850096022403e8117003a4a6c021836d092a154200ec09b0222002400782c1018e23ac00e4117808202fc0048085009610b403e84950d123c4416382a5056208e467f83a524020ecc130866881eb10b47c540bf810a0d1c05f80030296230c03e8433085a08e414182bd056102fe02592ef024102563199138810718844ff4041810a010203cc70d2de501060258041012a01e405f80f518362d940418aed2b4e21fc43a8cff092a303432388f702ee304c4be8e90810703d457695a71102224408b87510dd230442898c0f0c3a020a08bcaed12ca259c67f80fd29ce303c23b969a817f02545f58095008203d402580bf078602b456740bfa456010203cc09500fa03ac0448079014f005413d407980f201f4020804b06ca029c5d1958c814f025403e80eb011205a419b804b085501e6020807d00f20254075804b19fe35045d7800f0252340c1be807903b606aa04ac04100f2012c03e8095014e02fc6a08baf03c6340c17a839a817f045c0538041017e563208bc0a700f20254025807d1746000cbbe40bf84aa01f457a40a7808201f404a87d3009633fc03c8495014e046405f922b2a12045c4ef41198abe542444286471136171c69140bf9cd20102053c041009602fc0538e68817f022400185d31fda02fc062c61d1a8502fe020807d012a1f4c03c804b0bb602fc06280a706f22b649c88885113618742908667165a045e32092dc818b02fc2ed804b19fe010406287492a11031667f8495053257a4a848647166902fe020804b302a176c67f8e692a121d245a040958082012c04a80bf1cd21e0c67f855f1106221445a889b018a045c1f08ca6822f176c18b875709b903166a18183195102fe0258041012a029c67f87830abe221444d80bf06f2243c1f08d42817f2c4c0c18b3e814f0dd41b9935d2455025624a804100fa09540258af5012a029c025804100f201f457a8095017e347c6528baf03c6340c4be89811a6502feaf480ad178d029e6a080ad1ae1025603e8adf16b257a459e40418082012c04a80a70eee02fc60a8bad1a76176c24a8d1d0c8e542c30e8d311fe2227c448982312fa340205fc04b0082025403c80a7093e33fc4c98cff093e5e543a986410c8e192405f8cb525ba4aa4688827d07222f0a05fc82b1136029c24a8a271839029e24f8c33178a34f46b788dd041d02561be8edc80830104042c37d01124f7a020c07d1a7201f45a880eb06e601f403c8b5100962f046b695bb0082358c41291cf000612546a580851a1e54e4a798b9719650216add8825103220b43ec87df1bed01e603e807927b6000c025858720f901e603c80bf009601f467f8095022e0f2c9c88085110248d46818803014e4f4c15c865d1a65025667f807d048a2ebcc0b8647023901e603c804b018a025408c8ae3218e2eca04ac07d012a350208cc04b19fe02fc03e87d30abe222c417954901db01f424a8d23128e0fd2062c1f1226d02fe03c80bf17c231cc8638b0c817f012c4749391111620bc999821100fa08e4c0b864702b1021629093911102472494e82ab2ee501e60258cff04aa0c2403e8079010a161c05f82391ada2f045a88d39052620b441387d910aa200c06240bf892a012c042858700f233fc12a8309017e1e1414787a31d92209c320864710064aa45da8d4f18ea09f415c40bf8b0e2eb46368d3d1a3a2a0459d87770c8e19b4452889f0fb2215440180be810b012c03c80ed023233fc0428189246a5e1c32489c9188506260258cff00f203b408c80851392252c5c54085831223a41e0808483130f0c042411980fa1f4c67f855f2f0e22043a986471122046408e873502b31254632411d892a2ea208cc4951a4503b603c825500fa08e40258309012a2ebc6a08b3d07964e4444091c910062144062c0bb017f11ac15d81cf28cd025603e8239048a031203cc04b00fa01e404a8239014e02fc062c285245502fe03e86250471029e03e8946812b188430e848500f231cc05693cc80f301f49ed404b801a01e41be804b04560a9c150404b8112012c0d7800f012a28341da80c514f9025603c81af054e02241da81df10a60cdc15a404b892a01e4004822b054e0c24216808901fa025416580ed038e555c7e78ecb21161fc42cf91990096013c16e923d21250256153821f0112029c04a807900122cba04ac07906ca)))) (q (q (ReplayFast.packedGroup 6 0x3dc053812f02e208dc3f687a90f12494c8e3813b001a1084054800b00fa03d40298a832eae305408685eb06423bec66c912281fb029c00590511cf103de0058ffd01521e2492991c7001a2ccc029c07d0cc603d460e8b6915062fb40708e1f02061ec48e78857250e469cac9889322b2014a07ac00b00fa198c4ec825a81ab569c4429153048d033e005940a819b10e421a80a681930c2436d40c781ee458437740c1802a029e00586828143002c9674089801a335a03fc00b0c7501ee0598aaa801704cc005403b8b6a16dc81940298b722d8c2ef8897113220e43f783f72a5e3f0a005c0b701f6004400580090cf209ea005c0811372004433c80090382020433a88af047a01f40058bdb17aa29c410d80e10ab221fc44291cf22a64a1c0938bcd0152043cb49803116cd002e008807f061219e400481c10cea22bc11e807d0cc600ec5418a7b00f6156443f888b239e20bc9438a7300165a4c01491db16ce4b645b988890df63152005c07d00162a241ee8a7880f7087453c403b802201fc18486790012070403e803b183a02d4070807b020657cc10c8aec80f7307407080b50cf201ec30a87b322a62144442846b08d210f4044800b186604ec98981f6811304fc8ed8a3f1e4d00ee03f8309002219e400481c1010219d4457807d0c2a086c044896d12d602d42ac89d910fe2204442880310a2454c2358127007603640f681ef01b60374173827d056e21dca3387e7067e0d1c3c682ed0286033409684c71e5501fe008867900120704040807d00fe0bac5e78a7517ee2fec044c0b504361ac42ac407f8012004433d8675115e1a5c387939c80f7108400840678852107cb0888ae8027004c1858f7106560c547e94047a126547c812404182fa05fc3cd400380063614069401d802a09d200cc01100070074001842d094612540018019232e007600e80190192010493e401d8032042c064801d0222011c033807b1ee60104001801d011201f451d8ebf20fa417c0c9816c80f7019c00c80c90082150400c80c9003a01040d3808903765cf4729835504e201ec09b4067801e0064064801d0182031c02088eb1ca6019c0d381bb0a81019e00c810b0192007408880471ee6031c00780c111d6394c0cf836519fe02a4020807d00ce097403f87d30abe22048e488511122388c5d9861d2ec611a45cd843d1c9501fe1368b3a80cf006408580c9003a04440238f7319fe02a4020800300fa563473f970d105a1f640e68bc50c3a41f2020c06709d2010400c80a1003a0dfc0338015085a022403e937b00fe029c2fd40418032028400e837f00ce0a44044800f08de090c02088be814f006406080c700ce028414880030112003c02083631ca609240db94608143006420c80a1003a449c05384e900cd029e00e80fd1cd2092a050c089014d019e00182b3092a007405080890032449c1b2968d0082035403e806706c20d7c11e800d02462d4c032896310fe473c3df836514764a1c59040a1892a00640018bd701120074557800301e901060c3829480330464083804100060074216811d0252045c00c800d01ae14fc84a8140803304a408e80cf003a01f40508c7b19c205bc0908018822f045c094c4eb02523dc408e80cf0082000c00e807d001a41b473f86210f0a3144583827f11d104a60838089003a2aba090c6210c9205e2083c119019e041c734807d047204640678041003a33bc6b583b9169e20b43ec800d00fa08e400e8cef16a257445e041078232125435580cf024204a4a8088251056473c44d814b0c42041cab88f470cd619046a68cab0bb611bc60e414b819e1e1424a8089160e31d46438215044a07d45ed85d31f3e09d42ee8c3e825304840678041003a003453f85d68243046408ece69019d04660678041003a00345a9922b14fe01941df890281fb05cc7b880d7844e035a067c0cf1676007407e826d00fa34e463680030c423e040678c6d00fa34e431080fd150200740018e471e51045e00e82890081033e0678b0100fa2cf407e8ad91f1e191c24a8b34819f033c00e80fd171e311c03e8cd31f1e191c24a8cc881fb003402040cf819e010400e807d01fa019c69f95a7110622043e591c9001a0ccc5d780bb2b2904560068bb081fb085c2ae88812392033c020801d01fa125400e8621160a047414b864108de0dfa07ec00d2ba20192067c07d0472085c00e808901fa265463895a7110a125444d8c6503ea09842e98bd31f3e085c63282612b4e21fc42b91cf11061f2c4c18987187a4c1c943898b0bc65e0423b40bf86d2571a042c15308e50106001801d00fa0214020865920da007402080bf019e335a05fc119003a02fc1e08116817f010400e807d0cb2046409080030112334c58f80bf043e04540ef815e824300740da807d01fa04846688cd3191e19244fb4121878248ac1374119803a01040da807d0472314462b8367302e1904324846f18750106042800300820464090862520d9048608c8041010a000c03e8121128e41b2090c119008201f409095d71ad904860208119010a047600192948233010408c811d06d20ee49158b54823b06e403e89471a7a306c6a08b41042e5e1c03e8d410c8219242378ca88233046400e8b528233046402083c7003a01f410b92c10ea627dc033411980820f1c312807d02322cec59e811d0ea6) (q (ReplayFast.packedGroup 6 0x4cc1b2800b165e308c7f680271dce08ac46b845d003601cc762402f80d6029c010836500161ffc017834f165e000e116806b0132537416d8002805f008405380d303be01ac1bf8421005e0264018966505ea1d9c3af8769072e360436a825a806300bc035802106ca1ffc0228beb0c4a002c00b8ffd0cc650b40e582cb1d7e41ec11f9030805f01ac0058b2f09ee0ac2010c015002e22bc01784c50016198c099806700623af4830906d20d6418c2cb8021106a1e4c0e094968063033c1148045015201ac01881c7012e07e43b9849f044a00f48fb922b0499025e035809c805f005c01780450a8900be06080311d7a04cc830802f001641b40df804500323dc482f8f8b22222b74a53906903fe41ba035c06b019a066402280a10be6108404b81990be6033413a8061026606b41218244835b03342f99750833317cc0668f9f014210b40bf843d00d60d9406685f3001609d47ee823d02661a240f085cb285231947348c7482ff002c25140df80160b02048c09103a90226160827e80d70334b45401f803e2e3c0d680b301be01ac66980e119a21e0c44e401f811206b40358cd301be2c7c070801f220e1ee44528a08803f007c66681ad163e084c0358cd301be191c66887832b4a21fc8e788571cce0fec0cc853919ae27dc62385e3299205fc25a84b72a720c1cbe5419981be11b40358276803f06646678b1f035a01ac66980df0c8e33443c1801f2b4a10f443f853910ae335c73381bd093a13f439081e9197d06f66688b1f1bde101a0ccc0df08da01ac28b827682fb541428040df99a2101c06f8cc9163e0dbc89383652b4e220c43f886d239e05f46669409046228840bfc06b19a605fc0d6417d80d6334c0d69147082e08f40bf40df81be334207fc5db02f9037e664840700d6334c0d68b1f05be569c5fa888310fe21b445a91cf01fe28846658c8f0e66037c32482d5117a333413e823d08121c9207fcbf5199201ac66981ad01fe28840bfd597191d03fe118940901fd05f6868855d0eae1e62035c273050a02240d68b1f19a2101c14281bf0cc601ac0188a1501ff144c666406b835a2c7c07f806b19a2101c14281bf0cc627044e28ccb006203841098a1529ce06f43ab86e70dca186431182412e5103fe6688b1f080e569c442915311061f2c3bf81ad01c2004414281bf042627044e280ff015602bc006803119ae4f0c0cc817f02fa528c21684c5037a1af421a86db08c63bb2142ccd1080e2e3c58f81ad02663324ad388850166454c9fb4277835a333c6698cc9087e215c43f926919a109ce0998cc884e3184c1d2425d8ea6147a012c785004908360878b1312362cb43c183410abd06ce8fe81b280f7083403d402789ce009a065c0cb14ed021e1bb808683b70df40ed42098cbe08220fcc00b0d0105760fc815c8453002caa940f381e6094a09ac211026908060a0894883ff16545d241eb853e5e8a0f1c015085a029a0b3c4cd1399051e30e8b3c8283002c13940e5921607b444e4093808a361404b407d8a260b8a025c3d501be046a01ed1272d5e051a01ac523297e13842bf85092a8611649b291928013002413b40258c920092004c00d0012034c16080d3006a00f436586d1013211240254035807a1b4c19b86cb0da2005402291fb0e362564901803503fe097400782d7082a01f201ec0930e3600540228009001a0a24069803d2efa0b041bf827506920e7c832820101ca059c03e40e58e360e7c0ff827505821db417e84df2ec1024e02281e3001a09c40f580e50ed60714a8a80a900120b04832809281cb011403e8409124d024e004836501ca05045ca821f260a08a43c2809283d700340e295152f9257ea0f1c00d01a5059e2048490812f07ac0048493012e009c2a24097850a025c0f1816701f9006600c89708513006424b428180320a02142c0192f0909fe00c9562834300640d0400f801e1b820edc00f03b509ce00c827284e30064b984049801e0122137c00f1da1018600c806084db00644d34261803222a212ec00f0a5503c600c80f082a300640a8425b801e12a202ec01900b9092e00c841c8493003c42d424780324caa122c019265d08b600c89bc845700647cc4227803245aa112c0190f21088600c8ac0843f006451e420f803229b20fbc00f12b907d600c874c83e3006497241e5803216020f1c0192e05073e00c94ba839b0064b9541c7803251320e2c019293906ee00c8aca81a7006406941b9803208820dbc01914ad06d600c8a5e835f006454a41ad80322a820d5c019154d069e00c8a4e833f006453c41938032292a0c4c019151d061e00c8aac830b006452841798032299a0bbc019151505c600c8a9e82db006454b416980322a620afc01914a9056600c8a6282970064558413f80322b2209bc019156d04b600c8a8282530064526412780322a72091c01914b9048600c8a58823b00645304119803229aa08bc019148d044600c8a9a821f0064529410d80322aca085c0191569041e00c8ab881fb006424d40f780322aea07ac01914b501f600c81c480a75c946524045802a014c0c28045001639e432888430a8e00343c49253001e1b3c29f800b00fa2ca4ba982c111ca5a2c14e83492e79014e5a18184808b005c006807d136a002c3c49253001a01f4a2680530016554c0224053830a0a7c0058ffd01fa) (ReplayFast.packedGroup 6 0xf600f804d007a2c92026cedd002100f60d58bfb02f601cc02b8ebc801700f46a1810700d2002c5d8804d19be329a026c03d1a86041c0348d3b00162ec40958c71017254e4682400b8a6e01a4083803d1a8634ec0d0855d110a226c4cc8ca71102224442880c501421e0c0a08d2b009a348407c865f12ee10f4228914d059e31c4a9c8d050e1a5d8c12f81d9099a131c28a800b04923e9a026c069007a34ec0d0855d110a226c06287832afd00f608a80691a7614d469581071242329c01e95391a0a34ec08380b300d206842ae88812392068c4008b3e807b041c05980691a7606842ae888522a6220442887830a2e284463881030bee01ec0728f8f0c42036c06e802b0292190c426846880470a7c06f807f000a18944618b2f01320a7c13f8015007a008c06f8153009a44ec03a827b071e012457c403d807a008c4618017165e037c14f84c50182057434d8099100e15bc6fa829b288a06cc282843b22ca00ba060c23b000a1c241578700807b008c274813e804700143128023000a037c060402380460d9406f81391cd200f2011c02309d61afc00280df053e0d1c06a4023965e230c14f8023041e0442011c0231185044600280df053e044411d8005209a0abc933409180e602420a9c29f1186089c5974147a9a211b4017413f800a188408f40df8282003414f80de8273188400240df81a6230a024c00d1a860044219800d06e604ec8eb83650282001406f8049191904de10a83df10521f2c28e4049abc601241cc90fc823700fc0a9811e813f0cbc0e1872d0b0a046c347868d013d017e30e8004807300e40084053a9b6017a001c00300a504ce0018280823f000c0b740eb800603aa088c003045d0416001823881a3000c06840fd80062ee206fc00303d503560018658814b000c05240cf8006092a066c003065103060018946816b000c57a40a7800656c2051c00324bd0286001878a813b000c0da409b8006329204bc0031631024e0018b508123000c09f4089800604da035c003164d01a60018d3e80cf000c6774063800634e202ec00315bd01660018cb8808f000c0884045800632ca021c003167900fe0018b58807b000c6b6403b800632ea01cc00d0072398c274803c807300e400681b88073000c07e847f00720e24103803b0a6a0ab201dc00d0e8a536c29f82c123ea1b4c279803a807b000c98e80fc8077034c1384039800611f407e4035800633cc30e8cee8067000c0a38b40805f000c07e402d80062bd430e838f16b5009e0168027065a3c6c07d802d004e001419688d4805b00b401780fb00c500be02680fb0022001400a81c122921f9c3c7800508c600bc760402d918600cc00285991d1200544ee8f27046e00442168f1d251e108478f4027802210b40138ec1000a00b478e918b0fce1e3c008802f8006108407e908108da10cc02c4027804e00b609781f52705009e2758027098e001423184a3006a3c92013c003000a05bc3108ce2800b00140138ecb1f9e015c12a802d098a13bc84594671f9e001401684f1005e42ba016c02d215e009c7658005002a015c0268031ac020042016c0271d96019c7e7859d0d56009c76580050852424c1f2805704aa088c01f85d30b6a00b40d8906d04d635a482e81d30d2610c4845838b28ce1e3c2b584c7008e429c01a8441213500b60138ecb00ae095421490931f9e00b48538431211647b42638566805b009c765800500ae095421490931f9e00fc423830928d201aa013c0fb00063f3c016801500d23fb485580271e52094421080fd212611b4a688b7f108a02d4b62402784da0012011c1df00860a7c9f08b2e800b00c407d908b07c63e0401c8ecb005638847d2803b007a01747e78ed9004e27aca498089004602a402290af098a13240df800d03ba030c08f907d294e429c09c832b2a86036400281570466426c0c68191012100ee7c08fcf00763e0407d908b1f9e00e47658a03032a132484990a708421eb2044c0391d96422c01381c5004500e621c8f81086210d484580391f9e024c51a82511eaa132404d80890ffa429a049cfcf2156015c12a8f8110761fbc01d888880d710c48454067887242aa013c0030fce1e3c1288421004e03f202ec7ed0f5201a414f80451e52094498d80b508423fb447e9092808b422c0e7803100471fb441c87e70f1e3e0446695a10992429c01180a3051a424a01ecf811f9e00c42b4803b865641f2018c015215500be196907c804f11b4a689092801712dc2974003804e000c005802f03c624a2017c0a7085a009c001817e804f04cc001800b0d120b0c078806b005e0d9401382b111b608ac46b807301aa31d44558c6c805f01ac02b802700d61a2406f82831d7a1ffc115807311ad009e013800b00060a92013c1330d11008606e81048007000c21a80a70872000e00a800280373f3c7e0872d1fa1000e09980210006006c1a7800b0582017405384210126008200dc003053e008403580a706fe0c242108133002e002c27b8bd700163ff401780270062006a013c00b224640fc01394810bc500c600586630f2a40ec43d8fb6805f002c7fe86630bd6006c3ca802f0bbe525c01d845d207100be44c87ef046a3ecc22e8fb08037002c3318eb311321fbc11a86291d45000e01784f7014e00841a780030042029c06981df005e108400b806b19aa))) (q (ReplayFast.packedGroup 6 0x3c019810b167611d42898d2e8067013c0788043001e00cc2ed837905be546c289810c8067013c021800f0bb6000494885130066010c30b861b123e246c000804f0146003c2ed80f1167249a4a8480390dfa1ba444188850c8a0034063886d22a601acc1080b3004207bc06d807102fa0392027c0f10086003c011810718e22cfc005c073001634d469d8783020e49a4c10887f264e17dc4ab8bb110ea329c05480d903da0384690804f087a4adc9648d4326b63412027c65f028212348b280cf084a16ea025c21b04b1010e03480a300c6022401181050282003c053804300e64f140f789fb0af500fe8a98100801f30540078b65001a067c075803f087a306c934888110a20504027861d13f611a201fcc1b007e304c075819f24d2221444d887f10ae10fc4cc8053181900fe60d804b1836003c5b280eb033e49a4442889b007e086c027813b0c3a26645f3953918064bc4386816b22f6097a025c04b01d6067c934888511362664028805392ee2f9a028c1410c3a00bc7d1404b95da04ec02980a11836012c075819f24d2221444d888110a2220c436814100a218744cc940917ce304407c865f0812124421e85130a4a119460784c92241014e007800d16c901461fd804b001e2d94075819f24d2221444d8c1b13322f9c8b281750a6e148c773404b805e0042007c0eb033e49a44429153001e01ec606400f8096300c0d180eb033e49a444091c90392050c4908be7037e091c0298c13007e0b647488851001e10f4227846707e603e4027925500a25c9c4e780150129014692a80f9009e11ec2198095139e093c145400f8cbe03e40278161091a459410480cf081602540078051139d014e4b280eb033e259c4908be70096300c934887f10ea4b2421e962f034622148a988812392220c436813b0efa01ecc10806b03921114606802b01ba04948b280e707f610248ce404b8282013c02982c0807f013c0a080eb033e086c16080531806012c0278141058200fc029c04f053e25940cf80eb050e022c5f3404f80462f4a025c00d00f2306a01fcc0301d6067c3c188c516c900f60a0805f01d500e60a88aed01fe2cfa012cca716260b7c1be8be68033047c1b28141015200bc00c834505661a6456e813112ee034c10082e30ee6088446f80251a4d004e19e8013003d000604e804f022e00e407a81a5024607943c1855d110247244288001032602ec310803d010614fc4858e2308d616442628125078a4862000c09d02461e0c0a0803901ea000401f8053091a057c32381e72efa061201fc10f007e0564027811703ca0274091855d111620bc73492af06ca04cc0ad818480030004025810f005e013c08b81e5013a048c2ae887f103200e407a9245030a46d41d480e880970274091804f022e07944a581288003043c027811702460474033805d0002019428a4001821e00fc0ac804f022e048c000805d030a03bc7344001805e013c08b81e5013a048c2ae887f10ea46c43c1803901ea0f4c38992c9087a012c02d80010cca04a410485ea80cf043c1128e6880cb048c0278117246a064c0a2887f1032050401c80f500ca57f40c24065875201b4965404b8dd2144c09040398096027401c815900ca04a40278117021e0f0c30e92de8073048c29a81b7021e0474027811700723da400f897d03090196a9c8185021e013c08b81e5024602742ae82031115017600f81cd2b8d013e01f800d02b1012e0118192807f050402f809c807300e435c804f098a017401f888b105e086c0258831008600cc076404b8096046a02ec15900ca222c417805c80cb1dfc2ab403f843649a48d1803e809f1ae401c81510ab6220c43f888b10d2215c41784d1093a51bc027815900bb20c4087404f809e20c402186f3031653241fd8e672ec22cd2027c04f007d012e0258b40809f1bcc0c594c92ec2023a025c36b116d00e601c8309001a045c02e8ad900ca22da01cc77f0d72131418481bf02aa08440b98f8309a6012c1f984c506121b6c0aa81bf02e6050401c8f9c809700bc0aa96850422051444091c9110a454c3f9804b0086176c0278a2115d9013e087821101620832025c6b902aa0514441886909a212742628309037e05cc7c186db2d0a084491186e30dd20e2424094c9167100d610c83df105222d443687cb03024af4b168a0f010e4fd4239804f00de175420287c122f9007e01a804b080e007c05681a6809702340068067003e01fc01a8407015a012c0599177161d012e03f801f00ce00d4734954b0436008c0258b82811b01fc00f803500ce0234b4e8921192902360468067003e20444c88034811b01fc033808d0c921efa046c08d003e48ac01a408d80fe00d410d8067011a605c64a408d806a086c033802300950126056804880ff019c00f808d006a01fc45b408d80ce00d44c8801f00ce449c408404b8aba21fc8e791b111161924bc395090f0645dc13c932723ca22f40468385070e012c000818f0dee0dec40b94ce80db09f4160402180da008203fc3651ec901ae059889c80cf007c0358407015a00d201ec25d1f1d00d65a9807f00ce06ac00f8785007a324401a85d901c2288466d4035813206ac01a80b3001a2e4a01ec1ab00ce007c408882d0f72008c628803d2756553413e80a903c102660a0800480ff06ac0338bfb003e1e145928073026d) (q (ReplayFast.packedGroup 6 0x12c2c684c5053e01040158011084210b40788027000e00e402382550b6a0fdc084801d005220cc41d8835031a19943c787c70f265344070801f002602a40fd401f8056012404f8042803b012c020803928e21e943c78146800f03c4003802d0199006e184801c8003009400040198032007a005c00b00350026004801e8097002c7e640498016371a023c00b1f8501160058f5a8087002c7e0404180163a7201fc00b1f7d00f60058fd08077002c783403980163f1201bc00b1f8d00d6165829c8067002c7e5402f866e007a016c0031cd206ec46e80910125007606b821f01fa22dc9824013a9a250ac2f080e1279e1ed4130400b8282008400e800b00250076016802f00420072017c033000a00b4007800b016e007c0108345002a13dc008842d184613a42108165005e118c48389dd045a094a019c02d001e002c05b8021003a007c16482c12ea60d1400b8009002a13dc03084e924fa45cc06581dd01e500b60078002803b005400580b7003a28141338036801f003c0264025884249f4017851529ae07744bb847f120e07dc103400f86fa003a00ec00b002a2e32007c01f0042058c005c015003a002c007401d801e0d2405b801c80170d24005400f809a02dc00180150381002e27b80038006001c10a800b040a03ac2ae888b105e5e54003400b8282002c05280048017000c005801f001a001c1b480eb0f0a2dac0e880bf016604b2005c00d0046000c09d82b10016003c0968b690166056c641400f815a001a005c003000e04ec01182b1001a050400581fb2ea602a40f895eb015a320a005c0230562050400482c88007000c0118ae5000e2bcc73483650016449c56783c30752003c57c4003800e48ac57940018006328c019803500060004012800d170d00960018169004a00f4598882d0fb200ec1bb8039005a06fc059832103da470c0e48c990286044a01ac00302d2009401e8b311056226c41488b500760ddc1848785254a07f430e80350b9232c43ab964b00f900ee01f803300062e1c023803b02d202ac057802523ae26b44d8803d01c620a440a87cb003e008c021804505c6010412b895b10ce1fb48c7403b803e0ef401d40478066000c0b4802523ae038c41687b904c207bc022c03323ae007c0128043010a0b8a021c0330006009401e803f170e475c0718829116a007c2898cb1131e14ec000403f8066475c01280e3105a1ee43ec8003042a007c1dd814d02d202cc92d8260807b000c65a403b801a00060008cb680672c5c001c00300010096012803b00060112012c727008a000602380011979000e012801f007a000c01f877f1626569c44187cb001a2e1410581ef00d50096024803d0006010c589802508322e1497782e3029e00ca024c03d000605041b2800d0136329c0218b8516261df493482c902b622040548c972392068c400890b0be20b8a01fcca7007b00fc01e800d17120124734836502b63da464d4049807e00340248b88807f00340568ad3007e012600f87bf2b8d00fe00180ad007e025c91588b707520d940ad8b10808f000465480ad1639000e0938003003e05b41b580472b8e05e2023c001001a05c2001c127000205c40b6800d02f2011c3be8141007200b40118177059202a400181db035d000e1d481a3239500060018001043a05b2000c039005a000c0938049003e011c30e816d009600040a083771dba4392025c03906fa00b2024c0470aba222c417883102d900f60118c408007000c58d8ca700b200f401c802d116e48ac1b291d707560f0464d8c4105ea5c54089838304dd000e0018097015a026a001c21b0006007c3df81a90eae605a001c049007a086c39380250096585400180ec80971c9c0b5834700061aac0764049843618741328e690df603b2021c023187900fe0118afa807b00f45c48b85015a2b4a01ec03907d6026c3bc804b274e456c06e80db01664ea4072813d0436468c4408851110621b430e82650a3603b423584690ea6190c13184cd106620ec2b2878f107a217c3d586ad1146113403b9409134a147a01cc255000e00b401c803d06e6025a01ec039008a39a40034039800e00e410c8785005a474c1ef8e6911ba32d201cc007005a05a47348375024d00b65f6802d000e00f45f8800d16be48ac73483a907760d945f2815b003d00ce0108f70805b008c5e64027a4e603441a18d3a8043050400280b7002210b409780272261003e0ad8aea8017008c1418081093e02d4003800d000a00b430e8048800f001c08583050066001c6938d3b0046042c021800f00162cec039847506f200e4697840900ae3afc01088b90f9e1ee41ac819a80432cec0858073033a0de423a87bb175a028c2ed8c6d0e061c1435986e71a7a0f3c02a881f2ed23bba005c007167600cc0038d271a76042c0078073029e223401f87cc800f00cc0218141001e008c3c18007042e1574441887f110a22d440c889b0016176c1bc82df1232060ca8d87050312052c35986b902da04343a880f7003e00341608197023209f40c38135095e02a417681fb2309002e0218007042e003c0118107001631c2003c0430f0600cc00780f1167e000448d891f166e49a42ed888521a21bf48a986430c8a1abc35986b700421f845a0800d15b201acc1080b301b601c40728149000d00e60858b3b0f763472019c04f0086) (ReplayFast.packedGroup 3 0x2a02dc020804b001e008c0018269000201cc00240018002235a002c22b00030054000836500ea00c40014001807e000456680fb000e020400280470012075c0ef84630075002602280130192003400d400181f6001c000802103f6002402281f303f61c9c023803d099a161434880110a2a00cc28480188003008404080fb1ffa011c0038045002e0b2406182c1001600bca5380110002206c01a400b837e00f400584cd02ce1b1c69680ad1aad005e2a28007807e001c040800503f6005c1608535008e536c22e8036800f00fc0108007159a13a4009c0bd016e09d2003c03f0042011405b8081000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36677 : (runProg 6 (evenMask 217) (s36677,get4 s36677 0) p36677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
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
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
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
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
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
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h24 h38 h40 h76 h82 h88 h91 h94 h96 h100 h102 h108 h110 h112 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u91 (R u79 Z1598 79) 91) 127)
  have good : Claims4 f s36677 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3527,(R Z7257 u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z748 79),(R Z4534 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1786 u36 36),Z5234,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2727 113),Z6343,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3759,(R (R Z7522 u24 24) u88 88),(R u100 Z177 100)⟩,⟨Z1045,Z4779,Z1045,Z1045⟩,⟨Z2009,(R Z5408 u112 112),Z2009,Z2009⟩,⟨(R Z2907 u88 88),Z6703,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4038,(R (R Z7715 u40 40) u94 94),(R (R Z376 u24 24) u40 40)⟩,⟨(R u91 Z1273 91),(R (R Z4941 u76 76) u96 96),(R u91 Z1273 91),(R u91 Z1273 91)⟩,⟨(R Z2212 u44 44),(R (R Z5659 u96 96) u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3094 u44 44),(R (R Z6887 u24 24) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z519 15),Z4266,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1447,Z5087,Z1447,Z1447⟩,⟨(R u113 Z2535 113),Z5968,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3271 63),(R (R Z7093 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3602,(R (R (R Z7313 u24 24) u40 40) u88 88),(R u65 Z31 65)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z4636 u112 112),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5294 u112 112),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u38 Z2769 38),(R (R Z6393 u24 24) u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3829,(R (R (R Z7549 u24 24) u40 40) u88 88),(R u65 Z237 65)⟩,⟨Z1081,(R Z4815 u96 96),Z1081,Z1081⟩,⟨Z2095,(R Z5457 u96 96),Z2095,Z2095⟩,⟨(R u113 Z2953 113),(R (R Z6753 u82 82) u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4080 u76 76) u96 96),Z7785,(R u1 Z411 1)⟩,⟨Z1300,(R Z4971 u76 76),Z1300,Z1300⟩,⟨(R Z2319 u46 46),(R (R Z5730 u96 96) u124 124),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3164 127),(R (R Z6951 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4316,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5134 u112 112),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2568 113),Z6067,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3335,(R Z7155 u40 40),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3647,(R (R Z7399 u24 24) u88 88),(R u65 Z65 65)⟩,⟨(R Z941 u27 27),(R Z4722 u124 124),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u38 Z1874 38),(R Z5325 u124 124),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2806,(R Z6527 u94 94),Z2806,Z2806⟩⟩,⟨⟨Z276,Z3873,(R Z7615 u40 40),Z276⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R Z4885 u112 112),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2134,(R Z5528 u112 112),Z2134,Z2134⟩,⟨Z2987,(R (R Z6796 u24 24) u88 88),Z2987,Z2987⟩⟩,⟨⟨Z455,Z4132,Z455,Z455⟩,⟨(R Z1337 u94 94),(R (R Z5011 u76 76) u96 96),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R u110 (R Z2398 u102 102) 110) u112 112),(R Z5751 u96 96),(R (R u110 (R Z2398 u102 102) 110) u112 112),(R (R u110 (R Z2398 u102 102) 110) u112 112)⟩,⟨(R u110 Z3215 110),(R Z6982 u94 94),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨Z676,(R Z4377 u96 96),Z676,Z676⟩,⟨Z1515,(R Z5187 u112 112),Z1515,Z1515⟩,⟨(R u113 Z2622 113),Z6164,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3413,(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3699,(R (R Z7502 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z980,(R (R Z4749 u76 76) u124 124),Z980,Z980⟩,⟨(R u38 Z1934 38),(R Z5361 u124 124),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2855,Z6579,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z309 15),(R Z3974 u76 76),Z7665,(R u15 Z309 15)⟩,⟨Z1174,(R (R Z4919 u76 76) u124 124),Z1174,Z1174⟩,⟨(R u110 Z2169 110),(R Z5568 u112 112),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R Z3017 u124 124),(R (R Z6832 u40 40) u94 94),(R Z3017 u124 124),(R Z3017 u124 124)⟩⟩,⟨⟨Z491,Z4206,Z491,Z491⟩,⟨(R (R u91 Z1392 91) u95 95),Z5059,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R u49 Z2509 49),(R Z5859 u112 112),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3249 127),(R (R Z7046 u40 40) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4490,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1659,Z5207,Z1659,Z1659⟩,⟨(R Z2671 u36 36),(R Z6227 u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3464,(R Z7230 u82 82),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3538,(R (R Z7265 u40 40) u82 82),(R u65 Z19 65)⟩,⟨Z758,(R (R Z4539 u96 96) u112 112),Z758,Z758⟩,⟨(R u100 Z1796 100),(R Z5256 u124 124),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2738 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3763,(R (R Z7528 u24 24) u88 88),(R u100 Z186 100)⟩,⟨Z1052,Z4783,Z1052,Z1052⟩,⟨Z2024,(R Z5414 u112 112),Z2024,Z2024⟩,⟨(R Z2911 u88 88),(R (R Z6717 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z380,(R Z4052 u76 76),(R Z7741 u40 40),Z380⟩,⟨Z1288,(R Z4949 u76 76),Z1288,Z1288⟩,⟨(R u108 Z2219 108),(R Z5683 u112 112),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3124,(R Z6905 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z556 79),(R Z4272 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1457,(R Z5100 u124 124),Z1457,Z1457⟩,⟨(R u113 Z2540 113),Z5992,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3292 127),(R Z7107 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,Z7333,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4680 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5302,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2783,Z6416,Z2783,Z2783⟩⟩,⟨⟨Z247,Z3842,(R (R Z7556 u24 24) u88 88),Z247⟩,⟨Z1085,Z4823,Z1085,Z1085⟩,⟨Z2107,(R Z5463 u96 96),Z2107,Z2107⟩,⟨Z2961,(R Z6761 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z424 1),(R Z4104 u76 76),(R Z7801 u40 40),(R u1 Z424 1)⟩,⟨Z1304,(R (R Z4977 u76 76) u124 124),Z1304,Z1304⟩,⟨(R u110 Z2329 110),(R Z5735 u96 96),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3184,(R (R Z6957 u24 24) u88 88),Z3184,Z3184⟩⟩,⟨⟨Z643,Z4348,Z643,Z643⟩,⟨Z1503,(R Z5140 u96 96),Z1503,Z1503⟩,⟨(R u113 Z2573 113),(R (R Z6115 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3357,Z7170,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3663,(R (R Z7409 u24 24) u88 88),(R Z87 u82 82)⟩,⟨(R u91 Z951 91),(R Z4734 u76 76),(R u91 Z951 91),(R u91 Z951 91)⟩,⟨Z1886,Z5332,Z1886,Z1886⟩,⟨(R u63 Z2815 63),Z6539,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z287,Z3879,(R Z7642 u94 94),Z287⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R Z4898 u112 112),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2145,(R Z5534 u96 96),Z2145,Z2145⟩,⟨Z2997,(R (R Z6803 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨Z466,(R Z4146 u96 96),Z466,Z466⟩,⟨(R u91 Z1369 91),(R Z5039 u76 76),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5828 u112 112),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3232 63),(R Z6994 u40 40),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z693 u46 46),Z4392,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1519,Z5191,Z1519,Z1519⟩,⟨(R u113 Z2633 113),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3432,(R (R (R (R Z7208 u24 24) u40 40) u82 82) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z141,Z3710,(R (R Z7506 u24 24) u88 88),Z141⟩,⟨Z990,Z4754,Z990,Z990⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),(R Z5367 u96 96),(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨(R Z2881 u24 24),Z6600,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z328 79),Z3982,Z7677,(R u79 Z328 79)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z4923 u76 76),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u110 (R u108 Z2174 108) 110),(R Z5577 u112 112),(R u110 (R u108 Z2174 108) 110),(R u110 (R u108 Z2174 108) 110)⟩,⟨(R u63 Z3024 63),Z6840,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z503,(R Z4212 u96 96),Z503,Z503⟩,⟨Z1406,(R Z5069 u112 112),Z1406,Z1406⟩,⟨(R u49 Z2517 49),(R Z5866 u124 124),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3254 127),Z7062,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4500 u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5214,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2680,Z6244,Z2680,Z2680⟩,⟨Z3489,(R Z7237 u82 82),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3559,(R (R Z7276 u40 40) u82 82),(R u65 Z23 65)⟩,⟨(R u15 Z762 15),(R (R Z4545 u96 96) u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1800 100),(R Z5262 u96 96),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2745 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3774,(R (R Z7533 u24 24) u88 88),(R u1 Z212 1)⟩,⟨Z1063,(R Z4795 u112 112),Z1063,Z1063⟩,⟨Z2029,(R Z5427 u112 112),Z2029,Z2029⟩,⟨(R u49 Z2920 49),Z6729,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z394,(R Z4062 u76 76),(R Z7752 u40 40),Z394⟩,⟨Z1292,(R Z4954 u76 76),Z1292,Z1292⟩,⟨Z2241,(R (R Z5703 u112 112) u124 124),Z2241,Z2241⟩,⟨(R u63 Z3138 63),(R (R Z6910 u40 40) u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z576,Z4294,Z576,Z576⟩,⟨Z1471,Z5108,Z1471,Z1471⟩,⟨(R u49 Z2544 49),(R Z6003 u40 40),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3319,Z7112,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R Z7351 u94 94),(R u1 Z40 1)⟩,⟨Z875,(R Z4696 u112 112),Z875,Z875⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z5308 u112 112) u124 124),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2794,Z6443,Z2794,Z2794⟩⟩,⟨⟨Z261,Z3858,(R Z7567 u94 94),Z261⟩,⟨Z1095,(R Z4852 u96 96),Z1095,Z1095⟩,⟨Z2116,(R Z5495 u112 112),Z2116,Z2116⟩,⟨Z2971,(R Z6768 u94 94),Z2971,Z2971⟩⟩,⟨⟨(R u65 Z437 65),(R Z4112 u76 76),Z7817,(R u65 Z437 65)⟩,⟨Z1308,(R Z4999 u76 76),Z1308,Z1308⟩,⟨Z2340,(R (R Z5743 u96 96) u112 112),Z2340,Z2340⟩,⟨Z3199,Z6972,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z648 79),(R Z4355 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1507,(R (R Z5146 u96 96) u124 124),Z1507,Z1507⟩,⟨(R u49 Z2595 49),Z6132,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3392,(R Z7178 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3672,(R Z7472 u40 40),(R u1 Z101 1)⟩,⟨(R u91 Z963 91),(R Z4739 u76 76),(R u91 Z963 91),(R u91 Z963 91)⟩,⟨Z1912,(R Z5336 u112 112),Z1912,Z1912⟩,⟨(R u127 Z2837 127),Z6547,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z296 u102 102),Z3885,Z7646,(R Z296 u102 102)⟩,⟨(R Z1150 u24 24),(R Z4905 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z5538 u96 96) u112 112),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3009,(R Z6818 u94 94),Z3009,Z3009⟩⟩,⟨⟨Z473,Z4172,Z473,Z473⟩,⟨(R u91 Z1376 91),(R (R Z5051 u76 76) u112 112),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5843 u112 112),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3237 63),Z7015,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z697 u46 46),Z4410,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5196,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2645,(R Z6196 u82 82),Z2645,Z2645⟩,⟨Z3445,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z153,Z3722,(R (R (R Z7512 u24 24) u88 88) u94 94),Z153⟩,⟨(R (R Z1017 u82 82) u88 88),Z4768,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1990,(R (R Z5371 u96 96) u124 124),Z1990,Z1990⟩,⟨(R (R Z2885 u24 24) u40 40),Z6623,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z340 79),Z3996,(R (R Z7690 u40 40) u94 94),(R u79 Z340 79)⟩,⟨(R Z1259 u27 27),(R Z4930 u76 76),(R Z1259 u27 27),(R Z1259 u27 27)⟩,⟨(R u108 Z2178 108),(R (R Z5582 u112 112) u124 124),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 (R u91 Z3062 91) 127),(R Z6856 u40 40),(R u127 (R u91 Z3062 91) 127),(R u127 (R u91 Z3062 91) 127)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4240 u112 112),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1410,Z5074,Z1410,Z1410⟩,⟨(R u113 Z2527 113),(R Z5872 u124 124),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7083 u24 24) u88 88),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4510,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5221,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2689 100),Z6260,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3498,(R (R Z7245 u82 82) u94 94),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,(R (R Z7293 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u15 Z766 15),(R Z4552 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1810,(R (R Z5266 u96 96) u124 124),Z1810,Z1810⟩,⟨(R u38 Z2761 38),(R (R Z6379 u24 24) u88 88),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u65 Z226 65),Z3800,(R (R Z7543 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z1072,(R Z4809 u112 112),Z1072,Z1072⟩,⟨(R u100 Z2075 100),(R Z5450 u112 112),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u113 Z2943 113),(R Z6741 u40 40),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4076 u76 76),Z7768,(R Z403 u88 88)⟩,⟨Z1296,(R Z4963 u76 76),Z1296,Z1296⟩,⟨Z2314,(R Z5707 u124 124),Z2314,Z2314⟩,⟨(R u127 Z3153 127),(R (R Z6947 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4306 u124 124),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1492,Z5114,Z1492,Z1492⟩,⟨(R u49 Z2548 49),Z6024,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3324,(R (R Z7121 u40 40) u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,Z7362,(R u1 Z44 1)⟩,⟨Z888,(R (R Z4714 u112 112) u124 124),Z888,Z888⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5312 u124 124),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R Z2802 u102 102),(R Z6467 u40 40),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u38 Z265 38),Z3863,(R Z7590 u40 40),(R u38 Z265 38)⟩,⟨(R Z1100 u24 24),(R (R Z4857 u96 96) u124 124),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2125,(R Z5506 u124 124),Z2125,Z2125⟩,⟨Z2981,(R Z6782 u94 94),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z447 65),Z4122,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1324,(R (R Z5006 u76 76) u96 96),Z1324,Z1324⟩,⟨(R u110 Z2384 110),(R (R Z5747 u96 96) u112 112),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨Z3208,Z6976,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z659 79),(R Z4362 u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1511,Z5175,Z1511,Z1511⟩,⟨(R u49 Z2606 49),(R Z6143 u40 40),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3397,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3682,(R (R (R Z7494 u24 24) u40 40) u88 88),(R u65 Z117 65)⟩,⟨Z973,(R Z4745 u76 76),Z973,Z973⟩,⟨(R Z1922 u102 102),(R Z5352 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2847 127),Z6568,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z300,Z3918,Z7652,Z300⟩,⟨Z1155,(R (R Z4910 u76 76) u96 96),Z1155,Z1155⟩,⟨(R u108 Z2165 108),Z5559,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3013 u124 124),Z6826,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨Z482,Z4178,Z482,Z482⟩,⟨(R u91 Z1383 91),(R Z5055 u76 76),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R Z5850 u124 124),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨(R u63 Z3243 63),Z7036,(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨Z708,(R Z4470 u96 96),Z708,Z708⟩,⟨(R Z1628 u24 24),Z5203,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2658,(R (R Z6207 u40 40) u82 82),Z2658,Z2658⟩,⟨Z3456,(R (R Z7220 u40 40) u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3738,(R (R (R Z7516 u24 24) u88 88) u94 94),(R Z166 u36 36)⟩,⟨(R Z1021 u88 88),(R Z4773 u96 96),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2002 u40 40),Z5396,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2897,(R Z6652 u40 40),Z2897,Z2897⟩⟩,⟨⟨(R u79 Z346 79),Z4026,(R Z7696 u94 94),(R u79 Z346 79)⟩,⟨(R u91 Z1265 91),(R Z4936 u76 76),(R u91 Z1265 91),(R u91 Z1265 91)⟩,⟨Z2182,(R Z5586 u124 124),Z2182,Z2182⟩,⟨Z3082,(R Z6868 u40 40),Z3082,Z3082⟩⟩,⟨⟨(R Z511 u76 76),Z4254,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1414,Z5081,Z1414,Z1414⟩,⟨(R u113 Z2531 113),Z5955,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3267 63),(R (R Z7087 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4527 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1763 u102 102),Z5229,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2706 49),(R (R Z6295 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3517,(R (R Z7250 u40 40) u82 82),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3528,(R (R Z7258 u40 40) u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z750 79),(R Z4536 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1787 u36 36),(R Z5247 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2731 113),Z6344,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z179,Z3760,(R (R Z7523 u24 24) u88 88),Z179⟩,⟨Z1046,(R Z4780 u112 112),Z1046,Z1046⟩,⟨Z2013,(R Z5410 u124 124),Z2013,Z2013⟩,⟨(R Z2908 u88 88),Z6712,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4042 u124 124),(R (R Z7716 u40 40) u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨(R u91 Z1274 91),(R Z4945 u76 76),(R u91 Z1274 91),(R u91 Z1274 91)⟩,⟨(R Z2214 u44 44),(R Z5660 u96 96),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3095 u44 44),(R Z6890 u94 94),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u91 (R u79 Z550 79) 91),(R Z4269 u96 96),(R u91 (R u79 Z550 79) 91),(R u91 (R u79 Z550 79) 91)⟩,⟨Z1452,Z5088,Z1452,Z1452⟩,⟨(R u113 Z2536 113),(R (R Z5975 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3272 63),(R (R Z7094 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R (R Z7317 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4644 u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1850 100),Z5295,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u38 Z2770 38),(R (R Z6396 u24 24) u88 88),(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3830,(R (R (R Z7550 u24 24) u40 40) u88 88),(R u65 Z238 65)⟩,⟨Z1082,Z4819,Z1082,Z1082⟩,⟨Z2096,(R (R Z5460 u96 96) u112 112),Z2096,Z2096⟩,⟨(R u113 Z2955 113),(R Z6754 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4092 u76 76),Z7794,(R u1 Z414 1)⟩,⟨Z1301,(R Z4972 u76 76),Z1301,Z1301⟩,⟨(R u110 Z2326 110),(R Z5731 u96 96),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u127 Z3165 127),(R (R (R Z6952 u24 24) u40 40) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4322,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1499 u95 95),Z5135,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2569 113),Z6079,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3341,(R Z7156 u40 40),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,(R (R (R Z7400 u24 24) u88 88) u94 94),(R u65 Z66 65)⟩,⟨(R u91 Z948 91),(R Z4724 u124 124),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u38 Z1875 38),Z5326,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u63 Z2808 63),(R Z6532 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z281,Z3874,(R Z7634 u94 94),Z281⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4890 u112 112),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2135,Z5529,Z2135,Z2135⟩,⟨Z2989,(R (R Z6797 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨Z459,Z4136,Z459,Z459⟩,⟨(R Z1338 u82 82),(R (R Z5034 u76 76) u124 124),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u110 (R Z2399 u102 102) 110),(R (R Z5752 u96 96) u124 124),(R u110 (R Z2399 u102 102) 110),(R u110 (R Z2399 u102 102) 110)⟩,⟨(R u110 Z3217 110),(R Z6984 u94 94),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨Z677,(R Z4378 u96 96),Z677,Z677⟩,⟨Z1516,(R (R Z5188 u112 112) u124 124),Z1516,Z1516⟩,⟨(R u113 Z2623 113),Z6168,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3417,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3703,(R (R Z7503 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z984,(R Z4750 u76 76),Z984,Z984⟩,⟨(R u38 Z1943 38),Z5362,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2859,Z6580,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z315 15),(R Z3976 u76 76),(R Z7667 u40 40),(R u15 Z315 15)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z4920 u76 76),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2170,Z5569,Z2170,Z2170⟩,⟨Z3018,(R Z6833 u94 94),Z3018,Z3018⟩⟩,⟨⟨Z492,Z4208,Z492,Z492⟩,⟨(R (R u91 Z1393 91) u95 95),Z5061,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R u49 Z2511 49),(R Z5863 u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3250 127),(R Z7052 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4492,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5208,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2672 u36 36),(R Z6228 u82 82),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3465,(R (R Z7231 u40 40) u82 82),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3542,(R Z7270 u82 82),(R u65 Z20 65)⟩,⟨(R u15 Z759 15),(R (R Z4540 u96 96) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1797 100),Z5257,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2739 113),(R (R Z6367 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3764,(R (R Z7529 u24 24) u88 88),(R Z188 u76 76)⟩,⟨Z1053,Z4784,Z1053,Z1053⟩,⟨Z2025,(R Z5415 u124 124),Z2025,Z2025⟩,⟨Z2912,Z6719,Z2912,Z2912⟩⟩,⟨⟨Z383,(R Z4056 u76 76),Z7747,Z383⟩,⟨Z1289,(R (R Z4950 u76 76) u124 124),Z1289,Z1289⟩,⟨(R u108 Z2223 108),Z5686,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3127 63),(R (R Z6906 u82 82) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u91 (R u79 Z557 79) 91),Z4282,(R u91 (R u79 Z557 79) 91),(R u91 (R u79 Z557 79) 91)⟩,⟨Z1464,Z5101,Z1464,Z1464⟩,⟨Z2541,Z5996,Z2541,Z2541⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),Z7108,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3617,Z7340,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4684,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1854 100),(R Z5303 u112 112),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2788,Z6419,Z2788,Z2788⟩⟩,⟨⟨(R u38 Z251 38),Z3847,(R (R Z7564 u24 24) u88 88),(R u38 Z251 38)⟩,⟨Z1086,(R Z4824 u124 124),Z1086,Z1086⟩,⟨Z2108,(R Z5484 u112 112),Z2108,Z2108⟩,⟨Z2965,(R Z6762 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4106 u76 76) u112 112),(R Z7802 u40 40),(R u1 Z426 1)⟩,⟨Z1305,(R Z4978 u76 76),Z1305,Z1305⟩,⟨(R u110 Z2330 110),(R (R Z5736 u96 96) u124 124),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3190,(R (R Z6958 u24 24) u88 88),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z645 79),Z4350,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1504,(R Z5141 u96 96),Z1504,Z1504⟩,⟨(R u113 Z2575 113),(R (R Z6116 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3359,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3666,(R Z7446 u40 40),Z88⟩,⟨(R u91 Z952 91),(R Z4735 u76 76),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1891,Z5333,Z1891,Z1891⟩,⟨(R u63 Z2820 63),Z6540,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z290,Z3880,Z7643,Z290⟩,⟨Z1129,(R (R Z4899 u112 112) u124 124),Z1129,Z1129⟩,⟨Z2146,(R Z5535 u96 96),Z2146,Z2146⟩,⟨Z2998,(R (R Z6804 u24 24) u88 88),Z2998,Z2998⟩⟩,⟨⟨Z470,(R Z4148 u96 96),Z470,Z470⟩,⟨(R u91 Z1370 91),(R (R Z5040 u76 76) u124 124),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5832 u112 112),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3233 63),Z7000,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z694 u46 46),Z4404,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1520,(R Z5192 u124 124),Z1520,Z1520⟩,⟨(R u113 Z2634 113),(R Z6184 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3434,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z146,Z3716,(R (R Z7509 u24 24) u88 88),Z146⟩,⟨Z1004,(R Z4757 u96 96),Z1004,Z1004⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),(R Z5368 u96 96),(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6603 u40 40),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z331 79),Z3986,Z7685,(R u79 Z331 79)⟩,⟨(R Z1181 u95 95),(R Z4925 u76 76),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u110 (R u108 Z2175 108) 110),Z5578,(R u110 (R u108 Z2175 108) 110),(R u110 (R u108 Z2175 108) 110)⟩,⟨(R u127 Z3056 127),Z6846,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z504,Z4221,Z504,Z504⟩,⟨Z1407,Z5070,Z1407,Z1407⟩,⟨(R u49 Z2524 49),(R (R Z5869 u112 112) u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3255 127),Z7067,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4502,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5215,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2683 100),Z6248,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3493,(R (R Z7238 u82 82) u94 94),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3560,(R (R Z7277 u40 40) u82 82),(R u65 Z24 65)⟩,⟨(R u15 Z763 15),(R (R Z4546 u96 96) u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1801 100),(R Z5263 u96 96),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2750,(R (R (R Z6373 u24 24) u40 40) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z213 1),Z3793,(R (R Z7537 u24 24) u88 88),(R u1 Z213 1)⟩,⟨Z1065,(R Z4797 u124 124),Z1065,Z1065⟩,⟨(R u100 Z2062 100),(R Z5429 u124 124),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u49 Z2921 49),(R Z6731 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4064 u76 76),(R Z7753 u40 40),(R Z400 u88 88)⟩,⟨Z1293,(R (R Z4955 u76 76) u96 96),Z1293,Z1293⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z5704 u112 112),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u63 Z3140 63),(R Z6915 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z579,(R Z4298 u112 112),Z579,Z579⟩,⟨Z1473,(R Z5111 u112 112),Z1473,Z1473⟩,⟨(R u49 Z2545 49),Z6007,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3320,Z7116,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,Z7353,(R u1 Z41 1)⟩,⟨Z885,(R Z4704 u124 124),Z885,Z885⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5309 u112 112),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2797,Z6444,Z2797,Z2797⟩⟩,⟨⟨(R u38 Z262 38),Z3859,Z7577,(R u38 Z262 38)⟩,⟨Z1096,(R Z4853 u96 96),Z1096,Z1096⟩,⟨Z2119,(R Z5503 u112 112),Z2119,Z2119⟩,⟨Z2977,Z6770,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4114 u76 76) u124 124),(R Z7820 u40 40),(R u65 Z440 65)⟩,⟨Z1314,(R Z5001 u76 76),Z1314,Z1314⟩,⟨Z2347,(R Z5744 u96 96),Z2347,Z2347⟩,⟨(R Z3200 u46 46),Z6973,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4356 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1508,(R Z5147 u96 96),Z1508,Z1508⟩,⟨(R u49 Z2596 49),Z6135,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3393,(R Z7180 u82 82),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3675,(R (R Z7489 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z966,(R (R Z4740 u76 76) u96 96),Z966,Z966⟩,⟨(R Z1918 u102 102),Z5337,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2840 127),Z6548,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z297 u102 102),Z3886,Z7649,(R Z297 u102 102)⟩,⟨(R Z1151 u24 24),(R Z4906 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5539 u96 96),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3010,Z6819,Z3010,Z3010⟩⟩,⟨⟨Z475,(R Z4173 u112 112),Z475,Z475⟩,⟨(R u91 Z1377 91),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5847 u112 112),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3238 63),(R Z7016 u40 40),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z702,(R Z4414 u124 124),Z702,Z702⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5197 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2647,(R Z6200 u82 82),Z2647,Z2647⟩,⟨Z3451,(R Z7215 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z158,Z3724,(R (R (R Z7513 u24 24) u88 88) u94 94),Z158⟩,⟨(R (R Z1018 u82 82) u88 88),Z4769,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z1998 u40 40),(R Z5372 u96 96),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2886,(R Z6631 u40 40),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z341 79),Z4002,(R Z7691 u94 94),(R u79 Z341 79)⟩,⟨Z1260,(R (R Z4933 u76 76) u112 112),Z1260,Z1260⟩,⟨(R u110 Z2179 110),(R Z5583 u112 112),(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u127 (R u91 Z3063 91) 127),Z6861,(R u127 (R u91 Z3063 91) 127),(R u127 (R u91 Z3063 91) 127)⟩⟩,⟨⟨(R Z508 u76 76),Z4242,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1411,Z5076,Z1411,Z1411⟩,⟨(R u113 Z2528 113),Z5890,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3264,(R (R (R Z7084 u24 24) u88 88) u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z739 15),(R Z4522 u96 96),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1712,Z5223,Z1712,Z1712⟩,⟨(R u100 Z2692 100),Z6272,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3501,(R (R Z7247 u82 82) u94 94),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3591,(R (R Z7308 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u15 Z767 15),Z4628,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1817,(R Z5267 u96 96),Z1817,Z1817⟩,⟨(R u38 Z2765 38),(R (R Z6380 u24 24) u88 88),(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3823,(R (R Z7544 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1074,Z4810,Z1074,Z1074⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z5452 u124 124),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u113 Z2946 113),(R Z6748 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4077 u76 76) u96 96),(R Z7769 u40 40),(R Z404 u88 88)⟩,⟨Z1297,(R (R Z4964 u76 76) u124 124),Z1297,Z1297⟩,⟨(R Z2316 u46 46),(R Z5725 u96 96),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u127 Z3154 127),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4308 u124 124),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5127 u96 96),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u49 Z2549 49),(R Z6036 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,(R Z7127 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,Z7368,(R u1 Z45 1)⟩,⟨Z889,(R (R Z4716 u112 112) u124 124),Z889,Z889⟩,⟨(R u100 Z1867 100),Z5313,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R Z2803 u102 102),(R Z6495 u94 94),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u38 Z267 38),Z3864,Z7596,(R u38 Z267 38)⟩,⟨(R Z1102 u24 24),(R Z4858 u96 96),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2130,Z5507,Z2130,Z2130⟩,⟨Z2982,(R (R Z6793 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z449 65),Z4124,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1330,(R (R (R Z5008 u76 76) u96 96) u112 112),Z1330,Z1330⟩,⟨(R u110 Z2393 110),(R (R (R Z5748 u96 96) u112 112) u124 124),(R u110 Z2393 110),(R u110 Z2393 110)⟩,⟨(R u110 Z3209 110),Z6979,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4364 u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1512,Z5177,Z1512,Z1512⟩,⟨(R u49 Z2608 49),(R Z6144 u40 40),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3399,(R (R Z7195 u40 40) u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,(R (R Z7498 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z974,(R Z4746 u76 76),Z974,Z974⟩,⟨Z1923,Z5355,Z1923,Z1923⟩,⟨(R u127 Z2849 127),Z6571,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z3930 u96 96),Z7658,(R u15 Z302 15)⟩,⟨Z1167,(R Z4913 u76 76),Z1167,Z1167⟩,⟨(R u108 Z2166 108),(R Z5562 u112 112),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3014 u124 124),Z6827,(R Z3014 u124 124),(R Z3014 u124 124)⟩⟩,⟨⟨Z483,(R Z4184 u124 124),Z483,Z483⟩,⟨(R (R u91 Z1388 91) u95 95),(R (R Z5056 u76 76) u124 124),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R (R Z2477 u44 44) u46 46),Z5851,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u63 Z3244 63),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u110 Z710 110),(R Z4472 u96 96),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1629,(R Z5204 u112 112),Z1629,Z1629⟩,⟨Z2665,(R (R Z6208 u40 40) u82 82),Z2665,Z2665⟩,⟨Z3458,(R Z7226 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3739,(R (R (R Z7519 u24 24) u88 88) u94 94),(R Z167 u36 36)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4776,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2004,(R Z5399 u112 112),Z2004,Z2004⟩,⟨Z2899,Z6663,Z2899,Z2899⟩⟩,⟨⟨Z349,Z4028,(R (R Z7698 u40 40) u94 94),Z349⟩,⟨Z1267,(R Z4937 u76 76),Z1267,Z1267⟩,⟨Z2189,(R Z5655 u96 96),Z2189,Z2189⟩,⟨Z3086,Z6881,Z3086,Z3086⟩⟩,⟨⟨Z512,Z4257,Z512,Z512⟩,⟨(R Z1418 u27 27),(R Z5084 u112 112),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u113 Z2532 113),Z5959,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3268 63),(R (R (R Z7088 u24 24) u40 40) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4528 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,(R Z5231 u112 112),Z1765,Z1765⟩,⟨(R u49 Z2707 49),(R (R Z6296 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3521,(R Z7254 u82 82),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3531,(R Z7259 u82 82),(R u1 Z9 1)⟩,⟨(R u79 Z751 79),(R (R Z4537 u96 96) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1788 u36 36),Z5250,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2732 113),(R (R (R Z6359 u24 24) u88 88) u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3761,(R (R (R Z7524 u24 24) u40 40) u88 88),(R u100 Z180 100)⟩,⟨Z1048,Z4781,Z1048,Z1048⟩,⟨Z2015,(R Z5412 u112 112),Z2015,Z2015⟩,⟨(R Z2909 u88 88),Z6713,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4044 u124 124),(R (R Z7717 u40 40) u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨(R u91 Z1277 91),(R Z4947 u76 76),(R u91 Z1277 91),(R u91 Z1277 91)⟩,⟨(R u108 Z2217 108),(R (R Z5661 u96 96) u124 124),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3096 u44 44),Z6892,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4270 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1455,(R Z5091 u96 96),Z1455,Z1455⟩,⟨(R u113 Z2537 113),(R (R Z5976 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3273 63),(R Z7096 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,(R (R Z7318 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4676,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1851 100),(R Z5296 u124 124),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u38 Z2773 38),(R (R Z6399 u24 24) u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3831,(R (R (R Z7551 u24 24) u40 40) u88 88),(R u65 Z239 65)⟩,⟨Z1083,Z4820,Z1083,Z1083⟩,⟨Z2104,(R Z5461 u96 96),Z2104,Z2104⟩,⟨(R u113 Z2956 113),(R Z6756 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4098 u76 76),(R Z7797 u40 40),(R u1 Z415 1)⟩,⟨Z1302,(R (R Z4975 u76 76) u112 112),Z1302,Z1302⟩,⟨(R u110 Z2327 110),(R Z5732 u96 96),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u127 Z3166 127),(R (R Z6953 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4326 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1501,(R Z5136 u124 124),Z1501,Z1501⟩,⟨(R u113 Z2570 113),(R Z6104 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3351,(R Z7157 u40 40),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,(R (R (R Z7404 u24 24) u40 40) u88 88),(R u65 Z68 65)⟩,⟨Z949,(R Z4732 u124 124),Z949,Z949⟩,⟨(R u38 Z1880 38),Z5328,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u63 Z2811 63),Z6535,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z284,Z3875,(R (R Z7636 u40 40) u94 94),Z284⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z4894 u112 112),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2136,(R Z5530 u124 124),Z2136,Z2136⟩,⟨Z2990,(R (R Z6798 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z460,Z4142,Z460,Z460⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5035 u76 76),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R (R u110 (R Z2400 u102 102) 110) u112 112),(R Z5819 u112 112),(R (R u110 (R Z2400 u102 102) 110) u112 112),(R (R u110 (R Z2400 u102 102) 110) u112 112)⟩,⟨(R u110 Z3220 110),(R Z6990 u94 94),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨Z688,(R Z4379 u96 96),Z688,Z688⟩,⟨Z1517,(R Z5189 u112 112),Z1517,Z1517⟩,⟨(R u113 Z2624 113),(R Z6172 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3418,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3704,(R (R Z7504 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z985,Z4751,Z985,Z985⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),(R Z5365 u96 96),(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨Z2860,Z6595,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z318 15),Z3980,(R Z7671 u40 40),(R u15 Z318 15)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z4921 u76 76),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2172,(R Z5570 u124 124),Z2172,Z2172⟩,⟨(R u63 Z3019 63),(R Z6836 u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z495,(R Z4209 u96 96),Z495,Z495⟩,⟨Z1394,(R Z5062 u96 96),Z1394,Z1394⟩,⟨(R u49 Z2515 49),(R (R Z5864 u112 112) u124 124),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3251 127),(R (R Z7054 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4494,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5210,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2673 u36 36),(R Z6232 u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3467,(R Z7235 u82 82),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3553,(R (R Z7272 u40 40) u82 82),(R u65 Z21 65)⟩,⟨(R u15 Z760 15),(R Z4542 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1798 100),(R Z5260 u96 96),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2743 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3765,(R (R Z7530 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1057,Z4785,Z1057,Z1057⟩,⟨Z2027,(R Z5417 u124 124),Z2027,Z2027⟩,⟨(R u49 Z2914 49),Z6721,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z390,(R Z4058 u76 76),(R Z7748 u40 40),Z390⟩,⟨Z1290,(R Z4951 u76 76),Z1290,Z1290⟩,⟨(R u108 Z2224 108),Z5692,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3128 63),(R Z6907 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z567,Z4290,Z567,Z567⟩,⟨Z1465,Z5103,Z1465,Z1465⟩,⟨(R u49 Z2542 49),Z5999,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3317,Z7110,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,(R Z7343 u94 94),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4688 u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5305 u124 124),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2790,(R Z6423 u40 40),Z2790,Z2790⟩⟩,⟨⟨Z255,Z3848,(R (R Z7565 u24 24) u88 88),Z255⟩,⟨Z1093,(R Z4838 u96 96),Z1093,Z1093⟩,⟨Z2109,(R Z5490 u112 112),Z2109,Z2109⟩,⟨Z2966,(R (R Z6765 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨Z429,(R (R Z4108 u76 76) u112 112),Z7805,Z429⟩,⟨Z1306,(R (R Z4991 u76 76) u96 96),Z1306,Z1306⟩,⟨(R u110 Z2331 110),(R Z5737 u96 96),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨Z3195,Z6970,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z646 79),(R Z4353 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1505,(R (R Z5144 u96 96) u112 112),Z1505,Z1505⟩,⟨(R Z2593 u82 82),(R Z6128 u94 94),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3372,(R Z7176 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3670,Z7466,(R u1 Z91 1)⟩,⟨(R u91 Z960 91),(R Z4736 u76 76),(R u91 Z960 91),(R u91 Z960 91)⟩,⟨Z1897,Z5334,Z1897,Z1897⟩,⟨(R u63 Z2826 63),(R Z6543 u40 40),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z294,Z3881,Z7644,Z294⟩,⟨Z1141,(R Z4900 u112 112),Z1141,Z1141⟩,⟨Z2156,(R Z5536 u96 96),Z2156,Z2156⟩,⟨Z3001,(R (R Z6805 u24 24) u88 88),Z3001,Z3001⟩⟩,⟨⟨Z471,Z4160,Z471,Z471⟩,⟨(R u91 Z1371 91),(R (R Z5047 u76 76) u112 112),(R u91 Z1371 91),(R u91 Z1371 91)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5833 u112 112) u124 124),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3234 63),(R Z7009 u40 40),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z695 u46 46),(R Z4406 u112 112),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1525,Z5193,Z1525,Z1525⟩,⟨(R u113 Z2635 113),(R (R Z6192 u82 82) u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3436,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z147,Z3719,(R (R Z7510 u24 24) u88 88),Z147⟩,⟨Z1005,Z4761,Z1005,Z1005⟩,⟨Z1977,(R (R Z5369 u96 96) u112 112),Z1977,Z1977⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6604 u40 40),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z334 79),Z3990,(R Z7688 u94 94),(R u79 Z334 79)⟩,⟨Z1235,(R (R Z4926 u76 76) u96 96),Z1235,Z1235⟩,⟨(R u108 Z2176 108),(R Z5579 u124 124),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 (R u91 Z3057 91) 127),Z6847,(R u127 (R u91 Z3057 91) 127),(R u127 (R u91 Z3057 91) 127)⟩⟩,⟨⟨Z505,Z4223,Z505,Z505⟩,⟨Z1408,(R Z5071 u124 124),Z1408,Z1408⟩,⟨(R u113 Z2525 113),(R Z5870 u112 112),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3257 127),(R Z7075 u40 40),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4506 u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5218 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2685 100),(R Z6252 u94 94),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3495,(R (R Z7240 u82 82) u94 94),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R Z7290 u82 82),(R u65 Z25 65)⟩,⟨(R u15 Z764 15),(R (R Z4548 u96 96) u124 124),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1808,(R (R Z5264 u96 96) u112 112),Z1808,Z1808⟩,⟨Z2753,(R (R (R Z6375 u24 24) u40 40) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z221 65),Z3794,(R (R Z7538 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z1070,Z4801,Z1070,Z1070⟩,⟨(R u100 Z2063 100),Z5430,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u49 Z2932 49),(R (R Z6734 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z401,(R Z4068 u76 76),Z7766,Z401⟩,⟨Z1294,(R Z4959 u76 76),Z1294,Z1294⟩,⟨(R (R (R u108 (R Z2291 u76 76) 108) u112 112) u124 124),(R Z5705 u124 124),(R (R (R u108 (R Z2291 u76 76) 108) u112 112) u124 124),(R (R (R u108 (R Z2291 u76 76) 108) u112 112) u124 124)⟩,⟨(R u127 Z3151 127),(R (R Z6932 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z582,(R Z4300 u112 112),Z582,Z582⟩,⟨Z1490,Z5112,Z1490,Z1490⟩,⟨(R u49 Z2546 49),Z6019,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3321,Z7117,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,Z7356,(R u1 Z42 1)⟩,⟨Z886,(R Z4710 u112 112),Z886,Z886⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5310 u124 124),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R Z2800 u102 102),Z6455,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u38 Z263 38),Z3860,(R Z7578 u94 94),(R u38 Z263 38)⟩,⟨(R Z1098 u24 24),(R (R Z4855 u96 96) u112 112),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2121,(R (R Z5504 u112 112) u124 124),Z2121,Z2121⟩,⟨Z2978,Z6776,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4116 u76 76) u124 124),(R Z7831 u40 40),(R u65 Z441 65)⟩,⟨Z1317,(R (R Z5004 u76 76) u96 96),Z1317,Z1317⟩,⟨(R u110 Z2380 110),(R (R Z5745 u96 96) u124 124),(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R Z3201 u46 46),Z6974,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u79 Z657 79),Z4358,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1509,(R Z5168 u112 112),Z1509,Z1509⟩,⟨(R u49 Z2597 49),Z6136,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3394,(R Z7185 u82 82),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3677,(R (R (R Z7490 u24 24) u88 88) u94 94),(R u65 Z115 65)⟩,⟨Z970,(R Z4743 u76 76),Z970,Z970⟩,⟨(R Z1919 u102 102),(R Z5338 u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2841 127),Z6559,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z298 u102 102),Z3894,Z7650,(R Z298 u102 102)⟩,⟨(R Z1153 u24 24),(R Z4907 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u110 (R u108 Z2163 108) 110),(R (R Z5540 u96 96) u124 124),(R u110 (R u108 Z2163 108) 110),(R u110 (R u108 Z2163 108) 110)⟩,⟨Z3011,Z6821,Z3011,Z3011⟩⟩,⟨⟨Z478,(R Z4174 u112 112),Z478,Z478⟩,⟨(R u91 Z1381 91),(R (R Z5053 u76 76) u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5848 u112 112) u124 124),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3239 63),(R Z7020 u40 40),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u110 Z704 110),(R Z4416 u124 124),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5200,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2652,(R Z6203 u82 82),Z2652,Z2652⟩,⟨Z3452,(R (R Z7216 u82 82) u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3733,(R (R (R Z7514 u24 24) u88 88) u94 94),(R Z164 u36 36)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4770,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z1999 u40 40),(R Z5393 u112 112),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2888,(R Z6632 u40 40),Z2888,Z2888⟩⟩,⟨⟨(R u79 Z343 79),(R Z4006 u96 96),(R Z7694 u94 94),(R u79 Z343 79)⟩,⟨(R u91 Z1262 91),(R Z4934 u76 76),(R u91 Z1262 91),(R u91 Z1262 91)⟩,⟨(R u110 Z2180 110),(R Z5584 u124 124),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3073,(R Z6866 u40 40),Z3073,Z3073⟩⟩,⟨⟨(R Z509 u76 76),(R Z4246 u124 124),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1412,(R Z5077 u96 96),Z1412,Z1412⟩,⟨(R u113 Z2529 113),Z5918,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3265 63),(R (R Z7085 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4524 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1729 38),(R Z5224 u96 96),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2695 u124 124),Z6288,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3505,(R Z7248 u82 82),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3595,(R (R (R Z7309 u24 24) u88 88) u94 94),(R u65 Z29 65)⟩,⟨(R u15 Z768 15),(R Z4633 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1845 100),(R Z5288 u112 112),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u38 Z2767 38),(R (R Z6391 u24 24) u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3826,(R (R Z7545 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1075,(R Z4811 u124 124),Z1075,Z1075⟩,⟨Z2083,Z5453,Z2083,Z2083⟩,⟨(R u113 Z2947 113),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4078 u76 76) u96 96),(R Z7780 u40 40),(R Z405 u88 88)⟩,⟨Z1298,(R Z4965 u76 76),Z1298,Z1298⟩,⟨(R Z2317 u46 46),(R (R Z5728 u96 96) u112 112),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u127 Z3162 127),(R (R Z6949 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4310,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5130,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u49 Z2550 49),(R (R Z6047 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3327,(R Z7130 u40 40),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,Z7387,(R u65 Z62 65)⟩,⟨Z917,(R Z4718 u112 112),Z917,Z917⟩,⟨Z1871,(R Z5316 u96 96),Z1871,Z1871⟩,⟨(R Z2804 u102 102),(R Z6500 u94 94),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z268,Z3866,(R Z7598 u40 40),Z268⟩,⟨Z1112,(R Z4879 u112 112),Z1112,Z1112⟩,⟨Z2131,(R Z5508 u124 124),Z2131,Z2131⟩,⟨Z2984,(R (R Z6794 u24 24) u88 88),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z450 65),Z4126,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5009 u76 76) u96 96),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R (R u110 (R Z2395 u102 102) 110) u112 112),(R (R Z5749 u96 96) u112 112),(R (R u110 (R Z2395 u102 102) 110) u112 112),(R (R u110 (R Z2395 u102 102) 110) u112 112)⟩,⟨(R u110 Z3211 110),Z6980,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨Z669,Z4366,Z669,Z669⟩,⟨Z1513,(R Z5179 u112 112),Z1513,Z1513⟩,⟨(R u49 Z2610 49),Z6147,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3401,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,(R (R Z7499 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z978,(R (R Z4747 u76 76) u112 112),Z978,Z978⟩,⟨(R u38 Z1930 38),(R Z5359 u112 112),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2850 127),(R Z6575 u40 40),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3950,(R Z7660 u40 40),(R u15 Z305 15)⟩,⟨Z1168,(R (R Z4917 u76 76) u112 112),Z1168,Z1168⟩,⟨(R u110 Z2167 110),Z5563,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R Z3015 u124 124),(R Z6829 u94 94),(R Z3015 u124 124),(R Z3015 u124 124)⟩⟩,⟨⟨Z484,Z4186,Z484,Z484⟩,⟨(R (R u91 Z1389 91) u95 95),Z5057,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z5853 u112 112),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u63 Z3247 63),(R Z7040 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u110 Z712 110),Z4482,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R Z1630 u24 24),Z5205,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2668 u36 36),(R Z6211 u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3460,(R (R Z7227 u82 82) u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z173,Z3756,(R (R (R Z7520 u24 24) u88 88) u94 94),Z173⟩,⟨Z1023,Z4777,Z1023,Z1023⟩,⟨Z2006,Z5400,Z2006,Z2006⟩,⟨Z2902,Z6667,Z2902,Z2902⟩⟩,⟨⟨Z353,(R Z4034 u112 112),(R Z7710 u94 94),Z353⟩,⟨Z1268,(R Z4938 u76 76),Z1268,Z1268⟩,⟨Z2203,(R Z5656 u96 96),Z2203,Z2203⟩,⟨(R Z3092 u44 44),(R Z6884 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z513 15),Z4258,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u91 Z1422 91),Z5085,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u113 Z2533 113),Z5960,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3269 63),(R (R Z7089 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4530 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1782,Z5232,Z1782,Z1782⟩,⟨(R u49 Z2717 49),Z6319,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3522,(R Z7255 u82 82),Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3536,(R Z7263 u82 82),(R u1 Z18 1)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z4538 u96 96) u112 112),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1789 u36 36),(R Z5254 u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2733 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3762,(R (R Z7525 u24 24) u88 88),(R u100 Z183 100)⟩,⟨Z1051,(R Z4782 u124 124),Z1051,Z1051⟩,⟨Z2019,(R (R Z5413 u112 112) u124 124),Z2019,Z2019⟩,⟨(R Z2910 u88 88),(R Z6714 u82 82),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4046,Z7740,(R (R Z379 u24 24) u40 40)⟩,⟨Z1286,(R (R Z4948 u76 76) u112 112),Z1286,Z1286⟩,⟨(R u108 Z2218 108),(R Z5662 u96 96),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3097 u44 44),(R (R (R Z6903 u24 24) u82 82) u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u91 (R u79 Z555 79) 91),(R Z4271 u96 96),(R u91 (R u79 Z555 79) 91),(R u91 (R u79 Z555 79) 91)⟩,⟨Z1456,(R Z5098 u112 112),Z1456,Z1456⟩,⟨(R u113 Z2538 113),Z5991,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3274 63),Z7106,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z35,Z3615,(R (R Z7319 u24 24) u88 88),Z35⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4678 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5297,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2781,Z6412,Z2781,Z2781⟩⟩,⟨⟨Z244,Z3832,(R (R Z7555 u24 24) u88 88),Z244⟩,⟨Z1084,(R Z4822 u112 112),Z1084,Z1084⟩,⟨Z2105,(R (R Z5462 u96 96) u124 124),Z2105,Z2105⟩,⟨(R u113 Z2958 113),(R (R Z6757 u40 40) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4100 u76 76),(R Z7800 u40 40),(R u1 Z421 1)⟩,⟨Z1303,(R Z4976 u76 76),Z1303,Z1303⟩,⟨(R u110 Z2328 110),(R (R Z5734 u96 96) u112 112),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3177,(R (R Z6956 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z634 15),(R Z4328 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1502,Z5137,Z1502,Z1502⟩,⟨(R u113 Z2572 113),Z6108,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3352,Z7161,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3661,(R (R Z7408 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z950,(R Z4733 u76 76),Z950,Z950⟩,⟨Z1885,(R Z5329 u96 96),Z1885,Z1885⟩,⟨(R u63 Z2814 63),Z6536,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z285,Z3878,(R Z7640 u94 94),Z285⟩,⟨(R (R Z1127 u82 82) u94 94),Z4897,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2144,Z5531,Z2144,Z2144⟩,⟨Z2991,(R (R (R Z6799 u24 24) u40 40) u88 88),Z2991,Z2991⟩⟩,⟨⟨Z463,Z4144,Z463,Z463⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5038 u76 76) u112 112),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2401,(R Z5824 u112 112),Z2401,Z2401⟩,⟨(R Z3225 u94 94),(R Z6991 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z692,(R Z4380 u96 96),Z692,Z692⟩,⟨Z1518,(R Z5190 u124 124),Z1518,Z1518⟩,⟨(R u113 Z2632 113),(R (R (R Z6177 u24 24) u82 82) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3420,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z139,Z3708,(R (R (R Z7505 u24 24) u40 40) u88 88),Z139⟩,⟨Z986,Z4753,Z986,Z986⟩,⟨(R (R (R u38 Z1946 38) u40 40) u46 46),(R Z5366 u96 96),(R (R (R u38 Z1946 38) u40 40) u46 46),(R (R (R u38 Z1946 38) u40 40) u46 46)⟩,⟨(R Z2880 u40 40),Z6596,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z320 15),Z3981,(R Z7672 u40 40),(R u15 Z320 15)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z4922 u76 76),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u110 (R u108 Z2173 108) 110),(R Z5575 u124 124),(R u110 (R u108 Z2173 108) 110),(R u110 (R u108 Z2173 108) 110)⟩,⟨(R u63 Z3023 63),(R Z6838 u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z502,(R Z4211 u96 96),Z502,Z502⟩,⟨Z1405,Z5065,Z1405,Z1405⟩,⟨(R u49 Z2516 49),(R Z5865 u112 112),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3253 127),Z7058,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4498 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5211 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2679 100),(R (R Z6240 u24 24) u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3488,(R Z7236 u82 82),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3557,(R (R Z7275 u40 40) u82 82),(R u65 Z22 65)⟩,⟨(R u15 Z761 15),(R Z4544 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1799 100),(R Z5261 u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2744 113),(R (R Z6371 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3773,(R (R (R Z7532 u24 24) u40 40) u88 88),(R u1 Z201 1)⟩,⟨Z1058,(R Z4788 u96 96),Z1058,Z1058⟩,⟨Z2028,(R Z5420 u96 96),Z2028,Z2028⟩,⟨(R u49 Z2917 49),Z6723,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z392,(R Z4060 u76 76),(R Z7751 u40 40),Z392⟩,⟨Z1291,(R Z4952 u76 76),Z1291,Z1291⟩,⟨(R u108 Z2225 108),(R Z5702 u112 112),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3136 63),(R Z6909 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z573,Z4292,Z573,Z573⟩,⟨Z1470,(R Z5104 u96 96),Z1470,Z1470⟩,⟨(R u49 Z2543 49),Z6000,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3318,(R Z7111 u40 40),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R Z7350 u94 94),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4692,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5307 u112 112),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2792,(R Z6424 u40 40),Z2792,Z2792⟩⟩,⟨⟨(R u38 Z260 38),Z3854,(R (R Z7566 u24 24) u88 88),(R u38 Z260 38)⟩,⟨Z1094,(R Z4845 u112 112),Z1094,Z1094⟩,⟨Z2115,(R Z5492 u124 124),Z2115,Z2115⟩,⟨Z2968,Z6767,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z434 65),(R Z4110 u76 76),Z7806,(R u65 Z434 65)⟩,⟨Z1307,(R (R Z4998 u76 76) u112 112),Z1307,Z1307⟩,⟨Z2338,(R (R Z5739 u96 96) u112 112),Z2338,Z2338⟩,⟨(R Z3198 u46 46),(R Z6971 u94 94),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4354 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1506,(R Z5145 u96 96),Z1506,Z1506⟩,⟨Z2594,Z6131,Z2594,Z2594⟩,⟨Z3378,(R (R Z7177 u82 82) u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3671,(R Z7468 u40 40),(R u1 Z92 1)⟩,⟨(R u91 Z961 91),(R Z4737 u76 76),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1911,Z5335,Z1911,Z1911⟩,⟨(R u127 Z2834 127),(R Z6544 u40 40),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3882,(R Z7645 u40 40),(R Z295 u102 102)⟩,⟨Z1142,(R Z4904 u76 76),Z1142,Z1142⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z5537 u96 96),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z3008,(R Z6811 u40 40),Z3008,Z3008⟩⟩,⟨⟨Z472,Z4168,Z472,Z472⟩,⟨(R u91 Z1375 91),(R Z5048 u76 76),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5834 u112 112),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3235 63),Z7014,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z696 u46 46),(R Z4408 u112 112),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1526,Z5194,Z1526,Z1526⟩,⟨(R u113 Z2636 113),(R Z6195 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3437,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z152,Z3721,(R (R Z7511 u24 24) u88 88),Z152⟩,⟨Z1016,(R Z4764 u112 112),Z1016,Z1016⟩,⟨Z1989,(R Z5370 u96 96),Z1989,Z1989⟩,⟨(R (R Z2884 u24 24) u40 40),Z6607,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z335 79),Z3994,(R Z7689 u94 94),(R u79 Z335 79)⟩,⟨(R Z1257 u27 27),(R Z4929 u76 76),(R Z1257 u27 27),(R Z1257 u27 27)⟩,⟨(R u108 Z2177 108),(R Z5581 u112 112),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3061 127),Z6853,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4232,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1409,Z5072,Z1409,Z1409⟩,⟨(R u113 Z2526 113),(R (R Z5871 u112 112) u124 124),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3260 127),(R (R Z7082 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4508 u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5220 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2686,Z6256,Z2686,Z2686⟩,⟨Z3496,(R (R (R Z7241 u40 40) u82 82) u94 94),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3581,(R Z7291 u82 82),(R u65 Z26 65)⟩,⟨(R u15 Z765 15),(R Z4550 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1809,(R Z5265 u96 96),Z1809,Z1809⟩,⟨(R u38 Z2756 38),(R (R (R Z6376 u24 24) u40 40) u88 88),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3799,(R (R (R Z7539 u24 24) u40 40) u88 88),(R u65 Z225 65)⟩,⟨Z1071,(R Z4802 u96 96),Z1071,Z1071⟩,⟨Z2066,(R Z5443 u96 96),Z2066,Z2066⟩,⟨(R u113 Z2940 113),Z6738,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4074 u76 76),Z7767,(R Z402 u88 88)⟩,⟨Z1295,(R (R Z4962 u76 76) u112 112),Z1295,Z1295⟩,⟨Z2295,Z5706,Z2295,Z2295⟩,⟨(R u127 Z3152 127),Z6934,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4302,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1491,(R Z5113 u124 124),Z1491,Z1491⟩,⟨(R u49 Z2547 49),Z6023,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3323,(R Z7120 u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3637,Z7361,(R u1 Z43 1)⟩,⟨Z887,(R Z4712 u112 112),Z887,Z887⟩,⟨(R u100 Z1863 100),Z5311,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2801,Z6460,Z2801,Z2801⟩⟩,⟨⟨Z264,Z3861,(R Z7587 u94 94),Z264⟩,⟨(R Z1099 u24 24),(R Z4856 u96 96),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨Z2122,(R Z5505 u112 112),Z2122,Z2122⟩,⟨Z2979,(R (R Z6779 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z446 65),(R Z4120 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1318,(R (R Z5005 u76 76) u96 96),Z1318,Z1318⟩,⟨(R u110 Z2381 110),(R Z5746 u96 96),(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R Z3203 u46 46),(R Z6975 u40 40),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u79 Z658 79),Z4360,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1510,(R Z5174 u112 112),Z1510,Z1510⟩,⟨(R u49 Z2598 49),Z6139,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3395,(R Z7186 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3680,(R (R Z7492 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z972,(R Z4744 u76 76),Z972,Z972⟩,⟨(R Z1920 u102 102),Z5339,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2846 127),Z6563,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z299 u102 102),(R Z3898 u76 76),Z7651,(R Z299 u102 102)⟩,⟨(R Z1154 u24 24),(R Z4909 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2164 108),(R Z5541 u96 96),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3012 u124 124),(R Z6822 u40 40),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z480,(R Z4176 u112 112),Z480,Z480⟩,⟨(R u91 Z1382 91),(R (R Z5054 u76 76) u124 124),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z5849 u112 112),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u63 Z3241 63),(R Z7021 u40 40),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u110 Z706 110),Z4420,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R Z1627 u24 24),Z5202,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2656,(R Z6204 u82 82),Z2656,Z2656⟩,⟨Z3454,(R Z7218 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3735,(R (R (R (R Z7515 u24 24) u40 40) u88 88) u94 94),(R Z165 u36 36)⟩,⟨(R Z1020 u82 82),Z4772,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R Z2001 u40 40),(R Z5395 u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2896,(R Z6643 u40 40),Z2896,Z2896⟩⟩,⟨⟨(R u79 Z344 79),(R Z4008 u96 96),(R Z7695 u94 94),(R u79 Z344 79)⟩,⟨(R u91 Z1264 91),(R (R Z4935 u76 76) u124 124),(R u91 Z1264 91),(R u91 Z1264 91)⟩,⟨(R u110 Z2181 110),Z5585,(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨Z3080,(R Z6867 u40 40),Z3080,Z3080⟩⟩,⟨⟨Z510,(R Z4248 u124 124),Z510,Z510⟩,⟨Z1413,Z5080,Z1413,Z1413⟩,⟨(R u113 Z2530 113),(R Z5926 u40 40),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3266 63),(R (R Z7086 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4525 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1736 u36 36),Z5227,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2700,Z6292,Z2700,Z2700⟩,⟨Z3506,(R Z7249 u82 82),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3598,(R (R Z7311 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R u79 Z786 79),(R Z4635 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5290 u124 124),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2768,(R (R Z6392 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z233 65),Z3827,(R (R (R Z7546 u24 24) u40 40) u88 88),(R u65 Z233 65)⟩,⟨Z1076,Z4812,Z1076,Z1076⟩,⟨Z2084,(R Z5456 u96 96),Z2084,Z2084⟩,⟨(R u113 Z2952 113),(R Z6752 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z406,(R (R Z4079 u76 76) u96 96),(R Z7781 u40 40),Z406⟩,⟨Z1299,(R (R Z4968 u76 76) u96 96),Z1299,Z1299⟩,⟨(R Z2318 u46 46),(R Z5729 u96 96),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3163 127),(R (R Z6950 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z618,Z4314,Z618,Z618⟩,⟨(R (R Z1496 u94 94) u95 95),Z5131,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u49 Z2551 49),(R (R Z6048 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3328,(R Z7145 u40 40),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,Z7395,(R u65 Z63 65)⟩,⟨Z940,(R Z4720 u112 112),Z940,Z940⟩,⟨(R u38 Z1873 38),(R Z5323 u112 112),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2805 u102 102),(R Z6503 u94 94),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z275,Z3868,Z7611,Z275⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),Z4882,(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2133,(R Z5521 u96 96),Z2133,Z2133⟩,⟨Z2986,(R (R (R Z6795 u24 24) u88 88) u94 94),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z452 65),Z4130,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R (R Z5010 u76 76) u96 96) u124 124),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R (R u110 (R Z2396 u102 102) 110) u112 112),(R (R Z5750 u96 96) u124 124),(R (R u110 (R Z2396 u102 102) 110) u112 112),(R (R u110 (R Z2396 u102 102) 110) u112 112)⟩,⟨Z3214,Z6981,Z3214,Z3214⟩⟩,⟨⟨Z671,Z4374,Z671,Z671⟩,⟨Z1514,(R Z5183 u112 112),Z1514,Z1514⟩,⟨(R u113 Z2621 113),Z6163,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3412,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3697,(R (R (R Z7501 u24 24) u88 88) u94 94),(R u65 Z127 65)⟩,⟨Z979,(R Z4748 u76 76),Z979,Z979⟩,⟨(R u38 Z1931 38),Z5360,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2852 127),(R Z6576 u40 40),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3958 u112 112),Z7664,(R u15 Z308 15)⟩,⟨Z1171,(R Z4918 u76 76),Z1171,Z1171⟩,⟨(R u110 Z2168 110),(R Z5564 u124 124),(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨Z3016,(R Z6831 u94 94),Z3016,Z3016⟩⟩,⟨⟨Z485,Z4190,Z485,Z485⟩,⟨(R (R u91 Z1390 91) u95 95),Z5058,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5857 u112 112),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3248 127),(R (R Z7042 u82 82) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u110 Z715 110),Z4486,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R Z1631 u24 24),(R Z5206 u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2670 u36 36),(R Z6212 u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3463,(R Z7228 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3758,(R (R (R Z7521 u24 24) u88 88) u94 94),(R u100 Z174 100)⟩,⟨Z1025,Z4778,Z1025,Z1025⟩,⟨Z2007,Z5402,Z2007,Z2007⟩,⟨Z2906,Z6668,Z2906,Z2906⟩⟩,⟨⟨(R Z375 u40 40),(R Z4036 u112 112),(R Z7711 u94 94),(R Z375 u40 40)⟩,⟨Z1271,(R Z4940 u76 76),Z1271,Z1271⟩,⟨Z2204,(R Z5657 u96 96),Z2204,Z2204⟩,⟨Z3093,Z6885,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z517 15),Z4259,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),(R Z5086 u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨(R u113 Z2534 113),(R Z5964 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3270 63),(R (R Z7092 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4532 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1783,(R Z5233 u124 124),Z1783,Z1783⟩,⟨(R u49 Z2719 49),(R Z6323 u40 40),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3525,(R Z7256 u82 82),Z3525,Z3525⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36677 ok36677)
