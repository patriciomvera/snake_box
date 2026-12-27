import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s33788 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244397) (lf 57349) (lf 57349)) (node (lf 1319057) (lf 7896044218846057807900) (lf 1319057) (lf 1319057)) (node (lf 5167996997) (lf 1004411577950584844) (lf 5167996997) (lf 5167996997)) (node (lf 16846332147) (lf 134155988795496) (lf 16846332147) (lf 16846332147))) (node (node (lf 2885787659) (lf 1134996726765027356) (lf 2885787659) (lf 2885787659)) (node (lf 1581201) (lf 1116998268757737512) (lf 1581201) (lf 1581201)) (node (lf 1089988771729391762) (lf 122609103208522) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1153058410315284712) (lf 1098981670956761148) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5570256915) (lf 1135019267223158860) (lf 5570256915) (lf 5570256915)) (node (lf 66524816023605) (lf 963882476215304244) (lf 66524816023605) (lf 66524816023605)) (node (lf 6241869901) (lf 7453367388276404027404) (lf 6241869901) (lf 6241869901)) (lf 1958079)) (node (node (lf 14698111115) (lf 819734302656217104) (lf 14698111115) (lf 14698111115)) (node (lf 17248559289) (lf 9298086860234290741312) (lf 17248559289) (lf 17248559289)) (node (lf 16040911047) (lf 107763548586026) (lf 16040911047) (lf 16040911047)) (lf 3506487))) (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 100617059360903) (lf 8855355975473992138780) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132458639373) (lf 14966734898) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727329300533) (lf 8560136024794692288562) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 42333143965709) (lf 864786796906020910) (lf 42333143965709) (lf 42333143965709)) (node (lf 1089971177395601554) (lf 1080981565829988392) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327403610181) (lf 81372987424776) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980598971) (lf 1044946171472969802) (lf 16980598971) (lf 16980598971))) (node (node (lf 46732801122309) (lf 1135024764781297750) (lf 46732801122309) (lf 46732801122309)) (node (lf 138001394393243) (lf 1117010363385823284) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053766813) (lf 9003056020057410568204) (lf 139103053766813) (lf 139103053766813)) (lf 17249018049)) (node (node (lf 121506572230797) (lf 9298023783451228373008) (lf 121506572230797) (lf 121506572230797)) (node (lf 97926681115943859833552900) (lf 9150512914241415659596) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16175145189) (lf 134152364916786) (lf 16175145189) (lf 16175145189)) (lf 3227973))) (node (node (node (lf 13221601413) (lf 89619861667856) (lf 13221601413) (lf 13221601413)) (node (lf 32438747488267) (lf 9298140883638609985564) (lf 32438747488267) (lf 32438747488267)) (node (lf 131405532717255) (lf 15571083368) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147479) (lf 891813888537444408) (lf 8121147479) (lf 8121147479))) (node (node (lf 112710479093893) (lf 131948912074804) (lf 112710479093893) (lf 112710479093893)) (node (lf 11363716797751741530132) (lf 7600977388355065577518) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12618104419557713788950) (lf 828737104132898824) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 139105067245789)) (node (node (lf 1761431) (lf 79168327188496) (lf 1761431) (lf 1761431)) (node (lf 35738221977629) (lf 9150503894947532996662) (lf 35738221977629) (lf 35738221977629)) (node (lf 942187) (lf 7231952420594004721684) (lf 942187) (lf 942187)) (lf 3326217)) (node (node (lf 8117414157133615890572) (lf 1134986279256752144) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 127007486173319) (lf 8043744299713359953998) (lf 127007486173319) (lf 127007486173319)) (node (lf 68727060930661) (lf 120958896275516) (lf 68727060930661) (lf 68727060930661)) (lf 3277139))) (node (node (node (lf 13356032135) (lf 1080953530431176720) (lf 13356032135) (lf 13356032135)) (node (lf 25841409253391) (lf 864791188308672552) (lf 25841409253391) (lf 25841409253391)) (node (lf 630801) (lf 1004418177570586674) (lf 630801) (lf 630801)) (node (lf 66528306077753) (lf 1044936275868319800) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7600842263877932630150) (lf 102265520816186) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101717107859607) (lf 864793387331960884) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765561280206010400794) (lf 120955675049996) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 1007727)) (node (node (lf 101165137297544) (lf 8043564121643404345360) (lf 101165137297544) (lf 101165137297544)) (node (lf 516155) (lf 1080966172667183162) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 93469628776486) (lf 7047258181) (lf 7047258181)) (lf 3162407)) (node (node (lf 1237135) (lf 783712102706954268) (lf 1237135) (lf 1237135)) (node (lf 120410416455883) (lf 9150666042126304673878) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943791) (lf 115462277578826) (lf 16040943791) (lf 16040943791)) (lf 3318163)))) (node (node (node (node (lf 90119) (lf 3285391) (lf 90119) (lf 90119)) (node (lf 352291) (lf 7527136358968959959068) (lf 352291) (lf 352291)) (node (lf 59928551710789) (lf 122604942622732) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577880243) (lf 8117414160427787976742) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403029131) (lf 102265520603176) (lf 10403029131) (lf 10403029131)) (node (lf 131954281660560) (lf 963882476215304232) (lf 131954281660560) (lf 131954281660560)) (node (lf 48933972369477) (lf 122609640079442) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153058410315186360) (lf 8117477227315245695044) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12013707411) (lf 1135020366734786638) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184567) (lf 1135019264605519924) (lf 136902151184567) (lf 136902151184567)) (node (lf 51133398294557) (lf 9002893890470824935436) (lf 51133398294557) (lf 51133398294557)) (lf 1056893)) (node (node (lf 33537050976269) (lf 9297978747454954586128) (lf 33537050976269) (lf 33537050976269)) (node (lf 581699) (lf 1116998268757901376) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 11409391658) (lf 15503777959) (lf 15503777959)) (lf 3473723))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 7896134290838605381660) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 14966816828) (lf 112713566560397) (lf 112713566560397)) (node (lf 112434676543674628493180980) (lf 846777890921480248) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 9887797112474236461060) (lf 981880387217866798) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 31339638579221) (lf 1117012562409111592) (lf 31339638579221) (lf 31339638579221)) (node (lf 51132995510293) (lf 101164197019656) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846250171) (lf 1044956066809086040) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182981059645083369476) (lf 1135043456478969976) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 7010609527555859234970) (lf 1117024657037197364) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138553297944732) (lf 101165002326036) (lf 138553297944732) (lf 138553297944732)) (lf 3187075)) (node (node (lf 121506840682645) (lf 8855355968876922372112) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630279) (lf 1117004865827668044) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 111063023042616) (lf 1925227) (lf 1925227)) (lf 3162439))) (node (node (node (lf 2617319431) (lf 79169333919760) (lf 2617319431) (lf 2617319431)) (node (lf 11745452171) (lf 918829986595848232) (lf 11745452171) (lf 11745452171)) (node (lf 1071978770998051014) (lf 16376389748) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712130803) (lf 909828287046959160) (lf 16712130803) (lf 16712130803))) (node (node (lf 1171471) (lf 837769597188259894) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 963865983540953134) (lf 31339772796967) (lf 31339772796967)) (node (lf 999917328870719638) (lf 81373255860236) (lf 999917328870719638) (lf 999917328870719638)) (lf 141304224719037)) (node (node (lf 14429642887) (lf 918813493921382416) (lf 14429642887) (lf 14429642887)) (node (lf 12953559227) (lf 1116992771199762486) (lf 12953559227) (lf 12953559227)) (node (lf 1925349) (lf 7748479269057321205780) (lf 1925349) (lf 1925349)) (lf 3408145)) (node (node (lf 221199) (lf 9150566924451595370512) (lf 221199) (lf 221199)) (node (lf 15637995657) (lf 9150666037728258162766) (lf 15637995657) (lf 15637995657)) (node (lf 13429788193594314408012) (lf 111063828348996) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3424597))) (node (node (node (lf 22541129293829) (lf 783715955829489692) (lf 22541129293829) (lf 22541129293829)) (node (lf 11745452199) (lf 963870381587218472) (lf 11745452199) (lf 11745452199)) (node (lf 50033618231379) (lf 1004413780731969604) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955258445950943288) (lf 882808886963765308) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1140957193) (lf 1135009371618508858) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 1116994970222805044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003542139091) (lf 801717706734059532) (lf 138003542139091) (lf 138003542139091)) (lf 2105591)) (node (node (lf 1946378259) (lf 864770297587728400) (lf 1946378259) (lf 1946378259)) (node (lf 1564859) (lf 8855401027962940342330) (lf 1564859) (lf 1564859)) (node (lf 16443580645) (lf 107763280150566) (lf 16443580645) (lf 16443580645)) (lf 3244331)) (node (node (lf 1826959) (lf 918820090991247388) (lf 1826959) (lf 1826959)) (node (lf 120410282221707) (lf 1826879) (lf 120410282221707) (lf 120410282221707)) (node (lf 8855513644349823500462) (lf 134153975529546) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3309941) (lf 1106053) (lf 1106053)) (node (lf 1466531) (lf 8043645193033766928412) (lf 1466531) (lf 1466531)) (node (lf 59928551710733) (lf 122605479329812) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224480056519836713138) (lf 7453313361573549899818) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624270987) (lf 10939433000) (lf 13624270987) (lf 13624270987)) (node (lf 32439150206995) (lf 113255335444520) (lf 32439150206995) (lf 32439150206995)) (node (lf 64327672045651) (lf 122610311200856) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615723) (lf 9002956971651933814852) (lf 8389615723) (lf 8389615723))) (node (node (lf 12013756563) (lf 119857706909780) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 1117005965339246644) (lf 1531963) (lf 1531963)) (node (lf 6241820701) (lf 9002920912068589207564) (lf 6241820701) (lf 6241820701)) (lf 8658034753)) (node (node (lf 85837127537679366701088780) (lf 9297996761853464100880) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630403) (lf 8855419045659984740416) (lf 1630403) (lf 1630403)) (node (lf 13282196226605860044900) (lf 107764085456946) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3375425))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999399) (lf 981870486714220572) (lf 57728185999399) (lf 57728185999399)) (node (lf 990904631520952460) (lf 13557555274) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1135043461982863588) (lf 9002857885863061717048) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 112710479093899) (lf 100066497314868) (lf 112710479093899) (lf 112710479093899)) (node (lf 64324987412501) (lf 837765192095268910) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762089264516544363790356) (lf 115457848393736) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727732084845) (lf 9003056064037875679324) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537312389) (lf 7084252365015470014480) (lf 10537312389) (lf 10537312389)) (node (lf 9224227823600260169882) (lf 7527136373262611120182) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 111060607123476) (lf 1827031) (lf 1827031)) (lf 3285391)) (node (node (lf 121506572181645) (lf 8043708236831480463376) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027664488512300269574) (lf 8855419052257054507084) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7181262891) (lf 127555697705016) (lf 7181262891) (lf 7181262891)) (lf 3342663))) (node (node (node (lf 9597689991) (lf 918823943845543952) (lf 9597689991) (lf 9597689991)) (node (lf 15771984011) (lf 105557411659816) (lf 15771984011) (lf 15771984011)) (node (lf 8781650092016033906830) (lf 122606687289382) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880279) (lf 945857084065988664) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956875) (lf 100066497560630) (lf 9731956875) (lf 9731956875)) (node (lf 65424633159703) (lf 1135002771931168814) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401685) (lf 97865930522636) (lf 5973401685) (lf 5973401685)) (lf 1153060609606975676)) (node (node (lf 12416376969) (lf 981863889644093456) (lf 12416376969) (lf 12416376969)) (node (lf 16980091067) (lf 7600923351756606799930) (lf 16980091067) (lf 16980091067)) (node (lf 1990887) (lf 8117450179329202356244) (lf 1990887) (lf 1990887)) (lf 3326229)) (node (node (lf 1319063) (lf 85765396955164) (lf 1319063) (lf 1319063)) (node (lf 127556637982856) (lf 1135024762163740756) (lf 127556637982856) (lf 127556637982856)) (node (lf 7584210991) (lf 127556503011396) (lf 7584210991) (lf 7584210991)) (lf 3178841))) (node (node (node (lf 1188972292932182022) (lf 864780749122306076) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 16040452263) (lf 963872580610506792) (lf 16040452263) (lf 16040452263)) (node (lf 102158438002440724053245970) (lf 122608700719172) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 113643749955257345633878072) (lf 909830484728037436) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 9731940489) (lf 963875884313002048) (lf 9731940489) (lf 9731940489)) (node (lf 1515577) (lf 105558753935412) (lf 1515577) (lf 1515577)) (node (lf 138003407855819) (lf 7748461250260765179916) (lf 138003407855819) (lf 138003407855819)) (lf 2056439)) (node (node (lf 6107389979) (lf 963849490866274320) (lf 6107389979) (lf 6107389979)) (node (lf 11806208975238779568160) (lf 918839882737614912) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892455) (lf 11140792358) (lf 1892455) (lf 1892455)) (lf 3457327)) (node (node (lf 4362346525) (lf 1116978477548339228) (lf 4362346525) (lf 4362346525)) (node (lf 129206509461643) (lf 1004418174752014344) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194345) (lf 134154512400466) (lf 16175194345) (lf 16175194345)) (lf 3309923)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 7600977378459460927516) (lf 56628003282983) (lf 56628003282983)) (node (lf 7315628109) (lf 14966636582) (lf 7315628109) (lf 7315628109)) (node (lf 68727597867093) (lf 8560136020396645777450) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7453250302387237781643) (lf 138549404860456) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133602945163411) (lf 117653516222504) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327135158293) (lf 1099000919389798492) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255135803) (lf 990899677409542212) (lf 8255135803) (lf 8255135803))) (node (node (lf 1220629) (lf 136352529055828) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 131948912214068) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51132995575837) (lf 1098955282677694476) (lf 51132995575837) (lf 51132995575837)) (lf 17249050873)) (node (node (lf 85837127663781805736230924) (lf 7896071233846752313360) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11953940565911115702338) (lf 9298276011418640646208) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 136905372803303) (lf 11946098738) (lf 136905372803303) (lf 136905372803303)) (lf 3522881))) (node (node (node (lf 9463472261) (lf 3539327) (lf 9463472261) (lf 9463472261)) (node (lf 1333122668064743462) (lf 8855401011470265925660) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 120960037978252) (lf 1564760) (lf 120960037978252) (lf 120960037978252)) (node (lf 138555110105316) (lf 8117450199120411656248) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 10537279629) (lf 113260637044788) (lf 10537279629) (lf 10537279629)) (node (lf 64325524299797) (lf 9150404811357684154414) (lf 64325524299797) (lf 64325524299797)) (node (lf 48934106587207) (lf 9127690248) (lf 48934106587207) (lf 48934106587207)) (lf 114852675792889672658288700)) (node (node (lf 5838921751) (lf 8043483056850111528976) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311931) (lf 9150449851752004452406) (lf 68723839311931) (lf 68723839311931)) (node (lf 1585337443753328672) (lf 127553281785876) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3178761)) (node (node (lf 8117288054694580748428) (lf 963849490866536464) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15503843527) (lf 963883575726997582) (lf 15503843527) (lf 15503843527)) (node (lf 16846250155) (lf 108864268189756) (lf 16846250155) (lf 16846250155)) (lf 3293515))) (node (node (node (lf 11208351879) (lf 963859940119330832) (lf 11208351879) (lf 11208351879)) (node (lf 1400973) (lf 117653515960360) (lf 1400973) (lf 1400973)) (node (lf 925775) (lf 1099000915765919782) (lf 925775) (lf 925775)) (node (lf 16577650871) (lf 1098979471933505592) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706443) (lf 1135007172595253302) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407757334) (lf 918834384642424884) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1549304248486510676) (lf 108861046964236) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 1153060609204125884)) (node (node (lf 12416458889) (lf 783705503489703952) (lf 12416458889) (lf 12416458889)) (node (lf 139101174472861) (lf 8855301948771138011194) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990819) (lf 9002956945263654748180) (lf 1990819) (lf 1990819)) (lf 3522845)) (node (node (lf 1269911) (lf 85767544438812) (lf 1269911) (lf 1269911)) (node (lf 1663051) (lf 1117024657037197396) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 13288276038) (lf 16175194343) (lf 16175194343)) (lf 3391835))) (node (node (node (lf 1122437) (lf 963859940924637212) (lf 1122437) (lf 1122437)) (node (lf 8781505959233624260750) (lf 918839882200645672) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605092909203) (lf 122608834773062) (lf 133605092909203) (lf 133605092909203)) (node (lf 141303956283625) (lf 8117513251714218213436) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3422724115) (lf 1135012670153392192) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558569) (lf 1116998268757737524) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029609626) (lf 828739304498331660) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2023663)) (node (node (lf 14698127515) (lf 1134986279256490000) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705568800) (lf 927847081992372288) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040927463) (lf 134151559610406) (lf 16040927463) (lf 16040927463)) (lf 3424565)) (node (node (lf 532513) (lf 8855256896282189807644) (lf 532513) (lf 532513)) (node (lf 8634004080183119200394) (lf 12818939916) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7852679251) (lf 16375513176) (lf 7852679251) (lf 7852679251)) (lf 3228009))))) (node (node (node (node (node (lf 90117) (lf 3260781) (lf 90117) (lf 90117)) (node (lf 1581217) (lf 8855274910680699322396) (lf 1581217) (lf 1581217)) (node (lf 7315497035) (lf 1004413776973873164) (lf 7315497035) (lf 7315497035)) (node (lf 16443662547) (lf 16375513196) (lf 16443662547) (lf 16443662547))) (node (node (lf 5033271307) (lf 95668450738216) (lf 5033271307) (lf 5033271307)) (node (lf 1974465) (lf 1135012667535654952) (lf 1974465) (lf 1974465)) (node (lf 1089990970752647314) (lf 1004423676739420234) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9445854497302812360888) (lf 990895279363031100) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5570453523) (lf 963883583041880142) (lf 5570453523) (lf 5570453523)) (node (lf 66524279119913) (lf 981896874993221684) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389369947) (lf 882782498684698636) (lf 8389369947) (lf 8389369947)) (lf 9445859000902036996286)) (node (node (lf 14698373275) (lf 8043600150440423374864) (lf 14698373275) (lf 14698373275)) (node (lf 9445602264933595545760) (lf 963875879145603136) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040911015) (lf 111062083518506) (lf 16040911015) (lf 16040911015)) (lf 3522871))) (node (node (node (lf 1335435) (lf 3375485) (lf 1335435) (lf 1335435)) (node (lf 127005338427527) (lf 9150503880653881835548) (lf 127005338427527) (lf 127005338427527)) (node (lf 59928551661581) (lf 12819300408) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727329169461) (lf 9003056040948131495986) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9887797105876965343236) (lf 918829992434565166) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1089973376418857106) (lf 1117010363385823272) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 48933972254741) (lf 7453151213295266594824) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846315739) (lf 990907372917162066) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182836931262867980292) (lf 1135026963804553306) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 102816351084699) (lf 1080983764853276724) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053652125) (lf 91269397528596) (lf 139103053652125) (lf 139103053652125)) (lf 17248952513)) (node (node (lf 121508719730843) (lf 7600977371862391160848) (lf 121508719730843) (lf 121508719730843)) (node (lf 15369609413) (lf 963882476215369804) (lf 15369609413) (lf 15369609413)) (node (lf 16712016101) (lf 103366441533496) (lf 16712016101) (lf 16712016101)) (lf 3260741))) (node (node (node (lf 13221666949) (lf 783715955024183312) (lf 13221666949) (lf 13221666949)) (node (lf 10994736874783047434250) (lf 9150666010240467468316) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 113813078204559) (lf 1564780) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147447) (lf 909828285704781880) (lf 8121147447) (lf 8121147447))) (node (node (lf 13758472325) (lf 136350381572148) (lf 13758472325) (lf 13758472325)) (node (lf 11363716799950764785684) (lf 918829987132964910) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 12618104419557713690646) (lf 828737105475076104) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 139105067245757)) (node (node (lf 12282159251) (lf 819734300642836496) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311925) (lf 9150512902146787754038) (lf 68723839311925) (lf 68723839311925)) (node (lf 942115) (lf 7748461254658811691028) (lf 942115) (lf 942115)) (lf 3178765)) (node (node (lf 270363) (lf 8855401004873196158992) (lf 270363) (lf 270363)) (node (lf 8486466157489704943750) (lf 8855401038958056620110) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110016824881924623630630988) (lf 127555966140476) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3293523))) (node (node (node (lf 7305658333200028598407) (lf 1116982327450206224) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049810471) (lf 918834384642424872) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583932433) (lf 1004410481391730744) (lf 7583932433) (lf 7583932433)) (node (lf 66528305946681) (lf 1098979471933669432) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1187857) (lf 963872585778118714) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 918836583665713204) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765696388745191374874) (lf 127552744914956) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 974959)) (node (node (lf 101165808402568) (lf 8855220860888101011472) (lf 101165808402568) (lf 101165808402568)) (node (lf 516151) (lf 1116994970223018042) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 97867675353126) (lf 7852630117) (lf 7852630117)) (lf 3375401)) (node (node (lf 1564823) (lf 9150368772665060474908) (lf 1564823) (lf 1564823)) (node (lf 129206509478091) (lf 9298239994716249522262) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911055) (lf 13556711498) (lf 16040911055) (lf 16040911055)) (lf 3375457)))) (node (node (node (node (lf 155655) (lf 3482023) (lf 155655) (lf 155655)) (node (lf 417827) (lf 7600923335263932383260) (lf 417827) (lf 417827)) (node (lf 42336231399437) (lf 12819005460) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846315731) (lf 846767996659007526) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476770955) (lf 105564055535656) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 1080976068271767592) (lf 1466419) (lf 1466419)) (node (lf 64327403610195) (lf 1004423677276291154) (lf 64327403610195) (lf 64327403610195)) (node (lf 1153058410180968632) (lf 909834884116725828) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14161191059) (lf 117653516222499) (lf 14161191059) (lf 14161191059)) (node (lf 16711622839) (lf 113255335444532) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605853) (lf 909804096448970764) (lf 68725718605853) (lf 68725718605853)) (lf 8658067521)) (node (node (lf 51129237020685) (lf 7084387473004291375120) (lf 51129237020685) (lf 51129237020685)) (node (lf 614467) (lf 1135012667535818816) (lf 614467) (lf 614467)) (node (lf 9076870068535266164902) (lf 134151828045866) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506491))) (node (node (node (lf 1089541) (lf 3506557) (lf 1089541) (lf 1089541)) (node (lf 1035927981061849222) (lf 8855364982673246896156) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793849485) (lf 13154902084) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104933028083) (lf 8117414170323392626744) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 86321394720907) (lf 1080959579020197934) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325255864371) (lf 1117024657037197352) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045589) (lf 103363220307976) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846119099) (lf 1098999263142838360) (lf 16846119099) (lf 16846119099))) (node (node (lf 83418980840616371454885892) (lf 702640709391581200) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9224227824150620029098) (lf 1135039055815114804) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1135028616763637916) (lf 103364025614356) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3195139)) (node (node (lf 121506840682637) (lf 9150503874056812068880) (lf 121506840682637) (lf 121506840682637)) (node (lf 56630687948871) (lf 1135019264605585484) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449976939) (lf 115461069619256) (lf 7449976939) (lf 7449976939)) (lf 3211591))) (node (node (node (lf 4764803079) (lf 819744752043212816) (lf 4764803079) (lf 4764803079)) (node (lf 15772016811) (lf 95663149137960) (lf 15772016811) (lf 15772016811)) (node (lf 999912930287337614) (lf 860288695038050342) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712130791) (lf 9002920936257845018680) (lf 16712130791) (lf 16712130791))) (node (node (lf 3154255887) (lf 864791194952532022) (lf 3154255887) (lf 3154255887)) (node (lf 30239992635415) (lf 981880382318870574) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553951382) (lf 666609716570521612) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304224522429)) (node (node (lf 14429905047) (lf 927820693310341136) (lf 14429905047) (lf 14429905047)) (node (lf 106115557187741) (lf 8855401025763917086774) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990885) (lf 846758099712180244) (lf 1990885) (lf 1990885)) (lf 3490065)) (node (node (lf 188431) (lf 9298140877041540218896) (lf 188431) (lf 188431)) (node (lf 15637979273) (lf 9298239990318203011150) (lf 15637979273) (lf 15637979273)) (node (lf 13429788191944845590604) (lf 115461874925636) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3490133))) (node (node (node (lf 1188959098322862084) (lf 89620667072540) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11745452175) (lf 1080963973643681832) (lf 11745452175) (lf 11745452175)) (node (lf 63227623530515) (lf 1004418178778546244) (lf 63227623530515) (lf 63227623530515)) (node (lf 113643749955258445950812216) (lf 8117450201319434911804) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 2214731789) (lf 918839888039215168) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651925142) (lf 1135009369000722484) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439131) (lf 7231952416195958210572) (lf 121510733439131) (lf 121510733439131)) (lf 2105583)) (node (node (lf 1946378251) (lf 918813493921480720) (lf 1946378251) (lf 1946378251)) (node (lf 1564855) (lf 8855419042361449857082) (lf 1564855) (lf 1564855)) (node (lf 15638241477) (lf 108862791794726) (lf 15638241477) (lf 15638241477)) (lf 3309867)) (node (node (lf 8191210140627507527822) (lf 85767544537116) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129206375243915) (lf 12818907144) (lf 129206375243915) (lf 129206375243915)) (node (lf 1974385) (lf 14093582418) (lf 1974385) (lf 1974385)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 8855301932278463594524) (lf 1368103) (lf 1368103)) (node (lf 6241755205) (lf 1004423673115541524) (lf 6241755205) (lf 6241755205)) (node (lf 2007157) (lf 828755795830571050) (lf 2007157) (lf 2007157))) (node (node (lf 11476885643) (lf 119857706909736) (lf 11476885643) (lf 11476885643)) (node (lf 92487031301390908245950482) (lf 963883575726948392) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132995624981) (lf 14966161496) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615707) (lf 990899676335767620) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161240211) (lf 131952334995540) (lf 14161240211) (lf 14161240211)) (node (lf 33539064487979) (lf 1135020364117164084) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369933) (lf 990868890010189836) (lf 8389369933) (lf 8389369933)) (lf 1056881)) (node (node (lf 85837127663781805736280084) (lf 7527136352371890192400) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 9298140903429819285568) (lf 1663171) (lf 1663171)) (node (lf 13282160193960349040680) (lf 108863597101106) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3408193))) (node (node (node (lf 1409392645) (lf 3441023) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241161) (lf 1080949679992766492) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713499443340) (lf 14966931530) (lf 112713499443340) (lf 112713499443340)) (node (lf 138555110105330) (lf 7453367412465659838520) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 13758472331) (lf 102265520603188) (lf 13758472331) (lf 13758472331)) (node (lf 33538930286613) (lf 918829986595897390) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762974726248130400632852) (lf 9127526408) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329366109) (lf 1098999263142969436) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85771907383428) (lf 7526974222785304559632) (lf 85771907383428) (lf 85771907383428)) (node (lf 1548349) (lf 7600923349557583544374) (lf 1548349) (lf 1548349)) (node (lf 1827023) (lf 115458653700116) (lf 1827023) (lf 1827023)) (lf 3293443)) (node (node (lf 121508719730837) (lf 8855364976076177129488) (lf 121508719730837) (lf 121508719730837)) (node (lf 12027736546106338197510) (lf 9298140910026889052236) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943819) (lf 12348915768) (lf 16040943819) (lf 16040943819)) (lf 3162443))) (node (node (node (lf 10134560903) (lf 927831143100301328) (lf 10134560903) (lf 10134560903)) (node (lf 102816082649227) (lf 112155286732840) (lf 102816082649227) (lf 102816082649227)) (node (lf 647245) (lf 1004423674323501094) (lf 647245) (lf 647245)) (node (lf 16577880247) (lf 9002956965054864048184) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956871) (lf 981884785264377910) (lf 9731956871) (lf 9731956871)) (node (lf 93694038668630720082395158) (lf 9298276001523035996206) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 66526426882133) (lf 101164465455116) (lf 66526426882133) (lf 66526426882133)) (lf 9445872513900345000124)) (node (node (lf 10805747849) (lf 1080943082922639376) (lf 10805747849) (lf 10805747849)) (node (lf 139100906021021) (lf 864793388674187322) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892515) (lf 9002893894868871446548) (lf 1892515) (lf 1892515)) (lf 3375389)) (node (node (lf 1319055) (lf 837755296490520604) (lf 1319055) (lf 1319055)) (node (lf 127556637982856) (lf 1080983764853276756) (lf 127556637982856) (lf 127556637982856)) (node (lf 7449927727) (lf 13154222148) (lf 7449927727) (lf 7449927727)) (lf 3211609))) (node (node (node (lf 1188972292932182020) (lf 918823944650850332) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 16040452239) (lf 1080966172666970152) (lf 16040452239) (lf 16040452239)) (node (lf 102158438020455122562727954) (lf 1098986069003108415) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136905775554793) (lf 8117477222917199183932) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10805715085) (lf 981890282822516800) (lf 10805715085) (lf 10805715085)) (node (lf 35737953558581) (lf 963875879145439284) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029675210) (lf 828739303156154380) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2056431)) (node (node (lf 10537361555) (lf 981863889644191760) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705601592) (lf 8855355995265201438784) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274567) (lf 120957419880486) (lf 7047274567) (lf 7047274567)) (lf 3506479)) (node (node (lf 270365) (lf 1134992876326256668) (lf 270365) (lf 270365)) (node (lf 129207314768011) (lf 122604674023432) (lf 129207314768011) (lf 129207314768011)) (node (lf 17248952553) (lf 14764703832) (lf 17248952553) (lf 17248952553)) (lf 3342691)))) (node (node (node (node (lf 1138823) (lf 3506553) (lf 1138823) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 918820091528314908) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6241755149) (lf 12819185706) (lf 6241755149) (lf 6241755149)) (node (lf 68727597867061) (lf 9003001993354556440618) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1155085) (lf 95668450787374) (lf 1155085) (lf 1155085)) (node (lf 133603213598867) (lf 131948912214056) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133264076869) (lf 134155384815724) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980599027) (lf 9003002007648207601732) (lf 16980599027) (lf 16980599027))) (node (node (lf 29139004465157) (lf 1080981571400237142) (lf 29139004465157) (lf 29139004465157)) (node (lf 94905178124558541550600218) (lf 136347495596084) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718556701) (lf 8560280119092047478796) (lf 68725718556701) (lf 68725718556701)) (lf 17249050865)) (node (node (lf 86322065875085) (lf 8043645186436697161744) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953868503918561476612) (lf 927853679062138956) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16175145191) (lf 120958225186866) (lf 16175145191) (lf 16175145191)) (lf 3547567))) (node (node (node (lf 10000343173) (lf 102265520676922) (lf 10000343173) (lf 10000343173)) (node (lf 10920940896786378440712) (lf 9150548916650155622428) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1695823) (lf 1826904) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 882806689282687032) (lf 2023543) (lf 2023543))) (node (node (lf 112710479126669) (lf 117658683621428) (lf 112710479126669) (lf 112710479126669)) (node (lf 11363464596172608782356) (lf 8855274920576303972398) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 48934106587159) (lf 134149546344456) (lf 48934106587159) (lf 48934106587159)) (lf 114852675792889672121417788)) (node (node (lf 1237139) (lf 8855139796094808195088) (lf 1237139) (lf 1237139)) (node (lf 33539064504349) (lf 7600977392753112088630) (lf 33539064504349) (lf 33539064504349)) (node (lf 876645) (lf 9932996628) (lf 876645) (lf 876645)) (lf 3211529)) (node (node (lf 8117414157133615939732) (lf 981863889644453904) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13893165191) (lf 981897974504915022) (lf 13893165191) (lf 13893165191)) (node (lf 15772246187) (lf 111063291478076) (lf 15772246187) (lf 15772246187)) (lf 3342667))) (node (node (node (lf 13355835527) (lf 963877532305375248) (lf 13355835527) (lf 13355835527)) (node (lf 1548429) (lf 131948911951912) (lf 1548429) (lf 1548429)) (node (lf 647185) (lf 1004410480452206634) (lf 647185) (lf 647185)) (node (lf 9150697582724241866934) (lf 8560280143281303289912) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745222791) (lf 864793393975787578) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957927) (lf 100061195714612) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 111060070252556) (lf 1794139) (lf 1794139)) (lf 1056891)) (node (node (lf 828750302433935496) (lf 7527055287578597376016) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 16980091037) (lf 9150449853951027707962) (lf 16980091037) (lf 16980091037)) (node (lf 8929278100447367282850) (lf 990873288056700948) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359007)) (node (node (lf 1269903) (lf 1080949679992406044) (lf 1269903) (lf 1269903)) (node (lf 58829979639883) (lf 1135039055815114836) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194319) (lf 127556637229126) (lf 16175194319) (lf 16175194319)) (lf 3440987))) (node (node (node (lf 1187977) (lf 981874339434151964) (lf 1187977) (lf 1187977)) (node (lf 1581231) (lf 927847081589604392) (lf 1581231) (lf 1581231)) (node (lf 133605361344659) (lf 1004423676470984774) (lf 133605361344659) (lf 133605361344659)) (node (lf 141303956283577) (lf 9002956967253887303740) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5570207763) (lf 112155823800355) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023607) (lf 1135012667535654964) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956382669815962) (lf 9002839847275296391180) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2023647)) (node (node (lf 12550627475) (lf 6863008529720864587792) (lf 12550627475) (lf 12550627475)) (node (lf 12953559225) (lf 7896134310629814681664) (lf 12953559225) (lf 12953559225)) (node (lf 16577798375) (lf 97867943788586) (lf 16577798375) (lf 16577798375)) (lf 3506485)) (node (node (lf 1319069) (lf 7084387479601361141788) (lf 1319069) (lf 1319069)) (node (lf 8634058123378647646346) (lf 14966423564) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7852679219) (lf 127558113624156) (lf 7852679219) (lf 7852679219)) (lf 3309929))))) (node (node (node (node (node (lf 155653) (lf 3309933) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 9150422815860589019164) (lf 1335331) (lf 1335331)) (node (lf 5167996941) (lf 1004418175020449804) (lf 5167996941) (lf 5167996941)) (node (lf 16443662515) (lf 6567806593440074252326) (lf 16443662515) (lf 16443662515))) (node (node (lf 5033517067) (lf 10939170856) (lf 5033517067) (lf 5033517067)) (node (lf 1974417) (lf 927853678659469352) (lf 1974417) (lf 1974417)) (node (lf 8929206034056095482002) (lf 122609103372362) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153058410315284664) (lf 9003002003250161090620) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10134659219) (lf 1080977171206242382) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023593) (lf 1080976068271767604) (lf 66524816023593) (lf 66524816023593)) (node (lf 6241869853) (lf 8117450174931155845132) (lf 6241869853) (lf 6241869853)) (lf 8658067577)) (node (node (lf 8043618171440365453450) (lf 8855256889685120040976) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1597507) (lf 981890277923520576) (lf 1597507) (lf 1597507)) (node (lf 16577781959) (lf 11409227818) (lf 16577781959) (lf 16577781959)) (lf 3359035))) (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (node (lf 819750800901554310) (lf 9298077833243826683932) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59929625468941) (lf 14966784056) (lf 59929625468941) (lf 59929625468941)) (node (lf 112434676557187077582389332) (lf 7305757431078695960632) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9887797112474236461066) (lf 95668451049518) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 8929061901273685835922) (lf 1135024762163740712) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327403610133) (lf 91268592222216) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846315707) (lf 1098993765584666706) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182981046450943836164) (lf 1117024659922944112) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 138001260109995) (lf 1117012562409111604) (lf 138001260109995) (lf 138001260109995)) (node (lf 138553297944780) (lf 93468420816916) (lf 138553297944780) (lf 138553297944780)) (lf 1157563659344281792)) (node (node (lf 88521223348365) (lf 918813494458548240) (lf 88521223348365) (lf 88521223348365)) (node (lf 13758931077) (lf 981896874993287244) (lf 13758931077) (lf 13758931077)) (node (lf 16712081641) (lf 107764488110136) (lf 16712081641) (lf 16712081641)) (lf 3293509))) (node (node (node (lf 882786900221427845) (lf 79168327147536) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 10994736881380117200906) (lf 9298239962830412316700) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405532717199) (lf 1826924) (lf 131405532717199) (lf 131405532717199)) (node (lf 7986798647) (lf 8117477220718175928376) (lf 7986798647) (lf 7986798647))) (node (node (lf 13758603405) (lf 136352529055796) (lf 13758603405) (lf 13758603405)) (node (lf 11363716799950966136852) (lf 8855355985369596788782) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 135804116164807) (lf 8117414143935113560072) (lf 135804116164807) (lf 135804116164807)) (lf 139105067049149)) (node (node (lf 14429642899) (lf 837748699420753936) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311901) (lf 963870381587464246) (lf 68723839311901) (lf 68723839311901)) (node (lf 106994141370981130044981282) (lf 828743701202665492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293453)) (node (node (lf 270359) (lf 9150548910053085855760) (lf 270359) (lf 270359)) (node (lf 15637995717) (lf 9150548944137946316878) (lf 15637995717) (lf 15637995717)) (node (lf 13429788193594314408036) (lf 12617351228) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342675))) (node (node (node (lf 1122313) (lf 1134996725959720976) (lf 1122313) (lf 1122313)) (node (lf 11142328850567594852366) (lf 927841584031383592) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 925713) (lf 122607895248952) (lf 925713) (lf 925713)) (node (lf 66527500640313) (lf 7453367414664683094076) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1140973581) (lf 981886984287633466) (lf 1140973581) (lf 1140973581)) (node (lf 135801968418983) (lf 963872580610506804) (lf 135801968418983) (lf 135801968418983)) (node (lf 12765696388745191309338) (lf 9396125708) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 14093889000144529899582)) (node (node (lf 101165808386184) (lf 819734300642934800) (lf 101165808386184) (lf 101165808386184)) (node (lf 516143) (lf 1135009369000935482) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 101166210285606) (lf 7315693637) (lf 7315693637)) (lf 3424553)) (node (node (lf 1826967) (lf 837755296490618908) (lf 1826967) (lf 1826967)) (node (lf 113813212455051) (lf 9298276025712291807322) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040911023) (lf 127556905664586) (lf 16040911023) (lf 16040911023)) (lf 3408225)))) (node (node (node (node (lf 155659) (lf 3195253) (lf 155659) (lf 155659)) (node (lf 1368227) (lf 864776895999770652) (lf 1368227) (lf 1368227)) (node (lf 59929625469003) (lf 14966489108) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846315699) (lf 9002857875967457067046) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624254603) (lf 112161125400616) (lf 13624254603) (lf 13624254603)) (node (lf 32439284441139) (lf 1117004865827602472) (lf 32439284441139) (lf 32439284441139)) (node (lf 48933972369429) (lf 122609640243282) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056315) (lf 945863679793578052) (lf 2056315) (lf 2056315))) (node (node (lf 12013723795) (lf 117658683621460) (lf 12013723795) (lf 12013723795)) (node (lf 16711688377) (lf 963883575726948404) (lf 16711688377) (lf 16711688377)) (node (lf 6241820749) (lf 8117477196528920117260) (lf 6241820749) (lf 6241820749)) (lf 8658034801)) (node (node (lf 51131384569877) (lf 837748701165731856) (lf 51131384569877) (lf 51131384569877)) (node (lf 680003) (lf 8855401031261475225664) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 101167015591986) (lf 1908841) (lf 1908841)) (lf 3522875))) (node (node (node (lf 872488965) (lf 3539325) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 9298086840443081441308) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793800333) (lf 14966882372) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104933028069) (lf 8560136028093227171896) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731940491) (lf 1116988376039227438) (lf 9731940491) (lf 9731940491)) (node (lf 33538661834773) (lf 1135039055815114792) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327135043605) (lf 107761266884616) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298289549712696230074) (lf 127550597431384) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182981059645553156100) (lf 702640710196887568) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 9224227824150620029082) (lf 1135043453861691444) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138553297830044) (lf 107762072190996) (lf 138553297830044) (lf 138553297830044)) (lf 3219847)) (node (node (lf 121508719763613) (lf 927820693713305616) (lf 121508719763613) (lf 121508719763613)) (node (lf 47834057990151) (lf 8855401037858544992332) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742795) (lf 12348751928) (lf 7315742795) (lf 7315742795)) (lf 3227975))) (node (node (node (lf 2617368583) (lf 837759150552727568) (lf 2617368583) (lf 2617368583)) (node (lf 12550758539) (lf 100059182432296) (lf 12550758539) (lf 12550758539)) (node (lf 1071978770998050958) (lf 1004413778718703654) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712130775) (lf 945857082723811384) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301739535) (lf 918834390481076278) (lf 5301739535) (lf 5301739535)) (node (lf 65424633258023) (lf 1080959575597416494) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553853078) (lf 9002677717688710758412) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 139104664395965)) (node (node (lf 10134659209) (lf 79170474672144) (lf 10134659209) (lf 10134659209)) (node (lf 139101174472891) (lf 9150666024534118629430) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876131) (lf 7748515297854340235284) (lf 1876131) (lf 1876131)) (lf 3277077)) (node (node (lf 10551816850932691550222) (lf 9150666003643397701648) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 15570878660) (lf 981902372551442516) (lf 15570878660) (lf 15570878660)) (node (lf 13429788193594314358860) (lf 13154058308) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3408215))) (node (node (node (lf 9740061023700435124228) (lf 819744752848519196) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16040452267) (lf 1116992771199516712) (lf 16040452267) (lf 16040452267)) (node (lf 63228026216531) (lf 122608700555332) (lf 63228026216531) (lf 63228026216531)) (node (lf 113643491687329514818043960) (lf 9002893916859104002108) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10035172900632860393480) (lf 927847087293972544) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653869361651826838) (lf 918839882200645684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139083) (lf 7305739392490930634764) (lf 138003542139083) (lf 138003542139083)) (lf 2105567)) (node (node (lf 3959660571) (lf 927820693310439440) (lf 3959660571) (lf 3959660571)) (node (lf 1564847) (lf 9298276008120105762874) (lf 1564847) (lf 1564847)) (node (lf 16443547845) (lf 111061815083046) (lf 16443547845) (lf 16443547845)) (lf 3326251)) (node (node (lf 1318945) (lf 963856087936040988) (lf 1318945) (lf 1318945)) (node (lf 129207314800843) (lf 14966390792) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211053) (lf 120960372670546) (lf 7584211053) (lf 7584211053)) (lf 3162467)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 9150449837458353291292) (lf 30239724216359) (lf 30239724216359)) (node (lf 7315497029) (lf 1099000914557960212) (lf 7315497029) (lf 7315497029)) (node (lf 68727597867123) (lf 9002839863767970807850) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13624369291) (lf 131952334995496) (lf 13624369291) (lf 13624369291)) (node (lf 102816619585683) (lf 1080977167783411752) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135158341) (lf 134155384815704) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615675) (lf 107759388000324) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161436819) (lf 131954482479188) (lf 14161436819) (lf 14161436819)) (node (lf 32439015923739) (lf 117653516222516) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241755165) (lf 1044912086343942156) (lf 6241755165) (lf 6241755165)) (lf 8657969217)) (node (node (lf 85837127663781805736280076) (lf 7600923328666862616592) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 9150666030031676768320) (lf 1728707) (lf 1728707)) (node (lf 13282196222757368004648) (lf 111062620389426) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3440961))) (node (node (node (lf 4630618117) (lf 3473791) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999369) (lf 1116978477548601372) (lf 57728185999369) (lf 57728185999369)) (node (lf 120960038027404) (lf 14094426194) (lf 120960038027404) (lf 120960038027404)) (node (lf 136355885498596) (lf 7748515317645549535288) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 86321394720901) (lf 105564055535668) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325524332597) (lf 1080959575597154350) (lf 64325524332597) (lf 64325524332597)) (node (lf 102762974726248130400518164) (lf 120955406614536) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727329366077) (lf 1099005860212736104) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1237015) (lf 7600761199080276983824) (lf 1237015) (lf 1237015)) (node (lf 35738222026805) (lf 864791189650931766) (lf 35738222026805) (lf 35738222026805)) (node (lf 761945) (lf 9932832788) (lf 761945) (lf 761945)) (lf 3318163)) (node (node (lf 121508719730829) (lf 9150512881256066826256) (lf 121508719730829) (lf 121508719730829)) (node (lf 12027736550504384708614) (lf 9150666036628746534988) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943787) (lf 134152767569976) (lf 16040943787) (lf 16040943787)) (lf 3195211))) (node (node (node (lf 11208302727) (lf 89619862028304) (lf 11208302727) (lf 11208302727)) (node (lf 8633913991695749628042) (lf 113254932578344) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583948877) (lf 1044957720237375526) (lf 7583948877) (lf 7583948877)) (node (lf 16577781975) (lf 990893079266000952) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892722831) (lf 1080963977066709046) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407855654) (lf 837769590141796404) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120901719) (lf 103363488743436) (lf 8120901719) (lf 8120901719)) (lf 1153060609606779068)) (node (node (lf 12416458901) (lf 1116971880478474256) (lf 12416458901) (lf 12416458901)) (node (lf 12953559197) (lf 7896071256936496496698) (lf 12953559197) (lf 12953559197)) (node (lf 1990891) (lf 945837291514511380) (lf 1990891) (lf 1990891)) (lf 3391773)) (node (node (lf 1564833) (lf 864776894657396764) (lf 1564833) (lf 1564833)) (node (lf 15570878600) (lf 1117012562409111636) (lf 15570878600) (lf 15570878600)) (node (lf 7449731119) (lf 134153572876356) (lf 7449731119) (lf 7449731119)) (lf 3277145))) (node (node (node (lf 9731907719) (lf 927831143905607708) (lf 9731907719) (lf 9731907719)) (node (lf 96218744414351) (lf 1116994970222805032) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605361377491) (lf 1099000917779185732) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775554745) (lf 909830486070214716) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 720655664502898824) (lf 1080969474624847936) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772813353) (lf 981890277923356724) (lf 31339772813353) (lf 31339772813353)) (node (lf 8191345281055680184474) (lf 8117396131735627300876) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2056415)) (node (node (lf 10537361547) (lf 1080943082922737680) (lf 10537361547) (lf 10537361547)) (node (lf 96718788228421268288241696) (lf 9150503900445091135552) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274535) (lf 127554489745446) (lf 7047274535) (lf 7047274535)) (lf 3162419)) (node (node (lf 4362346513) (lf 6863008536317934354460) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478226456770) (lf 990896930509520904) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 140753663541480) (lf 15570108504) (lf 140753663541480) (lf 140753663541480)) (lf 3178857)))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 7896125283639350624284) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7315496973) (lf 14966669354) (lf 7315496973) (lf 7315496973)) (node (lf 66528306044981) (lf 6936804531906789441586) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 15944059559947) (lf 819750800632234030) (lf 15944059559947) (lf 15944059559947)) (node (lf 837769598262853778) (lf 136347495596072) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327672078421) (lf 76974940848136) (lf 64327672078421) (lf 64327672078421)) (node (lf 16980599019) (lf 1098986069003436100) (lf 16980599019) (lf 16980599019))) (node (node (lf 46731190509573) (lf 1117010366271782998) (lf 46731190509573) (lf 46731190509573)) (node (lf 103916399648923) (lf 138546787287092) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053766861) (lf 990868891083964428) (lf 139103053766861) (lf 139103053766861)) (lf 17249050817)) (node (node (lf 103914386186389) (lf 8855301925681393827856) (lf 103914386186389) (lf 103914386186389)) (node (lf 11953940561512599404548) (lf 7896134317226884448332) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16712016103) (lf 127555295051826) (lf 16712016103) (lf 16712016103)) (lf 3178821))) (node (node (node (lf 13221568645) (lf 112161125400643) (lf 13221568645) (lf 13221568645)) (node (lf 1333122668064743432) (lf 8855419025868775440412) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 5302214727) (lf 14765514844) (lf 5302214727) (lf 5302214727)) (node (lf 8121147507) (lf 9002893914660080746552) (lf 8121147507) (lf 8121147507))) (node (node (lf 13758505101) (lf 131948911951907) (lf 13758505101) (lf 13758505101)) (node (lf 11363716799950966136882) (lf 9150422825756193669166) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12618104419557713788998) (lf 9002758780282980319240) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 114852565098911132447113276)) (node (node (lf 1237127) (lf 9297861653864642740240) (lf 1237127) (lf 1237127)) (node (lf 68723570860085) (lf 918834385179476022) (lf 68723570860085) (lf 68723570860085)) (node (lf 876647) (lf 134150351650836) (lf 876647) (lf 876647)) (lf 3260681)) (node (node (lf 8117414157133615939724) (lf 1080943082922999824) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15503909063) (lf 1080977167783460942) (lf 15503909063) (lf 15503909063)) (node (lf 1126030764498567338) (lf 115461338054716) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3490127))) (node (node (node (lf 11208417415) (lf 981874338628845584) (lf 11208417415) (lf 11208417415)) (node (lf 12617859212) (lf 136347495333928) (lf 12617859212) (lf 12617859212)) (node (lf 7583948817) (lf 122606955724842) (lf 7583948817) (lf 7583948817)) (node (lf 2039929) (lf 990893080339775544) (lf 2039929) (lf 2039929))) (node (node (lf 13892706439) (lf 918836589504331834) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957911) (lf 1080963973643681844) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398278219) (lf 115458116829196) (lf 51133398278219) (lf 51133398278219)) (lf 1056887)) (node (node (lf 87970997764232) (lf 7600842263873569800208) (lf 87970997764232) (lf 87970997764232)) (node (lf 1135012671898730652) (lf 9298023806540972556346) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315726437) (lf 1098959680724205588) (lf 7315726437) (lf 7315726437)) (lf 3440927)) (node (node (lf 1564827) (lf 1116978477548240924) (lf 1564827) (lf 1564827)) (node (lf 99740291179273090748661770) (lf 1135043453861691476) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194287) (lf 13288439878) (lf 16175194287) (lf 16175194287)) (lf 3490139))) (node (node (node (lf 1138699) (lf 1080953531236483100) (lf 1138699) (lf 1138699)) (node (lf 1433745) (lf 105558753935400) (lf 1433745) (lf 1433745)) (node (lf 1089990970954113218) (lf 1099000917913403462) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905641238713) (lf 990895278289256508) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3422740499) (lf 112161125466188) (lf 3422740499) (lf 3422740499)) (node (lf 66524279136297) (lf 927853678659469364) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810525) (lf 846753701665669132) (lf 1810525) (lf 1810525)) (lf 2023615)) (node (node (lf 14698111123) (lf 7084369458605781860368) (lf 14698111123) (lf 14698111123)) (node (lf 12953559201) (lf 8855365002464456196160) (lf 12953559201) (lf 12953559201)) (node (lf 15638257863) (lf 101166478721066) (lf 15638257863) (lf 15638257863)) (lf 3359031)) (node (node (lf 10805813393) (lf 7527109337371195686940) (lf 10805813393) (lf 10805813393)) (node (lf 8634058124478159274122) (lf 1004393985764278284) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 134155183489116) (lf 7718199347) (lf 7718199347)) (lf 3178861))))) (node (node (node (node (node (lf 548869) (lf 3342701) (lf 548869) (lf 548869)) (node (lf 319523) (lf 9297996768450533867548) (lf 319523) (lf 319523)) (node (lf 51132458688581) (lf 122604942458892) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577880275) (lf 9002812839971183280166) (lf 16577880275) (lf 16577880275))) (node (node (lf 9597722763) (lf 100066497314856) (lf 9597722763) (lf 9597722763)) (node (lf 16174817425) (lf 112155823800360) (lf 16174817425) (lf 16174817425)) (node (lf 51133264076883) (lf 1099000918181838922) (lf 51133264076883) (lf 51133264076883)) (node (lf 1121531563521933496) (lf 9003056046445689634876) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10403094675) (lf 1117005968225271886) (lf 10403094675) (lf 10403094675)) (node (lf 12953526455) (lf 1117004865827602484) (lf 12953526455) (lf 12953526455)) (node (lf 68725718605909) (lf 882782500026875916) (lf 68725718605909) (lf 68725718605909)) (lf 8658067569)) (node (node (lf 1286173) (lf 9150404794865009737744) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 1080969471202066496) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 127554758180906) (lf 16577781927) (lf 16577781927)) (lf 3440955))) (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652258) (lf 927827290783072284) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 121509793849541) (lf 12819333180) (lf 121509793849541) (lf 121509793849541)) (node (lf 112434528969722038816768052) (lf 7748479288848530505784) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9887797112474035109892) (lf 963865988708352046) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 33538930286643) (lf 1080983764853276712) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327672045637) (lf 97865662087176) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846250203) (lf 9003002015344788996178) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182981059645553156114) (lf 1135039058432458864) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 138001260109979) (lf 1135026961187029044) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510666272924) (lf 97866467393556) (lf 121510666272924) (lf 121510666272924)) (lf 3162371)) (node (node (lf 103914654638229) (lf 7896125277042280857616) (lf 103914654638229) (lf 103914654638229)) (node (lf 1026932878448541828) (lf 1080976068271833164) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1117024664621465828) (lf 108863999754296) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3342661))) (node (node (node (lf 1105927) (lf 89619861766160) (lf 1105927) (lf 1105927)) (node (lf 12550791339) (lf 9298275991627431346204) (lf 12550791339) (lf 12550791339)) (node (lf 131405532684431) (lf 16376127604) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986667575) (lf 8560199078488010473528) (lf 7986667575) (lf 7986667575))) (node (node (lf 7526974222789667537028) (lf 138549404860468) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1499191) (lf 927837186387722286) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951430) (lf 9002956938666584981512) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141304224719069)) (node (node (lf 12282159239) (lf 864770297587630096) (lf 12282159239) (lf 12282159239)) (node (lf 68723570810909) (lf 1080963973643927606) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892581) (lf 9002839851673342902292) (lf 1892581) (lf 1892581)) (lf 3326221)) (node (node (lf 221207) (lf 8855419019271705673744) (lf 221207) (lf 221207)) (node (lf 13356277897) (lf 8855419053356566134862) (lf 13356277897) (lf 13356277897)) (node (lf 13429734148749317144652) (lf 134153036005436) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3391829))) (node (node (node (lf 22541129293831) (lf 89620666974236) (lf 22541129293831) (lf 22541129293831)) (node (lf 11142328850567594819598) (lf 100061195714600) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1728595) (lf 1004411581708681284) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445950943320) (lf 7748515319844572790844) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 18143082815497) (lf 1080966176089964602) (lf 18143082815497) (lf 18143082815497)) (node (lf 7010591510958326464662) (lf 1080966172666970164) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439179) (lf 134149814779916) (lf 121510733439179) (lf 121510733439179)) (lf 2105595)) (node (node (lf 1269787) (lf 837748699420852240) (lf 1269787) (lf 1269787)) (node (lf 1581247) (lf 8043744288718243676218) (lf 1581247) (lf 1581247)) (node (lf 7852564549) (lf 103365233573926) (lf 7852564549) (lf 7852564549)) (lf 3162411)) (node (node (lf 1564815) (lf 864776894657495068) (lf 1564815) (lf 1564815)) (node (lf 129207314784459) (lf 9298276037806919712880) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040714415) (lf 13556875338) (lf 16040714415) (lf 16040714415)) (lf 3440993)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277173) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 7896071240443822080028) (lf 1400995) (lf 1400995)) (node (lf 51132458688525) (lf 1004410478975811604) (lf 51132458688525) (lf 51132458688525)) (node (lf 16309182643) (lf 9003001991155533185062) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476787339) (lf 113260637044776) (lf 11476787339) (lf 11476787339)) (node (lf 30240126951443) (lf 1135019264605519912) (lf 30240126951443) (lf 30240126951443)) (node (lf 51132995625029) (lf 1099000918718709842) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615731) (lf 8117513256112264724548) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161207443) (lf 117660831105108) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 1080977167783411764) (lf 136352328261814) (lf 136352328261814)) (node (lf 8389369941) (lf 909804097791148044) (lf 8389369941) (lf 8389369941)) (lf 1056889)) (node (node (lf 51131384569869) (lf 8043618164838932889616) (lf 51131384569869) (lf 51131384569869)) (node (lf 1614019) (lf 9150548936441364922432) (lf 1614019) (lf 1614019)) (node (lf 66528037642281) (lf 103366038880306) (lf 66528037642281) (lf 66528037642281)) (lf 3350935))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174537) (lf 963856087936303132) (lf 31338833174537) (lf 31338833174537)) (node (lf 120960038027460) (lf 14966898758) (lf 120960038027460) (lf 120960038027460)) (node (lf 1135043461982863588) (lf 846777892263657528) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10537246859) (lf 1135002774548742190) (lf 10537246859) (lf 10537246859)) (node (lf 64325524299827) (lf 1135043453861691432) (lf 64325524299827) (lf 64325524299827)) (node (lf 102762974726248130400632900) (lf 108860778528776) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2072701) (lf 134148204101720) (lf 2072701) (lf 2072701))) (node (node (lf 10537312403) (lf 6862891436130552741904) (lf 10537312403) (lf 10537312403)) (node (lf 9224227824150619963546) (lf 8855274924974350483510) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827035) (lf 108861583835156) (lf 1827035) (lf 1827035)) (lf 3227907)) (node (node (lf 103914386137229) (lf 7896134284241535614992) (lf 103914386137229) (lf 103914386137229)) (node (lf 12027736550504854511682) (lf 9150548943038434689100) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315742763) (lf 120958627840056) (lf 7315742763) (lf 7315742763)) (lf 3260743))) (node (node (node (lf 4765048839) (lf 864780748316999696) (lf 4765048839) (lf 4765048839)) (node (lf 15772115115) (lf 102258474123304) (lf 15772115115) (lf 15772115115)) (node (lf 1071978770998018190) (lf 1004418176765280294) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712130743) (lf 8117513249515194957880) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301985295) (lf 927841589735833654) (lf 5301985295) (lf 5301985295)) (node (lf 65424633258007) (lf 1116988373153251374) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798001593970114710) (lf 91268860657676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153060609606975708)) (node (node (lf 12416376981) (lf 963849490866176016) (lf 12416376981) (lf 12416376981)) (node (lf 12685107357) (lf 7527136375461634375738) (lf 12685107357) (lf 12685107357)) (node (lf 1925351) (lf 882786896731209748) (lf 1925351) (lf 1925351)) (lf 3293461)) (node (node (lf 1319067) (lf 9298239956233342550032) (lf 1319067) (lf 1319067)) (node (lf 13289160840) (lf 1080981565829988436) (lf 13289160840) (lf 13289160840)) (node (lf 1957999) (lf 120959433146436) (lf 1957999) (lf 1957999)) (lf 3424599))) (node (node (node (lf 1188972292462395396) (lf 837759151358033948) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11745419407) (lf 864793387331960872) (lf 11745419407) (lf 11745419407)) (node (lf 50033618214931) (lf 1004423676336767044) (lf 50033618214931) (lf 50033618214931)) (node (lf 113643749955258445145505848) (lf 8117459208518689669180) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 9731956877) (lf 105564055699520) (lf 9731956877) (lf 9731956877)) (node (lf 9076653868811560468630) (lf 927847081589604404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733373595) (lf 7453313345080875483148) (lf 121510733373595) (lf 121510733373595)) (lf 2105535)) (node (node (lf 6107144219) (lf 79170474770448) (lf 6107144219) (lf 6107144219)) (node (lf 1581121) (lf 7600977398250670227520) (lf 1581121) (lf 1581121)) (node (lf 134155989721284) (lf 115459861659686) (lf 134155989721284) (lf 134155989721284)) (lf 3359023)) (node (node (lf 2214830097) (lf 1080949679992504348) (lf 2214830097) (lf 2214830097)) (node (lf 120410416439435) (lf 1004413776705437704) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584194665) (lf 127557442535506) (lf 7584194665) (lf 7584194665)) (lf 3228003)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 25841275035655) (lf 9298023790048298139676) (lf 25841275035655) (lf 25841275035655)) (node (lf 5167947789) (lf 12819152934) (lf 5167947789) (lf 5167947789)) (node (lf 68727597867109) (lf 8117414162626811232298) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13624500363) (lf 136350381572136) (lf 13624500363) (lf 13624500363)) (node (lf 133603213631667) (lf 1117005965339246632) (lf 133603213631667) (lf 133603213631667)) (node (lf 46734814781461) (lf 122610311331932) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255266907) (lf 1098986069003272260) (lf 8255266907) (lf 8255266907))) (node (node (lf 7748434236364146507923) (lf 136350381572180) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 67623924949035) (lf 119852807913524) (lf 67623924949035) (lf 67623924949035)) (node (lf 8389369885) (lf 76973062422540) (lf 8389369885) (lf 8389369885)) (lf 1056833)) (node (node (lf 85837127663780156267462668) (lf 864770298930003984) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1613893) (lf 9298239982621621616704) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860028456) (lf 115460666966066) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3506497))) (node (node (node (lf 4630683653) (lf 3506559) (lf 4630683653) (lf 4630683653)) (node (lf 1333096278779019272) (lf 1134992876326518812) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 990904631520952460) (lf 14966997074) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 138554908754148) (lf 882806687940509752) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9731940485) (lf 112161125400628) (lf 9731940485) (lf 9731940485)) (node (lf 64325255864341) (lf 1116988373152989230) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 127552476479496) (lf 1761367) (lf 1761367)) (lf 114852675792889672658419804)) (node (node (lf 3691175955) (lf 702640712344371216) (lf 3691175955) (lf 3691175955)) (node (lf 35738222026781) (lf 8855301946572114755638) (lf 35738222026781) (lf 35738222026781)) (node (lf 1056857) (lf 120956211920916) (lf 1056857) (lf 1056857)) (lf 3326211)) (node (node (lf 6936696433977169445004) (lf 9298086833846011674640) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14430101703) (lf 9298276018015710412876) (lf 14430101703) (lf 14430101703)) (node (lf 16846250187) (lf 107764756545596) (lf 16846250187) (lf 16846250187)) (lf 3244363))) (node (node (node (lf 13355786375) (lf 107212048072720) (lf 13355786375) (lf 13355786375)) (node (lf 1548459) (lf 5637570600) (lf 1548459) (lf 1548459)) (node (lf 5302231057) (lf 122606687453222) (lf 5302231057) (lf 5302231057)) (node (lf 16577781943) (lf 101162318233656) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222795) (lf 1116992774085738550) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 864791188308672564) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901717) (lf 107761535320076) (lf 8120901717) (lf 8120901717)) (lf 1139548161054572732)) (node (node (lf 12416360585) (lf 1134986279256391696) (lf 12416360585) (lf 12416360585)) (node (lf 16980123837) (lf 8043645209526441345082) (lf 16980123837) (lf 16980123837)) (node (lf 1990851) (lf 8117513229723985657876) (lf 1990851) (lf 1990851)) (lf 3490077)) (node (node (lf 1826977) (lf 918820090991149084) (lf 1826977) (lf 1826977)) (node (lf 15570862216) (lf 1135026961187029076) (lf 15570862216) (lf 15570862216)) (node (lf 16175194347) (lf 111063962566726) (lf 16175194347) (lf 16175194347)) (lf 3359067))) (node (node (node (lf 1122439) (lf 89620667334684) (lf 1122439) (lf 1122439)) (node (lf 131403384938639) (lf 1135009369000722472) (lf 131403384938639) (lf 131403384938639)) (node (lf 120410953375891) (lf 1004418178912763974) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905775456441) (lf 945859281747066940) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1204243) (lf 1116998271643877440) (lf 1204243) (lf 1204243)) (node (lf 66524279136309) (lf 1080969471201902644) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675162) (lf 8560117989505461846028) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056383)) (node (node (lf 12550643867) (lf 1116971880478572560) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705601568) (lf 9298077853035035983936) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6912794663) (lf 11140956198) (lf 6912794663) (lf 6912794663)) (lf 3375413)) (node (node (lf 270353) (lf 819740899725983772) (lf 270353) (lf 270353)) (node (lf 8043708269824413548682) (lf 1004423672310235144) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1990771) (lf 884824) (lf 1990771) (lf 1990771)) (lf 3211625)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 8043699236229295472668) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59929625468997) (lf 12819251250) (lf 59929625468997) (lf 59929625468997)) (node (lf 66528305913909) (lf 9002839868166017318962) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 15944059559941) (lf 837765199141748782) (lf 15944059559941) (lf 15944059559941)) (node (lf 1089973376620322978) (lf 138546787287080) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133264076821) (lf 6789032397843495747592) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980599003) (lf 111057922883658) (lf 16980599003) (lf 16980599003))) (node (node (lf 46732801187861) (lf 1117010368419266646) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001394393267) (lf 1080981565829988404) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733389981) (lf 9003001976861882023948) (lf 121510733389981) (lf 121510733389981)) (lf 17249018097)) (node (node (lf 121506572230805) (lf 9150449830861283524624) (lf 121506572230805) (lf 121506572230805)) (node (lf 11953940565910645915652) (lf 8855365009061525962828) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136905372803301) (lf 11946262578) (lf 136905372803301) (lf 136905372803301)) (lf 3195205))) (node (node (node (lf 10000375941) (lf 734172510832263184) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 9150566931048665137180) (lf 1400875) (lf 1400875)) (node (lf 12322920480632667160590) (lf 14967079004) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8121147495) (lf 8117459206319666413624) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537246853) (lf 131952334995508) (lf 10537246853) (lf 10537246853)) (node (lf 93091568025198314593337364) (lf 864786791604420654) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12617969311018801217558) (lf 7231952413996934955016) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 114852675792886373586534460)) (node (node (lf 1499287) (lf 783705503087001616) (lf 1499287) (lf 1499287)) (node (lf 68723570860061) (lf 8855355989767643299894) (lf 68723570860061) (lf 68723570860061)) (node (lf 942183) (lf 8117315071340380995604) (lf 942183) (lf 942183)) (lf 3293449)) (node (node (lf 8117414155484147122316) (lf 1116971880478834704) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14430036103) (lf 1117005965339295822) (lf 14430036103) (lf 14430036103)) (node (lf 68727060930667) (lf 12617187388) (lf 68727060930667) (lf 68727060930667)) (lf 3162451))) (node (node (node (lf 13355901063) (lf 981891930814890000) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 138546787024936) (lf 1433647) (lf 1433647)) (node (lf 925773) (lf 1004410480989077554) (lf 925773) (lf 925773)) (node (lf 66528306077785) (lf 9003002001051137835064) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13892968591) (lf 927843788759089210) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669491) (lf 1116992771199516724) (lf 135802102669491) (lf 135802102669491)) (node (lf 12765696388745191374922) (lf 9395961868) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 1007735)) (node (node (lf 101165808402580) (lf 783705505637187600) (lf 101165808402580) (lf 101165808402580)) (node (lf 532543) (lf 981886979388637242) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 9003001981259928535060) (lf 7852597349) (lf 7852597349)) (lf 3490079)) (node (node (lf 1826971) (lf 1134992876326158364) (lf 1826971) (lf 1826971)) (node (lf 99740291233316286277107722) (lf 9298140915524447191126) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943823) (lf 134153707094086) (lf 16040943823) (lf 16040943823)) (lf 3539291))) (node (node (node (lf 1812045835) (lf 1116982328255512604) (lf 1812045835) (lf 1812045835)) (node (lf 1974447) (lf 1080969471201902632) (lf 1974447) (lf 1974447)) (node (lf 981902380672499858) (lf 1004418179181199434) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 141303956185273) (lf 1044938474623008828) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5570224147) (lf 981896879892283468) (lf 5570224147) (lf 5570224147)) (node (lf 35737953542185) (lf 112155823800372) (lf 35737953542185) (lf 35737953542185)) (node (lf 6241869909) (lf 8117414146134136815628) (lf 6241869909) (lf 6241869909)) (lf 1958111)) (node (node (lf 12550627467) (lf 7527091316375616405520) (lf 12550627467) (lf 12550627467)) (node (lf 12953526433) (lf 9150512907644345892928) (lf 12953526433) (lf 12953526433)) (node (lf 15638257831) (lf 103365502009386) (lf 15638257831) (lf 15638257831)) (lf 3424567)) (node (node (lf 12953329821) (lf 837755298235498524) (lf 12953329821) (lf 12953329821)) (node (lf 1679437) (lf 1004410478438940684) (lf 1679437) (lf 1679437)) (node (lf 16577896691) (lf 15570141288) (lf 16577896691) (lf 16577896691)) (lf 3195245))))))
set_option maxRecDepth 524288 in
private def p33788 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35566aa8499092a353a6aacd55095a3a32240c3950901404e2888fe8a02305047f6500f83e20cdc806c16d0325402e387900908d21f5c3ec8831104e1f8c3e68f95038a13023acc79b0eb13fa60fc8fe8a01305c434c900788d2138a802c6a10655400e2ec85d70ab540061b5813f05cd3ffe0b980289ffb1f9c40bc819102d3fee0f985110a713fe62bf85a69fef354c74b848d1d213fd637486f10d9d3fce1c3803702523e6c1cf44818c1e12027f8c175015e06da7f7c71b0da13fb62988655077a13327f5c5311db23f5432a84cc890304542404fe98e2e14e47a583769fcf05bc23484e09fcb0e4c2dd855a9e2f010478b432d86d20cb27f1c1cf03b2056a7f0c48308fa0514266476d8f1e1db21d3c427074d3f7e0fd81d903753f7608584829fb73f447ea4fd9891a30ea7ebcfd7091e121c6e64fd79bd6126c6e54fd580aa08aa7e9c52f0a6211f27e8c5870b061c0a7e7c24706550a4e10582929f9b07ec0ad4fc9872a042c2404e799f9239e27e5c6a1065939e673c848d1cf93f2624f8493031a39da79ec71b1e793f1e38e83828ff70e54240473f8ff61f8439f4fc58402058a7e1c13f05d93f06106857f044d3efe0658266865f0da41974fbd86d21a841974d0f82ee06f2686c7050c361ae2680c5e50bc2156a20fc4b909b10e6e1c3839a881b08240408244880f107c2038d0508123472203c41f081a101c683440d881a107e6878d0d083e3402744c417080a3a227ddceff0e853ee637886e70d113ede38386b89f6b05042654fb386d2180430283309de70e2c2d88ef31f513ec6207840b1d313ebe01a8fa69f5b073c0ec815c9f570da4300860506553ea6104808504893e9e2b283a09f4b108c2b285af070e08240408035048a1d9c1d047a58fc21e927d1c1cf03b2058a3a7c7e10e9d3e862a8854b0d36169c7cfc5f30be21c0a7cec6cd0c653e6e3d387518f1e1d4276cc5891db13e6608f81929f2f1bdc379822304f13e5626b85389f271c7436a4f918e160dd236cc0c5017202bc36c805900513e3e1c384150aca0e727c6c0811e653e2e7b087190e053e261c885330a620f0a7c3c6770cfe1c0a7c2c4a502513e0e04282428eeb207c3ba4f8184023dfe06a80f49efb36941178d6882cb374c2b18dd482c305840e881649ef7045424242d786c60b5a345c68b0f3d3d161af8f449ef300c41ce4f778722016c06f83c29eeb0b6c76c4f7380523b7c14c82ea9ee302341fb4f6f82f205d41fb4f6d88ca11644d14f6b86be1c4c7a48f531ed31e443b7c8310edd3d9e0ea81e701e93d963f28755904e1d527b1c14102c53d8634e869b0ab53d7e2d985e8845308341144f5d811a0fe276cc20d1db13d6e2db83f907ea008c351855a9eb315a433e85a69eaf1a7c29086d49eab05bc2724f538ba20854133444d8a66037c2264f51811a0fea7a7c5211e9b0d6c36b4f4b8f2e1fa63f587e89e930d8c17c8f449e8f0d5c3684f4583f20de27a1c13f04060c1c0b14f418d3205c418c4f3f86d21aa479ec5d70e053cee29783690d561c0a79cc60f022a0a820e0c5ff0ab6192c31a41bf837e073c0e04f2d8a8a3cb42e5473b8aee013c1da468b90421cea343c68b0dd21a1a79bc71b0d9d3cd635984250b953cce016841d1e6303a40514f2f8e521e72796c7fd103e1fb2795c5ad0b8d3ca62d785c69e4f07ec0af4f25873a172c791c7a11003204c4004f1f8d6a18a23b3cf1f0ecd3c8632c814b05d51ece3d98f1f903e1e7278ec153029a07aa78dc567006e12b41d04f198aae152c78bc42d074d3c5630686ab05453c4e32c814b09953c460f981cd0a721d6c41887e28e9b20243a64f0f8f66207c3a14f0d8ce619e43814f0b8d3e13da003c403000d3bde1c98ef68b9b15fc170805d045517262e6853b0b913c260aa8f07829e07aa782c5ad081a172a77bc5bb012e0fe2082c107020a07aa226c5e708993af629985e708a11b660cd81a5015e07ac0828ebc8daf1b5c37386d89d7b083406380290336069475e4ed384223b4a003c00700063bda781c53308993bae77587669e03207c3d947a9871e0e9a394c7290f513ba61c78ee89b0716bc2d68d829dff207c3b34efd804204ca77dc7ab0f693bd62d78ef48f8305040f547318e621f0277cc00700021fde2b983b28e5b1cb43fb47ab8e5a1eaa77bc5ad07b93bd63fe85ca9de70f74778c7350ed53bbe2e58eed8f663bae40f87fc9dd315b41d347b9821204ca39ac7350f713b9e386866a8ec3207c3b0476990261da2772c5750b293b8e08581329dc305140a480289dbf051c0a180289dbb04f409d80289db71a7c0bc84f69db301841154b398a5e0f84226437786be0dda536c08f04d6095231cc109054118ce31c854b0c652986530830105e60bfc5364a6194c22ce417a8a8094c30bdc1818a609daf26fc26a89b89dab3b54243849b1c693b5671b848f1c993b4e084860505413b460e881d903793b3e0fd813f02c53b360ba817907f53b1e37786ed033e06a40f54ec583a6076c0de4ec39d863b147638dc69d971bbc373824d065d3b0e76182b5054e3682764c6ef0dce05dc1964ec78556363a762cda31d8736d41578d8c9d8338b42f78e2e9d7f016475ec05d03d53ade0208eb69d7700fc0994d578912126c6ab4eb99d723aec0168cc89d77328475cc02f0066327275bc429074d) (ReplayFast.packedGroup 6 0xccc230845312ee2c4414385db01aa113c57c83b71fee3fa27e1cb2d1f864194844897708b62c442ed9099160e0ccc8058af903f2416c3c9880f0f2e1e3c84a8b2d0e123fa48518449018a426c1e38432a1470f641f08b250d26137c35c848b1635426e199900b15f242244bb845b1622426458381f920b61e5c3c78791212a2cb4832834f018a09fc5748ab70d2a032c84d843507b20f8459290a182e2139284dc1f906be06b428f909b164a04d40b88736a13f231446183a5213b04bc014509b8366057284cd06508c2413a84bc29505cd42568058af903f22cb4832833313e2145c7f4905b0f2e1e3c142897708c2116c7d7cb071622176c7d78449076e3fda7d7c3d907c23ebc592509380ca03a40ca819902de04645928b392123074c0f0815ca11f15fc846c0550451422e2ee85f4a1130a1483250878afe08a2842c70b06ed3f6e7ed80eca10705e427c508183b603d283fc16f0a161a4c272507d88be2c1a83dc3e109f141e603d8f80a0ef0f9404c507587c21132839c3e103061aac27c5069876e112a832cb2920ca41a4836c459162208048365071876e113c837c6f9099941b605e906b80f63dfa834c46512ed419e0f89062a0cb2c1c22f8b28a0c71c541bb50618e06417e2ff8634a0bb1d2c3cb505b8e2e0dda82ccf650329415e0b0813f061d415612d8438a0a7144458d5051817a10e2827c28512ed41360b78693200d412e1428b28a093175413350478afe3f52822c7310f45410e34984e2a08307840b1503f901e1f9281ec7a50eb940be21c843307c214a27fbcff7164140a60bc8b2480a7014402981eaa0431ccc3ae500b85023fae7f589769fef134458d47f3839a1fca7f5c28308ca2ca27f0c5db089d3f6e0e481949f9f159c8144fc38a1e2c6a7dfc5db0be93ec61db84cc9f5f1a4c7aa4fa78e12145c29c4f95822a183c1514f91802200740994f858d72158c35d46d9807e1b6213bc36d04ed3e0e1ca8fe09ee70dac7b94f25870e3c927bcc64120153d6e1b58fc29e9308347ed4f3d841a408279ac20d1fd53bce6aa8ff6907300bc7c248378e1e3e5241ac5631e6920ce1b4902e906310447d8482788463eba412c69d1e7920860428ef2874f0e4c1d3481f86ca3efa40cc36d1f9d204e1af8f9090170e1c7d347f7870e3de23f5c5b11f051f861c487f68fbb1c5c7a4479b87263d6a1bcc35f06f109961b28264848b082412242438412090a1d7c389075d0ed61c483b485b30d8c16c421d840e087210dc2070435087e103821e84cf0d9413343dd87160f7216ac36305a90b4e1b182d286eb0d7c1ba437386be0dca1b8c35f06e10e761c3839c87330e1c1cc43a1870e0e82238c38d08e10ec61c483b087670e241d947998f361e623c6c79b0f191e0e3cd8782839b1fac0e647cb8fd61f2a3abc7eb0ead1ef63f587bc8f1f1fac3ee474b8fd61d2a007c78f001d1d1e3c787468e831e3c3a047338fc21cca3a2c7e10e891f0e3f087c28ee3202c3b847c990321f223bcc8190ef11f3e40c87ce901f209c41247d9904e1f623e3c8270f8d1fbe41887ee8e6f20c439b47d790621f5a3c2c8310f091df6418877c9013202440747d590121f523dbc8130f6d1f4e41087d28fdb207c3f64727903e1c9a3dfc81f0f7d1b9641a86e4905f20e437247f3906e1b923f8c8330dc91fbe41786e48a8b1fbc2a247ed8fda15123afc7f30a891d763f88544839b1d7c0e6475b8eba073239bc75b0399003e39b800e8e671ccc007472f8e5e003a395c72b001d1c9e393800ea07710e41fd503980861ea218cc36106310c6e1b0831a87bf0e2c1ef4473871a11ca6abc4a31aad40660fc9018a00b0da48024f0b8a5e3c2a7e3c3671f8d3f561068fd49e2f0e3c78b4fb58a623ed27f2c20f1fc93f2e1b48fca9fbb0e547ee4f758b123dd281bc7171e893ea62d88fa89f2f036c7cb4f6f87263dba7b8c3931ee13dee3078f7a9ea30e4c7a84f1b870e3c6a78ac2111e293d061b08f409ebb0e4c7ae473b87121cea78cc0411e313b6e2908eda84f30db413c44518a66114275bc3931d6d13ce29784f287fb0e4c1fe43f787260fda1fac39307e918e61088638889714cc22544498a661122227c533089d0ba61b582e885db0dac17642ef86d60bba23ec39508f90cc61b4833086570da4195432986d20ca2115c20d0455089e1068226845b08341164a6d841e29b214ec21105390a8610882a0890b0e54242447f872a11fa112c20d0449133e29884ce899b14c426644cb8a62132a173c36b05cd0bae1b582ea854b0844152429f84220a7a151c21105450956107825487870e441e143f987260fe21fdc39307f5120e1ca8482898f14c426344c98a6213221c1c36707052ce62ed8b3889f714bc27d44f78a5e13da27ac52f09e913e629784f89d9b0e4c766501f8722407a80dc30b20353f4e1ca8fd29e2714c47894f3984223ce2790c36b1e41173610685cca06b010c77450338ad2169c818c5510c611d9640c87648eff20643bf502f848e0ca2816c177036d40ae0ab83d6a053189c1cf90278f4a2042812c0f91fe5408e3a78810a043016480e822884ef1c0c13b81eaa03f01842c483c2a03b036c06b8028873f0e1c1cf501b86d6193c09f82eaa0331c5c29c4f6d88be3db2765c17f1d95405e80185f49aab355424584a50942353280ac3372025)) (q (ReplayFast.packedGroup 6 0x15411251138686204a888c3610d2a1fba7ffc1d303b63ffa887c3390272191c14682f305ae204c3be8790a21b11e426750a78c1a429a885caed08c225a2884c643051a0bdc16a5107814207bc0ca510582820572881c091010e10ca880c049006201bc345839aa1ff060c35584f696531c2459450fd81a2034c014505da0ba0de287dc16d0d2a0c6287cc3511f7943de32b82ee85b3191c09c82d8a1eb145c0ca47878efe1e1a82cc517153d3ad60f9816f0a0a332e82c8538831f063c73086631d69063e32f86651cc506360c6818f199543ce0a584cea1e3190433550ef82e606da744ce89080d43b6089810f03d543ae28985150a022902874c5130a2a143451b50e788c2114c4da50e586d205dc0f550e382ee0cba870c17907ce13e23efc6930e2e05c427287df0fae1e643c6882306e63d0415586b8a1bf2efc22d89bea17b116c5bf50b5a16a273422d8bc8a16b119422c89b4a153179c06f844ea04f409c312507781b241da58dc1391635428e67f8ec2a13f3da4132509d86a642d282dc1f920b541b683689cd08be26aa83ec1771f9541b62308465176941ae3028634a0cb05bc2848f98a0c305dc85e47818272191c0e6878105ad412e825817d0539412e79c904b053d413e4f881929e2b0a8c78a860f09ed412e30684f6a07f03141a78d0ea0530b9c32982a29fff03140db4feb851a3d02764c28d06312c9609c8b2499ff042414e4cc582961332596c14109992ca629c903f0d712c961b08647051a0b5c3c1c783105d2c6e32382d695d30f845744b118c46047c6af4b0785460baa57cc17d03d52ba637386eb156f13e40ed8f0294bb1d640ca49f18eae1e2a4bbc1411f61231614582ea9187076c27c42878e8e1e9a05dc7330ed502d6396879e8157419482789f114ba2cb40fd89f1156e1184583828715d24194055833905062be2055c9f1156e419414388c5118625dc0fe80bb162203542ed844f07762c6c05580b5005205cc09781ba963703540fe8f7f037e3b440de803b03ba05d459440bb93e207f455b8287118a230c2298b07017601d60df8ec5037a01d407a4977956e4194143897716362cb438d90610dee1b5258dc97713e22c6c0e981ff164a2be258dc9f1156e25dc22d8b1108c22c1c14388c511862c6c06080b119fe2be46628b25a0ca07dc82d8793101e1e5c3c787e90e12116c58885db08c22c1c59c8f03164a140c851901899ff27c455b906512ee11845838b1b0162030422d8b110bb60a1c46288c306ce3b745948cc583b6037484e81ba965314cc22781eb07763ffa58dd06513e22adc22d8b110bb60a1c46288c3037e3b140de902919fe113c0b9817501d20eec014803b19892ba657480c51a1d01d601d807521752ade58d8ab7209d2c6e58d8b0716522adc4bb8455162227c40fe80b920d52ade55b8b1b963641b48254b1b963627c42918b2d050e2314461897708ca116c5948b110a66176c7f58af906722ba40bb8ec90bea166c2d08faf0ab641ee354900b849e0cba7d7c36921513b262918b2d15f20ce457480c508b62c441438ec91d9607ec57c833915d205dc1b48533050e231446181b7021204c476e802901ba07aa590c03b00a600a258dc9f10a462cb4384851f164a1a4c58d84fd050e402c57c81f91fd20ddc26887970f262c843c7880f0a6205040fd86b90916138c26f816702e20f64574836903d63ebc4bb80bb01a2034c0db909f08653ebe232845b16522c442ed8c4b876e11224f8cc4b20fa27c422c8b11017a41e44f84c4b96520a144f84adf8d3e41ea4f8c9f112ee29768058a5c956f11845834a5d95f2119422d8b2916221c6c2ed90610bea0db41b5859b156e2b7c187822714ba0be410a8c4a93e325dc59689f120162be40f890850f2e1e3c3f4846508b6118428b90191f5e2ca286ec78f02de1a4c0e684bb09c5436e1dd844aa0c30a1c46288c308b62c4429985db0bea166c2d08f6120c21b4286ccfc121af3b641ea50d5827e057a869c5490aaa18d285fc24d217d43463e787e6a19f15a431a50cd8fb21f92865c37721930654863c7570f2d4316123825ca1871b542b6869b0c69430611090bf852a00a285ec2471f7942ee0b98175005142e60bc81bca16f180c7e450b582ee3ef2859c6e90de21b52858c747100d42be0628d0f037a1b540ba869d215b095412e50ab8ca21c0a854c6a5065a429e3048702a14b1754132509b806a029a84cc5b904a94256354832ea0530a1c27e8503205206f2842c34521090a4e19f8292a1271be413c47c18a621f0235dc3770d7642264078792a0a704c484e475f8e8e1d7a7fbc17920f53f6e39687fe9f0b07840ad4775849616f2322cedf05d902de35584fa815b02dc05680288ba714b427c44c38c8e04e426142938d2a05b41b085170e1207cc3f187e50f0a1d54407831b0632064c0ca86bb0d723e1404085af0bf603e405085c70ffa3bfc3ba87ed04860a4c32285d30fdd3f0e09f82ea9f4300fc0634bf58d4a05ec14d83308eb31d6441642879f860d6c4f8908912ee414c46290651f860a1c38d845b1622176c2fa859b118616847b0853303e60ccc8058af920b63fa43cb874b0f1e1d5c8498fdb01360d44574816d201e3fdc3678439086a0f2c1f1863517ea07047d04ff78a3a2c9458d8699091a138a143cfc306b62c1c4f8851520ca) (ReplayFast.packedGroup 6 0x463428785111766287c1ad81bca36b026c2184c7ba34e31fc6418c69091e108404d86f50dda14bc21b8ba50a0614145d591b514352fde81a809b086901b6041838b0a6214cc03691e718f501b604d81e90a62075c2978533203e0f1c62980f517ee081c0248233237600b4074806d13761ce42378726977713740f481d70a5e14cc5dd8535087a116c63c91db13753e26640853519053c16212803507421e743d387a11e021d1c4008f048ae315c47c48c7aa3d304241514f05810616b41ef80831e091fc633388170fe1469689a81d703be14bc81a91a4a3cf12e421e8bb8a3cb10ac7b851e3809e15dc1d951e19fa6152c3d447b78f6e44b24d8c5310a5e14cc4d784691361477e02b8f88a3bb1bd4376852f085a149429381b50da1476e1e380f4a3b3005423f51d78a6214bc29983f707ea00842aa8484a1e743cc3d351d5860e0e0a8e9c52f0a66474604b85bb07f9473e08491cd8c0a0a8a8e3c427238d472e3668528a3931abc29451c78a5e14cc1fb83f5002615243d451c5901218928e1c5310a5e3dea8e0c4210741408e8118628a36f181431b50a5819e42928d9c2ed053d46c6298853323662f0c8d891b6a37f14c429785030a1e2f325efc5310a5e2f4427f8bde9f373e6c09251bd8dfe1bb42fa47d38fa61e7a8ddc5310a662ee48dcc45b13713d1638b8f45019e175484f51b788b6270a8d8c1e903ae46c28dac35b0da946ce0f4853103ae14cc22c8465135e46c603d80f4a35f1c541b951ad83f21c5c34985030686444c844d0890d7146ae0858484a35314c429791a2a34f180c7e951a5836e149a8d1c10b08fd3dee1ca8f7aa34328dc2818a30a33f1aac0c1832e8d771c2c34986baa30715948c1519d8a1e186441b8ffd0cd5164e38f8688816b02d42c9519b8cca08c42ca5081839e42028cccca7056232828cbc3110819465621e89aca3271c7c34091918df217d28c6c46709fa46328c7c69f09e5463627984dd081e2e928c5c65f0b2146262dd83faa26f107489b518784d208a2403c747100e4552080c0830822028a03fc38d020201fc39351638a4a14b40bc84fa9e67002479951558b5a17bc8aa512d810616b489651398ae644e28aec2db045544c635086d0a25b10441ee50f38ea204a2865c14109913bbe211839c987b19648794c3980360fe261ac3c300ae0f5a60fc0830b5a104477783dc981709340bf832895d7139c7ee4ad583e2432a558c4090b5a172a40ec0f9024520463cc881c8e9f1d3c60f8c2b17f230d45758c0b1022128c61c4811984e0ab46158c1706d20dac1b6881118360c4c5588c3d15a9204661382ad01f22042575c74f18562fe461a8c27183e0dac1b3912d18722bac898828d066a2cd2898cc2b18722bac61386f706d21bbc1b38b5306820d0c4ff8b6503621b52575c03f0912126c575512d86d230d4613874f183e2fe412c8c1b06260dac56a8c1706da2ac461ec215149d30c63888378902345648ae8c31188616a42048565102130d612d8bf895d730d461e810b15d53c7e2a49162988f042c4f34aeb836204ca3a7d1870e9e2fe2408c03706d20d9c1d087a70f421d44400812b0b960d143e1c33f16a51d3e8968c3518560da41b5836d06ce0a7467f829f01ee008460585f70aaa181412a8c4718361d3c408835d036a1f0c61e86b3188520466238c351856302c35787c3988616bc40887a50f860ffc78d4811900a44c23e1c4970f861e942398f1b09b610247a88c308e9f311c61a8c2b1816309c408874f1885204637b86ef0da11d3e256803706d20d9c15c86b51e3e2bac57d8811066e1d3a8c3cc2b0aca310a8c2c0150042031a8c1c3a11e46171a78fc4990bf23c7a8b4c36906d633fa8aec36906da45728a8c36d06ce0a2241ac5af106944e60259168982f44e460b87010dde45442fa836d06ce45f2782c0a70a163c128c0c06d0e7e164a8bfc43d07b945f605e8288a2f710f404183dc800f10f40038efb1df145e677d83dc982f305c8a891170e021bbc8bbc36d06ce3d9c8bac5f5051145ce1b683671ece0a228b8c6030ff545be07d8128a273305c8a49138a2db155412a468b8d160e7a8b5c031073e1a2c036514b8ece0e7289cd1392296305a3adc77f0eb545a621e83b2a2cf040c3935025895a40928b2c36b06ce0c3a8b1c5550c6145861b4836b06da0a7c14e8551003a08b28afc13306b618da8aec08b04a9456e04080a2a297452c88b8beaa29701948a583d0a2b30da41b691578b76025c12a5139982e0dac1b691390a8e089a8aac4030b8d454e2d787eca2a3452460b474f8e9e04aa8a7c5b107b9453600a87a8a273453460b483981f20ac489c9023107144e62af82b122711ebe23887318e621eba395c7ab0e5544e62fd9138a29b0dac1b687a9002208928a5c36b06da1624030822ca2930dac1b68fc0a28f169434051458036031a8a1d0c7032545062b59038a27f02142d883dea27b0cdc1a28b64a277139c29251398cbe129431351378bde171a89ac56d1e2d44ce1e5815ca26310542e5512f8c0618ba896c36906d644ae08a860f054944a602087a8a24f181414f5125866e2baa891d0b1014d27ce04080a6881b16bc20649e783623aea4f2c9e713ca0ce44f951218bfa040c238511f8b4a0a2288eca5705f22bc288dc6031fb9446637786fd0d01445e1b5836d222b))) (q (q (ReplayFast.packedGroup 6 0x3c962b28f24a3df1944902519d83ea47ba777c0351ddd44de382919ca22f157489b50f583e643d2588c51b16213de626a8f789e93445c7a451ed894248228f1c11123d946fe0f991e297bf46fc5ef4ab18aca2ac28aac55d22a94136284904c9fcf14247f34f5386ca3d4a886c651221943ee19f90faa0c30d4483050e18a3e4382842c1f121092b7e28e8ade9fef147c7fb4827870e209a3f5c2090fd53b6e38b837298ab14bc76d4bfd97fa3152907d20f242223a419b8880a4230ce41a2886ea41f236c47c833f10e1483622d8a84848702042d78242a417128c1cf52098ace0e7a903c4e707f548162ac85571dc200a41df84cca4070414099407583fa01d2900c3e501b2112a662c659198947fe2bc857b0e05461e2bf9186a33b135c8ce51fd8c860b5a8fdc247233d47e60bc84f6a3ef07640e881b8a3eb16cc1fe51f380b607aa21fc0cf0baa10fa8f8cd35055a36628f7c3711ed2207a8f6c1df03ba47ae85382a2a3cf08341c885891ec1478e2828538a253135489449ed866a0cdc4f642bf851a0afa8f0c5bb012e148c29083faa3bb177c2ad51db812a13bc1fd51d98dd61bcc36751c98e321a0257cc52f15f1456e0ff83829473123425284a322b631d2514ca2908b228e28e0c9af08b2270a8ddc1f3032545360f98194a2531c3c8784c91880610f45cf4c8b8a964532641c2b118413136298852f23b2478226ec40f03ae077c2c68c4d09ba320c603806d02323e2464581b90b1a01b4648818b0dfe1bb42998a270bea11645194c8b8dfe1bb4299858d238e32048948c929907137462691a7081e1bfc37685330b1a14d46418c05191601b48e38f8918fe3234894c5f5087a17bc5de4c83881e13742c684b9237a46c2630cc6100d5137662691a709ba103c89a8c82992f15b48944c8398261bfc37685310a6616342fa85351916320c64b8bc78bde10f425c8bc289bb313489a8c13234e103c29785330b1a32046488c8909ba46f464985ef087a2f1a8dac4b92241469628289baa31b0c1c0af516b89aa2a628aec333036d456e8d38c6aa23b18143184eb59522116454d4c598e1e3ad262bcc21055a30a2629cbbd08b626f25fecbfd18a12b6e88e8ada97fb2ff4626c40f075216341e64bfd989a2ff429a8c53189f44d48ee4c4d98ae16340368f8922b63134207853118b2469c62791bd097217bc5e74c59881e1bb437d85330b1a1a0462c843d177d456e20783a90b1a456c8e383cca2b714d46294c5998b2197c628515386f60c3a89cc24721f13f668d38c369f133f6461d8c37094a469c624457181ea15c2207c5310a66103a7b8c2db061d3c1608c81d703ca057264cc53300f6437a63dc0fb091a04a263bc11902b931be16d82a1003a4572632d1a918191ce63b08738886314c4299843098c31d043d84c138a5e14cc2148f7098231fd42c84bf78e521cea5f9c2090aba454a2fbc2a1066101b6622806d188217dc61f8bf18a6a30ea2fbd1d3183a471c6168423006a15741ce85af0102108c01a85f6906b0e1c25388351e46209a5f7c61f17b52eee0c3813293631e9c3a3915a900f0dec1444745887a478a2fbc52f177501b60368c45186610442d680830bee31042ae809b0a5e201c3578c1f0b9620143a28101014e061c293843301d210f44d88bd5878e30ba403c06d188a31042ae85f71866020c208852f0a52061c40380a697771e9c3d087471002029c2e5818723912ec60c38528843715d40248233043526c62ae8bef22aa1ff44028f010e8a44b422d81008bef30cc0168035188a310461685f717d923ee2b0839c8da706cc29791ca8bef0f1c0038c2e886315d42b9840f9832407c61743db83f21c5c1bc8f4b20310a1e143839c871714bc8d286cd0a4901b604d81d703be0e2c0368c130372305462086ed0df63044340865f093a10c42828a3480db0e2c0368f8907b6103a2b8c43d01d226c2207d1a90dda1bec3408535081d11b65f883c718ed103e2978c951912124420743db80da0e2c1ed8f89235214c42978571192a323c243846c8ae3026c620865f191212445dd43db80da0e2c62086ed0df61a041ed8c6918ea31b432f849d08621374237d1a918d510c62978bd487b71bec1c586ed0d0201b46208561006a10c48e0879d0e5231241ed86610cbe3194237815717e608cc02480e922d511be620846f1902055c89c8bf288df14c42998c51203e31e2236c4dd09aa2f32218c4a7093632521edc3db190e325424d91a90a5e323c207c4dd17a90f6e01a85610dea1bb429784a723821e8c40483db17aa140c282862517ba28d42fb85fb0bf21b4c1a991e918c10f6e25385610a6214bc08584850bee18943598c4480db0e2c641806d2352322c62086ff0dda14c42978c97082217d42f78bb1175a11a45d3406d993231048d48c8b19060f6c6378c91091601b21edc09b072e10c21c5c09b188230345fb8c7b081e31bc218840b006a31042b091a71916020c1c585310a5e14cc7828ba3174a2e6c47d83a108da11bc1ed879d0e4e1fb402383ad0ae13c1620580351882469c64580830dfe1bb42988c971e0a11a42f785f517593c162d6856107be3c043ce839c881f31ec04186f5081e46d48dd8561006a4634782839d0f4e1d1c28880a69e0b469c7828c8ca31b123c8c651bb881e469c04d86f503ae077c2978c6b09ba) (ReplayFast.packedGroup 6 0x2754541833f14dd482e3898709172d28f628884ff147947b6017920a9ddf15947774f7989fe3de2886c03123d9438632c92228b13162491650af828a443283ec6a721c12d061a9907c9663148c8574a6394c62d045988b7496830be41828b4096630bf459853379bea08c46b84cef883a100c67752378b02156a208c411246d4cd699a8415083a33aa99ace3b082e33e2999c70f0a714cc679183989c67100c71949b193620e72997c2311ae513ae2758184a65b083c12e532b8b660fd294cd2991e254ca60a881ea8af315e42f45327876e33126accef31aaa128c2448d58a64b01549834bf797ee1e7298cd31919694c8e2c182269c2316b42d78e1094c72a3453c82fb14c54c866d98cb9045e35da685c41d0806342a7ddcf8d1f76090a98ad31519714c7e0fc81f313a9453e042914ea63b08bc6bc531b99c608cc66753199bf608cc6b94ded9bda34dc24c8dfca62f2e9c22c8b9aa62b35dc1198dfea62735046a384951a854c462008de69fe703ec24b8ff2a61f1bcc37586d0a61b1b4489a86d4a6174c2c65b8ca5046232a2985d30b046a08bc6ba530b9aca08cc6d853098aca15846ff53078b0608a2982c58304e208a27e7c0311f9d4c0e98184ad092e394a981ce3d093238d2980c51d030918a640485f90c514bfe6558dc30466359a978c33725e14bf62208f5ea5f73b740b1490d922e135448652f98912128466352478422491a964c60f25914bde2b28164a5eb16d42f452f38a0a2e92978c16d15a94bbe67c84051c914bb600892baa5d743b423f52e982de14148dd491d89a2135c48e52e78f9e12fa972c1d103c203d225ec64109794b8e05e8432a5c3091c0bb834f065d4b7e2a582a2a5634ac45da52dda5ba0ce41a28a04a5bb291c19b8b6ca493160492449f186763d044f89064a5b70d6c7ab526582ce499296cd2cf134148a60ec81e101323b728fec7010dfe16d412a92bd011e07aa745d1fd1d13071c18c48318c32135c2878b28884b13549144407880e3a24418842508423a2a910c81124414b5e4d0834712d14b367ca8c3c843b013c10e475f86864b3231fc35b0de61bac29186d48c7b18f431f875ea59f4b3c498833f13154b567f6855a942f0cec19e8a16a5a70d0419a892ea5a300e406352cf86720d144974b578d262d5a508c50314214b3619e8b58a5974b2c4ce5247a48e00a2965c45f13254b2608a848296e711942308b72a58f0d5c7c952c5a58a0d0c1a2892ca58b24f41a089789e8f1bcc3758f468047005c01180c6a5870eec031514580224512960c5af1e494afe146904ea48f1c0437f810d248d4af6049927ca57716041e152b99a760ac46cf52b78c0a0a8295ac0d508954ace9548af716b20cec50952b188be11645d052298e2248a2957c347173149f62da82549727285c2828b928dbb49f436e4a07866a0d041a18a06a55b0cb412a5231a462116422f8b6ea51f0d041a18a46a19307c41a090c9251d4aae1a0833514094aa695489ef066e2b9a954c341066a280a953c34106862912952c33106b94a8e2d983f8a543022404381eaa41b48344a5845312914a7e008801301c14a760088132a53711ec27b4f1189aa04e47885299829649ec17752978cc23aaa788c50502de3c4294ac58d0cdd4a4e1a09064986b30d41e65291842a0b62947c1f106820dd2946d19f0a4d3d2e2878f4aa48b0c04922528b8aa215542f4528985d60ba40a382288eb3146c3ac528782da0cec7cc5285841a084417452839ffa19b2411d1110d2a0cfc41186b8a50315e42d3504fa1f60cfc0b6904ea3bb178c8ee527f8e0a1864335527d872a0e44263527b84220e54307855a81530bec0544fc5827e0c2c7e25279857237e293bc2b11b3149d634c817109c51b7677084cc8ce3180c31a466d8ce21b74336527382f2120a938c3390d2a49be30c86b8a4db03840f5526b83e624c2934c51d09f1499e311811f09652a7e30f861b153d499623384faa49f133492784c6976f2edc30f8b088eb31ae43ac8192a4c7188c05552618c36186452b4f4b86863d2a4aec45312b92b0622d84611581497e010801d01c149760a582eea41b1184906525b8272130292cc6eb0df21a0292bc70f1555495669c8e0105623672929c7090a1e14e2928c517068a3d2a927c145090549360ec82eea49713e4279817d0ff52ed65e48453176949261db85e8a48f04440f5524586823d2a921c18302f6120a911c14b05d9070e77f8242833304449114197832e070c0cc524189f614a2587cb0f08b625d291fc95308b2252a91ec05d045548ee1588d249b27377c69782b11b2548e67ca82eea46f374c672840b1bcd48d69088dd3082e3392919c51d0d9d48c65b9845316f9408607c9020a45f060c198522d80c208a290cc05d243146668cc8cba936726cc22989a8a457116c5be522986ea489e408866e97df186c5f752258c8644da911c31d05454886382861b0cd5487e691921d8562358a90dc4090fed202e791880aa4330b841155217805e32b290ac6430cd53d2e80c8f4b1db53abe3308eaea07b43b424240a98c8619ba052c0a90006029278dd03d1e35484e2158f5c8823484c6e4841119ad484e211840919b5484620a841d19ad481608682a0816b02d41ce50c182e6045a36cc20d0db11f7e1a187de9fa708448604f839fa63e0a7b9c5571ee5)) (q (ReplayFast.packedGroup 6 0x24aa936d2a124d94a6632c9298a85f180c31b493988ca24e2a16c7190d1150ae2738528a85311349e65311a8524c446e95429882a100c6e44a9588b62a52a13cdcd1bd6125c69a4f4b89a23d2aa12c6030905508e04780910b79508637c86eb0d110fc606c83f0a6134c246e9855d1ba1507e315862d0ab5507623089749d5f37d43308df89d5b3abc75652618e424982a0dc36d01ae02540f54b5d868e2d72551c4d709a22a8a898c71d2261506671a848b1c79354e6a9849d1aa1505e2c2864d0785505620b803507394dd61078057072200e49ba541389ce14aaa08cd39055a367223cc391077a051423c495d9582257223cc4cb08f2156aa07c41719a550366d8865f1b69502e4a382fb1285502612f858887e30fc478154078bb64aeaa02c141280719342655401848e09e29ffc52308714ff617e8ad6a7f704fc91e525d8cb249729fcc4e7259144261019108a7ef1aa41984787867a0a347f5878716354f369e6901e813b123404e53f584be090a9f8c5b709da0fea2a1d15704ae0cb229fd3650905027607d838d0066012c25c93f10a8614fc1da87b10ea21d040078125013a01aa9f8c0fb0066012c25c847127e21f129f9c56d0c6d4fc63a88741024a028403553ef8c064fb62738482a6ab193c9aa53eb866e419a775c5cb1dd63ea29f4c16d067e06524c1c72113054b369668f20a76b15249da49fb837644d40db49e593ca281c50b89faa7cf10b481c53e58aaa120a855c53121554f8e76180aaa7c309bc114536f80764dba9efd3df0956127c6fc53df9bfa12946f953dd83aa078c0ae44b58a7212d43e3c7c70fc94f6e385816f0a162b529ecc3e724953c463878f10a7af1a847c953d58a8e154431b53d38e4207fc1aa83828eef0cf43bb53138c36371a981c305206d4986184864f0d111a5e27184e10d2e0f72750d30326253a7e2a7855505464a225dbd26114bd2bfe57f9263176d341e20d84191a0d393637c932505d9347620a8d1c9a8b38dc72684971a89340e20e84151a0510162028ea09a17342c68b84051d3d4f462a785490b4d4f3e2a9854d0b4d4cee107933aa79b3c4c76c53cb998a162487053c98c9e0baa9e3d0bb036d4f160198189014d347620b84131a394f0e01d9203033e3c728f1c13f06d61c0c177832723c54f062d785caa77f286c28b8baaa77b42c44f94f318fee1e9c3a38f30a77710a402080c69d170dec6c7477785ee0a3434a861b1d161ddc15e4e8b8efa1e147454b298a2e07cc59453b9869a3f2a3ecc64d098d1f363ec87cca76f0db42f28702999707cc6655397807604ca0c0c181272d4dde01c9376a76b155431b53b38c9a2cb29d8c141275f07ec0ae53ad82f207ec0dc4a5d94ba1ae29d5c3b727254ea6300860323f14e8e0c180b709024e8a9d3c69f0da94e960c193a38d560cb24c1c30d13054e76416879906ed4e063268fb090230f349c083d48cd320443344c4ba73a0f8462553a18ffa3ca29cfc6031f694e7637c8976a6a71bac3749352a7370c341445399876e25dc37c8448a72f05f4014539583b6110c27d53938992131c0f086f9089d431e8638374a7230ee42f1844e9187112422586f3118502de0c180b6a71f1a8c353855aa71b176c781538b81aa113a9c4c57b0ca2156a9c3c2690b114e1613e8588a7071acc2e45381807a1ea29bfc1b302654df638f85f4a6f71c7c326868098231ca4608537980aa461a9bbc08d00514dd604580288fa31efc3e85373810e023478153718ffa45529b7c10b00514b561c783a325a9165e33285969e9b148c7a6536d8ca22cb21efc5ad07bd4626315862d23b93afe1b5864f0e05167e04b91888b33167c2cc855a845b3afc116536b8caa13329b4cd2d056236429b3d0a7053d498e30c9262a6cb182c3038702899f1944381860b099d2bfe5d58aff0c362ea29b1c57f045527c614689f08bff18042ff8702a6c319f47ce535f8b4a17d2824c32d022e1aac352847c819f033c824535d868a4ba22eac5d5042a207a9adc7550f260dc29acc64b0c92156a9abc71904060c341ab83829cb3393472c84951c6d4d561858f5aa6a70edc7d881e1089d3c3e2d2859285af0404787912c851f0a3c16b534f8b3a4d3a9a8c69f0d361bc48e4862d249e0ef47b0534f8b463d829a6c7190d9d4d2e1db90a8a47733241588cd09af748ec6bd534981361d3a9a3c62b23914d1632684cc80e711ec27d407180e60004038533d8b0a1c0a54fca9f26794d0e7d681b8a68304c4097836d203a07ac0ba9052a67f163c92a533d81562a743118aaea677083413c5093a1260bba91cc33d06862d4a913c1f506ed442609f815a9d13180c23e49c9a44e0de24e3c5b707e9217e3ca87910efe1e1474482d686c31a7c42f899b0dce0d5c1b0898384060e0a1b0c69f10be266c1b0830d1391258637986e70be90d861b0869f10be0a0c4cd43618d3e217c4cd8361138d1e0e0a58cc51e26162491c43618e1a1a7c4b085d10d42263c1b0868d12e64ce4183895113060854321878322114ce610183571f8d217e42f836f0511217e34f885d10be1bcc37385f5246f1eec2cd8f608f771bcc37385a10be913762cf85991ec104b609f82ee824f13746204005825a0014093475d963225bc22e8b0a88d70e341ee87bb0e6a003c235875ca45b0e4491b4b5194162d4419f8b80a447) (q (ReplayFast.packedGroup 6 0x22bc434888311360d7444e91bb1151210e42184fd0a322294a3188a30a26140445788a90e364e9a452c84306b622944574843870a227c28c88ab06660d6c457889b1a1a0a144214d0d8d2a220c450870b03ea3a2c3c9880f28f61ae2455c519050a210c99680c508c2228a28cc519115522b6108820f06a24012455d4791106228445788ab10d207c41a2889b1d161e5c3c887570f0a227445491bb113e0d7487d8e53114f0ac46e3489d910622840f88e8b0f26203c3cb878f0eae1e543bf8fb7068a08340b7850b0d264fac686819309c622b4158846726aa501444e8b1b114d22ae455889b1f6f220c450820d06020bcc4569355113922aea3e8793101e22ac4578385113e226ca3d86951106228419c8fb7114b143c452547d915e220c4508385113e0ce48d788aaa8f7188c45254798a3251da416c82d0f3242129f5c50b0e4d3a2e44188a106860844106881305e20bcc800889c870b0844107834f0709146644188a111563a2c43481f10a320d4444f889b27d64d763cb875725d2229228cce8b1156220c4508211041e40149ae851904b93a2e745935ca8c70314996535d91060a22745c35b1c47083c710c0b904b9220e108820d110650e444e48839136220c18689831c464d7444f933905060d5414088af115621a442186950e0e05b40f787591149220e44d8883050622aa441d35d113e22b43bb88af051a220c71182110bd6163c9e783571c41388e745935d113e1564108854d0666518c44d82831156220c4c18307115a4f3c44e858f051a18d4711546391364d7444f833b067a21a41ac88ae9d17226c74583331306229430f88ac9d17518c457933911364d7444f8307113a0a341088e8aa8c72294311889aa6bb08441078fd710d215642a6889b06924014194832b115e073c373834707064d7431b8dc6a6bb226c30d830d115946ee0c194629ca70d1428b81f31ca64d748dd889f1152059ca314ab787c22ada28cc715013602f413e88a310d2227c19b816d15aa146445254778a9a156431b46db8bc209e235fc30d0c651af635f86db0d7951d600c84dd1f3d51ce2f392a2a8e32e8422c8bb4a8df255426a894ea02f006438f85a5202d51b60d8916b811a3e827cdc4d722d5356601b8d589de711944b74eb783a6076c1d38eb703713576325858a9ab33e6c1cf4d559aaa3bcc6ac8d5ca1131c2c8448372a8d7096c0dd546986862892a33c257066135be1198d6e8b33006435286a90b313a3e250848b1d1d3a4624e849b090e3a42a32c33f15f5518e108820f0d560cc2a30c1e12701517e0f881ef109d51762ed935f8e3e4d7aa2dc8eb28a71184427544b920250fe230886495871184561541989f613d434f852ca78b00640f080d901ba058c9b7815ea7434d4c7df49eb93d60d0c1a08a3693d72c741a289eaa6ff42040db438f9b4e10f46d44019871e00628a3c71f228d41163239044a5d3144494352918e1214e28dfc203060e1c741a68382a087190c17b927e9e3711a426081c72085185630b86151e3545fe35083511fdd45ee12c90e2a287096c36b5125818a10ca86ec69503f250fa822c46924b5403619d8505237d3f5e1a583849f530dec97f4e53867e40321c7d44b071d0e4e17a9290871f0e4c268838e9aa3355c6a8848d1d1d35362438d4c923f096c4c1491b868a4f6a48cd41909421224729491583f606dc487c1d902bd1f4620f84b9020617f43e8847092070d344c14393921e135c1c9891e90af1d5c97443919cf61224736438f89aa0e3c1c88919079a0f3c2d2807b122a119442b4393871e0e441c9890308b20f342d2891a90b712342518e6687270e441c98fa9256a216a7d4c46528a6246a5ddd143244d200e1af90dd0f2e421239ac1f102de064a393c6930e161ae2314c6cd0c6d155e0ef870285d3193c174453b887a50543d9912c872b18a4401438582ee0ca2053ceff2741009e89290448033516c1c28d85072a155c6df83911bb20e4c6f1838f1b9a009c00c872719be020c29d93c5014e2eec69a453b8e861d1c78087a7073a14ec8bd4727870a09646c24557871e373401a825919bd0e561c282571b090e16a2d83911bb20e546f583931bc60e3c6e68557004e0e1410480850b621cd43b58fa906220a8c6cc83131b7e45fc3938fd71be64dfca13472782060e6c3ce8f010f7e1c9c1ee83ad224145fe1c78dcd006a096c66f47358726378c2d880850722376439a917ea8b70e4c6f1838f08023732a2cc2331ae14dfe013801926fd486e2b2921a9e5f3cbc1cf54578aca171c79187f6a8ab1bc437386848aef0d544c1421d8aee08726aecd5d092e3a92866c6f10da1413628b81f30e12134482690cd0a71514e1c8839328915146171822a86b307fc1ac8fc6a89f0d5c36b544d9bfa366c1558dae8eb3047c3118758a8970e441ca90ca9d473a8c74984951d5551262ed84489d7b037c75e5447a39a3e540888f0aa37f05b40f9870f09aa46fc3f387e30fca205c3c287551e82064c15482b121e15116305847ca8870c2c86a544183f64392892c34513c941164f28a07224911ce8228472a87f0ce4418543da87a34f41578d26a87b0ab415c8da0a8771c0c278853ea4a30d3c8164a8f93ae49445475439860e4002a1bcf1d0371332e2888ccaa86b140428a850d146150ce04a83fca6d34da46ea5431a4a2) (ReplayFast.packedGroup 6 0x1cdc3aa81350f260bbc82d90b30c9e23c428e88f711e63de447747698422083492e887110f23fa426a935510fd1d4e3a98791229a1da2421c11b09fa1b5434f889a9077117c43e482d850a15341068553041e097407892ff26aa169a3b4d05b10e11d264458717263e219c08d851906ca0844106820f20b61e5c12e81cd013604d497882ef09fa42ca347c5051ea915162a282830a8a1a3c44a828108ca2102347c5450422083c08d900505021a3c473846510991a3e28c8211041a083c4c18e53279e3ea43478215051a3812347c20f11ae185c46a858f1c31185e436833b116115162a286170d1d1cce22f88ea8d1f21c445a833b1b3d185e2a28d9f066a0cdc43545458422083c08d900511b60844107811b200a21bc6cf82d1868222ca122c2d10399085e46c8217105a21b210bc86d11924fac8dd88d28237085c08d8843050a248a08dc21702360f6445488430a32097c106820f0512518c907825d01361a3c1228871110220fc38580cb03ea0ddc3cb87e90e9603b403292ff0b4a21fc2a2933308b6135443a939910f1091645482450a32097c4218289042e518c90785eb07fe046c6cf8dc50b921ff47808865229d0916421945f1152146412f8289042e518c347820f04ba026c907811b07b2083412288db109e1a540b6873300ca185c97f85a511ee316422d84d511da4e6447847338a32213c06588db28be083c12e809b01da1d243aa88e927d1185e2f583ff041a01946cf8dc525fe44fc2d28f0111ee1ff43828f290a2e185c52e4245908622a410b9463041e097404d920f07fe046c9ed88af1b3e16c4042913f1de20912347c843241e222c44c8889115e219a10cc4031b89085e10b884311d6514c42188eb050a117c47a4217823622a410b88430a32097c144820f04ba02e49078dc50806210c907890111ba22bc4394217842e2404142943e842f22a4142820f04ba008c0c382170672416c3c9880f0d2a0ce4385868f04321ae2348ce65082a39d20b4c78f2141046e454811b0d22210c907820f0e660a14a31825d28960ce40b447339086146412f82891086388c907469190861a44907419788b241e4476411b8236210c0cb887110861a46107825d018a02e4a2d41978236065c440932d018a02e4a2541978236416c3c9880f032e4cb42a280c50d1f144c28788fc8a8b143c43b45158a06234a0cbc70b023622a40cb86b9041e097410c8515050a02f443e845f10e514560118dc1085636ea10cc20f04ba031405c821908c222dc31188fc8433211c3118854842f05a44374197841e1a540b5c86f04ba05a606280b911ba1184426411b9152210c28c8205030e483c28a8d0d039205b40b5816911b6222441d90850a2e1e543cb87910f261de43ab876f101e065c37086910d1e099c13282150432085c12288c90ed61da43f987330a8a0bc4459862102360b120cbc70b0422083c35c861304ba026c49381969a1b210c4548187241e14541068d0d0f161e5c415908511b61a5487d870903e6145c35c8e71116a4afc30d88cb26aa23da738c2b1116934363ab88431152061c9078515041e343487a49279166229e4538d8e915f145c45749238a32097c107917d04b923a628d88ee915f1c2c0b6820f115d145642188a9030e483c474851502da210c47c820f0e2e22be6868ad48a2b141428a8923120222bc484886588b611644328285124d22be1f085351ce122a628c88af113222a446c8215108623e4108820f065205dc4408fb70682231a457c8af1d160844107832902ee210c438834310d53a2e4578345068e210c45a48af908614644578fb7042a3a2a457c211041e0ca40bb88a92376232c46988af10d93ede1068d669d170844107832902ee46ec445889310ce22be68693da90870a0442148ab8422083474548a984220834107832b06521bc492648438506210c4328465124d210e7db88af050622ac2a68553115208441078843117e0cf41a388e71fae21f2455cfb7115e119498d88ab10854c6e141854d0aa622a285cce5310d93f1e0ff90b89f6f0a0c42084651129343604d825c915f0a0c2ac854d1306394c9e786311a1a226444b88850c3622bc6e34d0d8a9a156431882111f523b0c686815712524cfc4934fa99f52211a686c519042208347618157287a371c30d8d0d11ad3ea623288be9d170c241744e5384220834a1c4d9f841e35fa686c2151acd22be108820f067a0d1c4448fd710cd22ae108820f108e0cf41a3884d1fae20fa454c9830b4d22961018fc691474cdc6d648a1845e35c244fd001110d210e1068fa926151fce108820d20010c5e477850f0a2223e41ad8870859b34ec1548d9e85970c5c16582cd0fe5146628c827f1085227626b925290c31c6c2fa4853909e213419b883e9087227428c884310c2119422c885290c31464421886108b6241244ec27d0a31226e44d887b09fe21da44dc5050a222442441d31b193921a619c92269087037c2f3933a8f9b1f3480445199136210c4348519110622841078717113a22bc456871b113e097404d92f109fa141436a869f1151227644188a10e2e226c4218869068a145c44e889f237622a49ed809b2659227644d88831142210c434932d01364bc244dc8831142210c43481f10666227445788ad113e226c7db935d06e1227642186af1139029e0538242913b))))) (q (q (q (ReplayFast.packedGroup 6 0x3ca434a83150ba21c1c1658f528fbf08346bb47698a2a08343ef87691aed1f7e106820f1ac11da628a820d0b5e32946b483c7079635ac6ba85ef0aba1da23c0c515041a35923b4c573222e3f6c2c84753a8424d7a372c5ef24a914563a980230a2a0dec3b4820d04221b9492e88f105e2146412f8289109e04fc9aa82ef0c761ba437c831791ee135438781f7004617d42c6866f10361fa418b93328ed31b94011851506f60bc4199851904be1d4c144875920b61c5c3ca8817041a084492e8859027e4d5417788630c761ba437c84d5252a17d23acc02306f6146412f8289041a084492e82f1066607d41b887950f2e205c3f4813f26aa0bbc31d86e90de21be42fa8759123a24323acc58d0e2e1564337901909fa03f436789170a1e24a23a9c6e5041a08441429355279e49743b9801f0aa601ec83c83c307a91b963b98519042a1d4c011851506f6146410a88cb11620bc4199884b03ea0dc43cb87930eae203c372838506b6232446c86950e16008c19988d10d73188c28786b88dcb232c42581f51162008c199886d11a2419446991bb0d32232228ac519042a008c19987f311621e04425851505fe232c1aa828306920d5c43688d5119223640f7870702da1a543ac88d08a2b1fcc28c82150f021b941678519042a21b44588025002e04cc468811f1a510b3e28c884b00460ccc12f838506aa0d6c46488cb051223640fa83710f26203c3b484611f7e2334373871f1fee235c4688515059d1b9628c821510961f7c46582830dc91f7e28c821500460ccc82d87950eca1634425877319a603a411e47818a3208543f987730ea70a1483c87528ee7096c01147699096116c4674753919e116446a474b8462361a08dc11b08651d2601a8ce08e67169432685928aaf07742ab472f8e1621a2371c34527d51a660f992e88a771274747428f8aca14ea013c36f004d04de09b828e8433156410c46918d3e49a2347c3072211185e04693ba80e705f403945458c924d1a1f8c71724150c6e2ef83f085ab006412f851920390b461ad8b30859f1c2c938426186c61e02120c5030fbd08663298f72840b0cd450b416b81ba4b0a0b4c1f1252502a638880a8823710e428f83fc81fb1694867406784321a42011c2d50236098438d80231eae0a0c142816b059e0b4434c80670a021184427905b0f2e08640b4406782d60b3c16a811b04c21c6c0118f57050a0a0c107825d01360b4434c81710bd61abc28c8365040a2144475883d111a032c0fb905b0f2e1e443a581cd0f0a03b47a0831b00d2019c6e280fd04821cbc2e442d190ba118447f426185a20982167c2cf05a3083c7108022859f0b4416780230a8a518c23088ea8a8b05ac19a82d108c222dc16ad46300450b46167816b109e0cd4423416b8046061c108820f023640140b542cf8506098613082cf0a320844107811b200a2134473802303fe1c7412f8b3108c62372167c261059e0b5444a82d11ca6235216ac261059e1464108820d05aa2104729884b051a185a16ac5190046097c08d826103fe1c741678b3105aa394c23188cc85ab0b4422f888c85a30a3428c8211041a185a167c519108e22fc08d802304c207fc38e825f1662118c45b42618a32097c1444023859e0a041308211041e046c802802308ca213441f833b108d008e01182610422083c08d900511ce1da443e42cf80460b3c39988f4859f083c12e8211041e046c802826100460b3c19b88e705a2119442942d18422083c08d9005017a117c46e42cf8422083c08d900504c2008c3a4887c80470b4413085450422083c08d90050a320a0c142825d10a6008c3a982cf10de219c189821505f21f743ca87910efe1dbc16a86e3103d0b3e1ff8519066e222410a82f90fba1e543cb87910efe1e3c3b782d908b6207c47188df10421b849cc868f059d1d4e107811b05060b4413085450422401428c820d11b6222c1898617842a358a168c2610422083c08d900505a2185c141887111b60cec45a461785a20984108820f023640143a9861711ce1da619d88be8c2f0b4439982610422083c08d90051ca6185c4644753a17221c23a4c45f08ca21cc05e885285a3083c08d826104224014168886f066a21aa168c20f023609841089005066e0b42130c211041e046c802874904c22324436875311961c5c3b4871b04ba026c97884fd0a0a1b5434f88d28ed3235422f892311991d4e140828310961b9623288d484c30984108820f0236401428c8fb7042a2222167c3e111c9098610682611acd0b2e3b98771039a0b3c3724263a0b63da413342618a8a1da41088d8f0a320854130826306ca0c5416587170ea60a0c445476983f207dc0f98871050220fa3a9c7170e1e1c4c47a898312491d26108820f023640143a481670ea6097405e876910de20fc0b8845b10f62b7c43a476982ce0844107811b200a05b40b7884d11ca116c56f88de8ea70844107811b200a1d4c46e816d10e51d4e230875302da20fc142883a8ea70844107811b200a1d4a399c9230e651d2628c85450e9209847db472f90021cba3a4ce530422083c08d90050e9221bc46d87170ed2237412e809b12462b5438d88428ed30844107811b200a11843a9c84d050a117c47347499ca60844106925d023614641b2825f041e1d2441682890e36097404d802310861d4c3b481f3032a) (ReplayFast.packedGroup 6 0xccc35c8890848b033c10e85eb057e22fc21d802306660a0c463825b1082219c0fa83710f2e1e443c9878f0f0a203c1228889237622b4449889912361b8c83f850b0d760284310912d1dda3caa122c75703ea146406580cf10ce008c199836504220834188816d06ba1c6c1228887039a04d41778ff509fa3e64448424582da07d4011833304220a3444580a1220e1064674421d8a32097c01180cf119208744438289119622541a483551132174444488670e0e1a54146816d03de1464065802306660d9418c878b0f121e343b8881f048a20ba445c16d00460ccc1468feb06321a3436784fd1f3223f428e8910900f1a7c919421d843a033c28c825f112e22ac144421d819e087417882f70a9b0844106889e843b146412f8023100e233c30e861b0c3e222c46480cf00460844106825b1aca36346d98cd3056234a42a687fd100a3bfc3b087a5081a209c1468da5043a369c07483c7195115362d7854d0b960ffc21190391b49233e15f851904be084470f8289019e008c108820d20020d24443828d1111222e1078d7c857f233c14180cf0ab2153431a88bf119e210444587170e3e222c01185db0c2614cc19992270f2a1de446888990d860d6c4568ebf10ce22244488887023e0bcc15f48d18d5e51da467d4771197146412f88cb004522fe464845b117d233689f8f011de9232e1ab82889193033c42048c7819e222a45fc0cf111d22ee167815c917315a431b48b780be47ca45ac5a30b3a085a459c1830d5643fc240832c91631b640dc48af90a206e2454c6e70de616642fa489b83f606ea446c1fb1fc606da440c2e30cb521fe06e8028906307dc418487d95421164549487b8d9a180c9218fca90f3131c6628651054104a6000800b025121de13f915690eb074c0288f6290e7018c014432186420d72438c69f0da121be37c86eb0d0521b61ad81be90d700bc03748698b024cf23e6c7cd2089219618092212225006600c941e90c700649b7485d80324dda42cc019271d215600c9388830300640c0485380324f1a428c0192175213e00c934e909b00649a844dd80321372425c01926b1211e00c93408c8b006432248438032462241fc019246d20f600c92fa90770064923482d803248a23f9c019217d1f7e00c91dc80eb006403a47dd803243f23c0c01920a51da600c8d008eb300647e946d980322c82056c0190159156e00c8f3c8a2b0064801442580321b621c2c0191f15070600c81c0862f00647b042d380323b7a167c0191db90b2e00c8ee08053006401442178032156a075d23b19cd033e011851504b603ac1bd8217058e0b2c18780cf00461564012854d041a005c8af8d22819f033c1679477115a22cc08f88e0859f51dc01188ad06b621ba067c20d0cfa2ff433d867500460bc410880cf28ee0d6c435828d1ac5033e1888c170046061c1ae86c30e06173c06788b5023e23ba067c023066614640f88371233a1e543c8877f0ede033c13381cb05a60a34423907911710b2e10b82c7004603ac1bd830f042e008c075837b05e21454199851905960b3c18b88b510d607c41b887950f221dfc3b782d9019e22ec45c82e98c9a25da167c2cb0a2a009400b813305d10b2e10b80eb0a2a008c1ad82cf062e0b2a167c02303f60dec1788c17066614642ac8025116a231c38583730f2a1e443bf876f05b2033c45d88b9280a120c0bc94610f810b2e01180eb042e0d6c1c2837b0a2a083416782cb1aed0b3e108820d11f2236c477828d0c46381a165c0230a2a0ba40d9819d01d6085c0a781fb06b6305c28c820d0fba1e543c8877f0ede0e4c06782cb1ae61acc5ef8921121251840f542cb8a2a08346bc4217804603ac1bd82f10a2a0ccc012801705960c2c46588b1042e0c5c17488d102660e141ad88c911b21a54311850f2111085e16580eb061622c401182cf042e0d6c436811f11a10b3e21282cb01d60c2c28a8023041a085c1ad86cd10da23442888d3e842f0b2c075867d0c26008c1bd830b11960bc412d85150666146446c870b06e61e443b780cf119e085c83c82ce842f232c011833306ba0c4410b442580461564012854d002e457a18bc20d1af20844106921c85d3083469142cb81d60bc4165802306f623dc18b88d70422083409f82ef0dd21be4174431780460ccc8d78371124a07d4142886285d3008c075837b05e2096c28a851904be1e543c887650ede08e4067858d120e41e48ba42cb804603ac1bd830f05960ba218acf8d2162171a174c02301d60dec28c825f05120834108813f05de1ba437c85f5041a0844075802306f604fc177863b24ba0bc4199858d05d2213c42c81f908490ba6075802306f6146412f8289041a084409f82ef24ba0bc43ac86f90dd218ec18b88f085970a149e7802301d60dec178825b0a2a0ccc28c820d1aea163c47a871106e61e443b780cf20f22412075c0eb0a2a08346b282cb05d21fcc45842e981d614541068d6505960c0c3f988d685970bd417e80aa832f163443040eb8422083417480eb0f02083410885151ac6008c2ac80250a9a005c45882a90556348c8af8d7881d714541068d6501d6008c12d82f505f2211c1428281032e23d2075c65d0046096c28a820d199e1464065851506ca0844106820f01d203ac3b48035082e1f7c2b28d611ac616bca0a8f250f3a1e8477f8801081a)) (q (ReplayFast.packedGroup 6 0x20c21e846b177911b60eb806508da31fc6468745087a1edc3d647b183ae0f1c61781d717e230fc1e591a7078e44d401e856d074e31048de882900da00cc09380cd0e761ec43a88c7a905314c42998c071812300c6028bc71801204e2b28c448fdb2fc461f852f0a66479215fc79d1e02453c12c8c1c83af30ec5f682bf03ae033405584d7019a14c43bdc4d516291d6e1e7857d0b4d1bd6134825c8da7152c2d341e598ca30da0ebc65d03ae19f40f2446f947211bc63a8c15091246a4647446f94721284245846f181d07960668bf1187e31244558f05181a46a461b848b1f9e30b462788dc83af079437681d70df61a0463b88288ae3159c46d42bf83ca075c0b141e9860a4b720efd08704fe3fe209bc5510c6903fe1c3838918cd03360668bf1187e07940eb813702ba06cc08c80ff03be04244f38133002230bc5fd88d500d903fe0f281d7026e057461d80cd17e230fc0d981190ae203fc19981e90dea14c42978c49186e0aec24584b90ef62f3442b8a2e826f1fb40ab8c0d0ae230dc61d813707920afc25c8c2e857f15c461b848d0a6214cc5dc845b00f626e209bc6ed01fe1bec3408c41189230ec32f80ff0ae230dc6248499193103fe06687ed17e230fc8d386cd01fe04dc0ef82bf1882049c2188c37187630b424b80370ac20e7c3ce87a70f3e1ca43a0872d0e7630bc36991df0a8e447432e85910e7b17bc62246d391122fb4409886a83bf07a46104137819a2fc461f86cd03d215b431b8605184103fe0668bf1187e1b4c60640cd8fda033409b8c3b03d2308407f88290ae230dc0938c410e7a04646148bf1187e1bfc376853103ae077c299913513f62f545fd84b90bea0624514473d988a157461b8c3b091a10c4616873d006e0e7c8ef879f0a8e1cb4835865d0bde164239ecc37185e3114616873b0aca00dc797413781fe03343f68f05105103fe06687ed03d219f42b4906b184103366248c290e7a17e43f682b9181a22b46168567092a03346208c3b02ae197c5f6910d188a1e8c35a91c4819b1cf44568c2d057230340f48c210fda30ec09b879d0e5203fc60c857f05b63f5406641378fda44340ab8bec81ff30ec39e80cd07921cec61740cd97da1cf44568c2d0062125415c8c0d03d230840848be90bf215c43f686f517e230fc29889e717f630ec886879d0f4e1e8c39487bf0e821f5446f840f18322364025841f05b6242c5a28471076201fc035864301fe04dc06681f70eb522b615c8c0d0fda2fc461f8c4f17f6055c61d806d0916237239ecc370ae3119c8d391a9117d07a637a873d055e0ab46248c25105215a45f88c3f234e07a40eb8c0d186e055c5f688ad081e0ea41e791c727ce30cc5fd857111b922b614586fb03ca084c177867d0ad218d42a8830f05063d62414cbf1187e469c2978c41181a01b40938c3717f630ec89a81b1185a149c244815707fe2fb444491008e7b0a2c4568c570e7a1fb637a8c248e9b1234398473d915a03e408c828b04162fc461f852f11c2310441491a70d9a049c61d8c370bfa123439887ed17da2224017804910d61cf43a68bb102491fb68d38c37091a0e342188bd5185a00dc2b0839f0f3a1fb444f8c4491c304641458bf111c230fa456cc29115a3032470d361105122b637a8c2517e230fc36988ad189230ec12d8bfb235230dc245815717da00b446e8c2d221a1e743d387bf0e8246d420788df809203a403548dd97da2fec5f88c3f03d2075c2999141084e0f1407a8c33185e03a48ca48d9986e12e420748d3971213445c746f58dea238c5f88c3f18920ad461481b311a6042417881e503ae237a469c8d318411bd65f88c3f05e2079437d88dd05d6181437a811911b21b3447246f591c2049c17886fb03ca2374176857f250a15a41758605042e2fc461f86f503be3034369900b239d237617881e503ae23740af48e185e2238446c8bf1187e238c3668c0d0552308430288e58dda1bec31988b90d11238e62482b71819238617886fb03ca084c17688dd0dda1a1417886fb03ca084c17688dd11a6312461082b519fe30a41a48a6091bf04cc01d816291bb2fc461f8ed30da630841538c2891b70ac481248d9984a30341598c2891af30dc8b78c0c91ab14c429988d091a70aac62448d18afa0f0a398c4b90e761cc489048cf861a0d72465d46706b92326218918a915b01b4456473b89721cea463cc19188a30bc6168bfb186e30ec41384b917ed22fe297853110523dec61b48ad84b62fea455c5f90bf6226644c8c36913f16b42d78c3323a6307244cd1c31841224e144889184ae09e2445ca2f09aa28d2444c23317d9221e22d8b7890cb07e426a864110c9221626a8bdc90f326ec28789ca90bf191c179828d10be0dd2433c8670a1e13fc5d94841908228942818a1e90cf2eac2818ba49083141428b8bb2905330346418c48903f207c28892f2903f287c27f8a1a90270124025840e8f2717e42fd878d98d6470c62f478b89ae3fea3c4c30b0c9e4d54344857f211a08a40b08ecf1f211dc6415878f10521f3c78d46e38c8e496a310c09302b24ca22a6d29906331624662431190f2051426442bf8ad219f488e42459e7202da10ec0cf110a087412282f1019e0a0c46382f30a990916067821d00460ccc1228283118e0d6c1a78841113222240fa88130f26203c34a870b0046) (q (ReplayFast.packedGroup 6 0x19d4409801897ef16dc1d649b388c226ca5f9c6750cf60eb2420c1fb10812fc66e68bed9a6a12a46f94be99112045a5efc4c508f92f5604780e0978f2f1c5ea8e870cc639fa5eac6610cca3a025e6c1fb036d02d601a80b48257408c0954bc79c6238b432f8e28976b162c18b4bb39dee10425d8c0230e3620fc3684bab8b0e51425d2d4190a4d2e8638c86d0971f076c5a2c1d303752cc637886e70d052ca60d581a103d52c8623b8528962b3bcc58c4ad583f61f02551c10912092a4e14d821694bb212c1c24a399b7610f46dc40b58ac202d2517c15902a21e7a50fc15902a207aa50bc0490aea46024e5c2b71b8d138e42881ea897f042401441c78d264a443f387e30f9e1f5c25f81c709c512f6268883721a212f24d5c56d285d24a60ed81e1022d249e38c8925862e1b3a491c859120124861678f26923b0bec055491b812a07aa48bc18109ed244612785bc921b153c12a490b85961322484c6fd0dde1a12483c09501221c0a18ec31d06460972482c6ed054124062db83fc91ff16bc77548fb90b213e21cac5630d660e549c148f98d3e061247bc3690b320eb23d7c4b901f617e43d7873a91eb334c6d7818b1a5123ce0bf88f182f600a2477c6850c920a8246ec03f029a054c3cf88dd018e066c02948ed812a0fea475c7dd01e923a60e98f8491cf0dac09f81ea91cb0c2c3278719285a1a142ce85a300320e142f0878891c7467c96448a7914e34aa470c8550db9237e7f2843291bb08743cf803f0f02031a35ec6190a361af246dc2d504f1236602e805903d5177e0ed8f6f1d9a177c22748d78062105c79848d58abe3b92464c73d033607aa463c4cd268a417a45fc2f31db522de04981ea91631a5419f8b28915b193434448ab94c2293405582fb14a1013e02788b690d3013c4344621809e188244fc04f1161226602794749113013c9b34857809e506a423c04f24d9210602794369053013ca1d453f809e14fa412c04f2881204e02793b6901b013c8f147ed809e4f0a3dbc04f25d5133e02784ce8f63013c8f547ad809e211a3cfc04f25411e4e02793648bff013c2ff422d809e08b23c6c04f1d7d1cf602792028e07013c78e46ff809e47fa37dc04f1f3d1bb602790a68db3013c8724627809e43b230ac04f0db1170e0278fae80a7013c0294277809e09da299c04f104914c60278fd08a5f013c7a44425809e1092237c04f1f0d0e16027838488db013c7864431809e3cfa207c04f1e110ece0278f06820b013c08243ad809e1c0a0f5c04f03d50e2e5518a9c857f1c14937428f83e20cdc863900e82d307c41a0935b02d107960fd91f702bd075e0279365207904a618284d707b50336425868480db43ac420404f83ae013c1cb80cd0252026c01a806d079231146068c2f23520a3c0f28f8f1866231c3ce91d3211e3bfc9fa8c1c825304a40f2c0cd009e07942448c3a82532fec02788130fda033402781291882303421891a9071630cc1cc879d0e520afc207843d075e236461d42bf809e04a462080cd07160e643cf872d086230340eb8c3b2336055c612412983ae0f243f6804f071630bc6198399087a0afa066c0cd009e00dc1d980fb092e04a41d6839ba1e60e6a094c04f025210542008c848253013c1d98497006e03341cd87a70ea204a463d8c808253033402780370766125c1cd87a70ea231ec02783b3092e00dc1cd879d1e021ca409481d7079231e421e8745229e31449bc8c5c87670ecc7ec8c488767013c2b88899009e159c1d94129809e00dc620838b11f61e84400812923a6013c2b08c1d188a11ae2f78f28876703347f941299866013c01b8c41071623ec3d088010f3e1cb43d387510ac210c408c8397070e03341d985910252103c1038c45113e170c30a8c3b189228e48d388d687671cf46204129809e00dc620838b11f61e9c3a8879d0e5210c4066843d1f1204a41d943ad809e105c20a87ed18110e2e02784151889049e87380ff9742116c4d5404f987603fc0eb83cb024e0e2c245804f03ae1bb437d8c410d02197c64c438b824e03fc5f88c3f0716109c0eb83c7009e1bfc37685310a6631f464d8c87097210f41e58c410bea17bc5e1412781fe2fc461f838b084e075c1e3804f075a31f46438c8f087a46a40938f8918290eb607f804f03ae1bb437d8c3723520f2c6208c0d0d02197c2528c9887170e2c07f81d707961bb402786fb0d021bfc2fa8c410a660eb42f78c9b0cbe4ac21d6c38b01fe075c1e586ed009e1bec34086ff0bea31041e38533176a197c63e8c9b1922321c60991d7236212e4647438b81fe075c1e58c4108621bfc37685f5078e013c2978533189a325463c8c8919260e242fc85ef192232048e98c1307ea317460385a907150eae1ed8a7a81ff03fc636438b97e61ff488b40ff809e11bc63a879303ae033437685310df603fc62086810abe197c313880d00f61cb476b8465119103fe0eb83c901fe013c2378c7503ae1bb437d8c630d0a198c64c40ff809e31d4633846f024e10f46348c710ac61fb45ff91d318b602042d7820903ae14c40ab8c0f00f600cc8dc8c6701fe013c63a879309720eac1d690210f19049e06685331615013e6168bf1187e469c0eb8533078e00f489a856d07160e9c1ff83cb1882049c8de8431040e20a4036803308da1ec463c8c931902013c2d6855d0bde) (ReplayFast.packedGroup 6 0x356a81ec521037d40c6191916d0549237e2a785490aaa237a32bc6572119409632b865918060f8c1e14d3f806a34fa811c1771e4d408637886e70d013fce7f99156a03b167c9d29156a0171be437986110fbd400e60484389fe74e948e84ea5a2ae10ca369c5510da5123e2478ea49fc726942328ba6946f27fc51b833914193f6e1ed89969fb307540db4fd79456116c49d4fd3a47e2a54232923e9fa31f7c2274fcf951611944a449b1806a26c27dbcf1325920c627d7ce811a9612ac73e4fa98b1e28127d3cd911a5a0ab46db4f9f9a6a00cc66f4f9983a206da116d08f045923de38f88f691cb0dac472446b8aba11aa7c6c51b24cd1dc628387708d731c2435c4f8b83a64f127a9c4231ea5214e01188528f5b07ec3d6452f8dd214ba603c4a5180d2136427884c9e0b18347824f8983e63e9a7c3c143212d1e2e387878a9f0b10aca364d9f8c1a367a039c6a300e5139e142821c8907139c213854907f600842a584828a63084c2984bbb83de2eea401c50b10053d4e2d794569e2305ec8244e9586c63c422cbc2350b2d1e0e32c87829c9307ec9a147f384221fca03ac02300e9354e22685888e731ce44c94b7596ea2ddc30c8b709a2f03840f54bb387fe2eca681cd031d2a105c68b4401882a10047244a9382f62a4a63ec49b18f9353e5cd845b134930166a78c051aa53a4e0fd8ff112410e6e01b839a9c6b105473a4d4f9d263a5c2558d4e9a87350c6a0848d1c69104e2098f529efb44ac127927a8b6316c46c24c87850a08746434621811e188263ec4a118f9350e24484a31a85366e1578d9a9ef30bac94282d29927324c10682e69ee73dcc7bc83011dc22a327bcca7906062dd27b9ca531dc22bb27b4d2af1429104e20984191c753d9e1fa83f70a9e3d8600d82289eab2e2c1a38a0c9e8b183c9218f9499d73f2427d4645a50a19122e2cf230b8929ee53d8f45083633aa549c02315260cba7a9ce5d082a38e23eec11103d5040608090b11e550dd684f83748bef008c3ee417f804205fc2fb4f4982822cb437e8d5e9e8b29ec71c4f3fa3e236fa438c6d710e2149a549c24f15260cb25aed46515c108161028b5c9e7b15542dc8c9507590b2e16584ca990f14546434f3190b2174a797c02309ba19f47f74f2781260952512d0e914493c760139222944b4efc287851114493c6e9d981410792058a786c64d285930de61b83ac9e131c6c36a4f078bba4c8a297c20d0de2300c2974f05863e0a7a77ac09507ed3bce46c82289de3168410b4eed89d21492775c70f0c3e4a0c3c54ee58bfe433a770c2ff060a02aa76fc6a11fdd3b7634f83ac9d9b1c6c7664edb8de61b52766c9610da93afe65994591be93ab6655822f1acd3a3e6d18dc3046a32aa745cda31ace08c46e14e878e220dca63cc6f118f139fe473819920012fae60b8c23045e2faa73ac5652662171a402c8050f4a1fdc6544cbf9efa32fa738c5470f51399610982270a63305c2984e53a32618b480b44318a9e155432d84309c5b1a4c8444e298bea3efc8fa4e238e3e17c433b88f686330c6492e4e2187aa387e02f815c9c330ef41df8bfe9c0f060427a49d9a0b22762702c4811aa9367e1938111054935ce197817b120a0caa476c18111d935ae8408f671efe31a26b4c5110a1e277a40fd435103d18be2ff862e9abf133c9b58216816b02d46694d3f806e3322617c655185d346e1188d6894f7104c20b8cf494cb177499242fb94ca0bec53d4a8f951e29e2530c36903d522ae53088aa9a331c6c2fa86f32619345601f873c9a1b1bbc38085f4948313fc520405f80be05041e14d018dd2464250bc233142d33de2a390308e8b02540c083fc8b6335c46ec8de3010b16c4042843d22f21d12677c2cf005204140af4ce986d6085c60186ed251132961ed8aec949329e45428f45149115361b586590a9a16e41d64c9b99de4bba64cc52710e214b2455c8ab01560c149fe4c958af6196a0e3c503038d324e60182ea9923300c7e14c8f83c2074c0af4c8d8b9a057259dcb3b08b625fa116c20306ce3d0c7d1822c991313141d64c878b7a085a23cd1ef08f242ba642c6a90d4a22d2641c6ff1eb132062b392f71c0531fe2ff8634985b0cc43528c2c98fb30146af422d8afe08b2342c6f90dd61a1261dc369075a10c461d4c7b8dfa078c2664c798b7a215263bc6a5066131c63788c7098eb212c3404a118a2e2842638c5bd180531b6355922e98d71c844564c69809e0f0a633c7930ff531961f28f028cc334543308d1898c700840704c5f8bfe18d42a3865a87173e6c1c54c5d91b20892609c6f1063e0bba362c6c51825316e925847c98af300c1d64c5180b208aa627cdb51b1a0ac46944c4d8e321e32624c13d00c53116298822a98830b8c1d643119e720c4261fc4a9095a37f261dc6a5042d30de8558655042d30ce69a92771bf130be1de858a96df118439cc45b16dd1b7e0fb88310dbe44da037c73900dd21e643c84ff0a062702437c01910dd2fd65fa8331185b1aa410b4c2984061cf2612c36d10d23dda610c4591359307668986651a3530660c78eac982b189c3fd4c138d960eb2607ccf30cbe33da606c47b0a513026296942b0865301e25684ab1d25301625184a5093e3a6a601c6570ca6085a600c2cf03d52ffe42c8bfd830213e24d9cf6d13652fee38c825f0a32)))) (q (q (ReplayFast.packedGroup 6 0x19ba402c3cf050a17ac7c2933519822a3426a8a89099f0edc9064395886203f48f181610b4a16842f885f3050a08741ca83c51b5a133c1c54395900a10c407e91e302c23e8c2d285f10be60a0c13f83cf087241540618259018a02cc6d6838b07fe166c2d285a1050a08742f583b727960efc491802921560cbc08590cf21460e52402c0fd0b4a36b41c58431084e0ffc2d08dad079e478c8208fa30b4a17c42f98285043a17ac56a8e370df642ac61b84c5219e16a448c8e74886303f482085f11e0610c4142920c886303f48f1904102c216942d085f10be609fc142821d086221dc1e28043100921de2cd85a10be217cc142821d0866096c12c8beb107e3fbc2ff8c86900b36b41c591811c250e5636b839512321f0a07ec0fd233636b2267c1411e92432c26783e71fb918be86f845b09aa2ee2218c285043a16848f181610b4a17c42f98435085e030c12d8259018a0f146388dad18fe3aec850877a872b38bc7138e2b072a38c207ec1610b3616942d085f10be609fc14285eb01fa3e14218914119e60f3c99a8cc10b1232fc4028cd3264209746be86af03663d4c2d7862f28264be471a443182c20a1407e8f851f46166c2d085f10be609fc10e85eb07fe109c1e78589197e334c99080350aca3e3c3d088010b8e3ca42d48d7d042e095c2e1887681fb41040b08fa30b3616842f8827f1e0603f48a083cf00be16240b181fb22821004142821d0bd620143578f310a5503f62f881611f46166c2d285a10be609fc142821d0bd638449f38dad08624f2c6748ecf0aaa3f2471b85bd238e095c07e8fee9c6f166c2d08285043a20fc719c8590a5110c60b08043078a478c8208fa30b3616942d085f10be609fc142821d044e384c63f8cd30862085c3c98ca91c7a03a476b477b8156135c3bd44318be217cc1418285043a15542188f3d192a21cc12e8533025e0d72439c099105a21ca709c1411e922cb4865806318f2042c12880289c230ffc1e784330b1238443578804872b12441ca4cf39fca21dc2cf91590dda400a18ac5af062931c621a8c7901661b72200c4011c6638ea322c0c304b202cc2158c710c89330671b8cc11cae33cc7a98e129ceb36cc73a8da497d70a0c12d8259018a10ac5f58f1d1b452fae142821d06d230ec3788c870dda0caa402d321197e17242b28804942b4b7450a462f97d618ba708c3ff04b210ac9908beb114232fc7088e75094218bc6da51bb803a46ea723ce470cbe392a356c5b90d593bce2988ef2a3d7050461b8d5f0df24e7c9164a7d80861cf252bca6714fa0bcc52b4c5f98be0eb2897c56d225d47961079188a3c707540f18162a083074c82051dfa81625528eec3bf00c5296652c84d50155475e81c81608ef71dec0554e3d9b6a122c6d5429385263e226a3d01f184a1b6a6a0cd471a82129471e51d3a4224c8271ad3211c6a32fa8e3d2410869471637f8216914322846d651c38bce037c13c5095a12a085a8dec3ad10d2196a8ddc01b030a23628dcd2891f8146d6018806a9cc315842b28e609a8f12842518d46a36316241ea51a9916a16d42dc846ca34f43d41ea42a58fba0a928cec589079d466e29a8dae9aa7354c80f4c0f981e33ea8cac8d9210d4646843801d1d3d462633c86732311462e7898ed9098e13242c3923ca3130e142ff88b8a3034f2c1128589044e05249b548a1914232ca8adc72322b545f63ee82a2a2bf467c7a84f558e42456a6abd0ff1e724e925b6c33b068e2db26a8c7df08912e662328954948314442878a4096b732141954a15942a2d6c19f8b9893d727ac7aa8af09a9b355c6a8849f1a9944f633d85ff22bd43a61ae90030a5131f687f90e8946f31f460244ed887210cc27689008f8744f451b87c31715400e63682572749347608d90029a0b3474682513da27a28da74ccbb304b9341e2308453132934166838e99083a3412560c48b094a34ca4e7cac112b5221e4438996936f273c22c8465136d2ed68ec8bb495f70f6c57d51799bd634d424c8df8a2eb1a043c988b4a2df153c7ea86daa2db501c2fa4b7796ee2bb44f483451611457e3568bf2a29f07640e881e1112206da8a6cdd5055e364289fcdd51b9a122c6e54e678942122c73348a7a87a229a5bbd13f16ee0d1c504513f868251a26a4c4a30912352289bcd2b225b128c6db4a15a5ba285288bc5e72575444e2cf844ca21338a4219510782de1382880c3b907c6085a7ccc1d91f31068e0d681a303d52fd60c084fa82f705ec5fa50fd90b213da87ad4290b11362e37c8c70939f273c22d8bca8fbb04343ee4d7b9af6362a879c6c30c6d43b6903855527d943ae95b860514c304440868a61053d0fee5fb83fa843f15d410f50e9a3f20d72873c5b30b6e11bc9e850e5803214a276ec71d1db9434694585fe97ef16cc5fb50c79466119449b4fc786aa3f1a85fd3e507f942ee4a0846514b542e623b9402a1632a6c232894c8f374a8c3cd50af8d4218da853c90123ea1e327b6c4271dd12e7e1ed8af08e57020c39549a99eda26a422d8b9e961f118422f895292db2c3c232845912d942860848ec2a13f2c2c22c8b18a12f1b0c81050798d824082837c78d1889417e22584492152074c0f091fca0b316e42da8bf2a0a7119422c92c513294126582846512d5357e8378d5e98af0dac62b479b8f360eb2689cd130312) (ReplayFast.packedGroup 6 0x26257ad0e325192bce4538bd095cb42a44d44ae189aa2c024e6c1db11da112a4e1c44d0b12482a4dac7df1e05115622a846308ae2f2222ac9cd08aa26d24d7c9af08c6115c5e149af938611544d74ad7891a129473d49ed95ca27b457947cd95c22bd456b87cd15e5345e8d181791a2d471e8e38ec500c54936085890a9807300c1875247834e0674029524386922a4a920cfcf12d948fe43f844ea4770da414e523983023b5a632c02910fe31924cac99513390c861ae8369064148de3f681b690bb21fc42e844aa46708748c2885ca37746ec114432183d60c841d65203864a38aa157cd97055e37c242ac8551659309e9018c26848b091414f5209852e482282fd15720bd183614e860d065d4846047805b80b603825a2cc850659177e22785df168938f690882cf02d535a671e802896db24b423289ee93b335a44ec4a0596da291c19e8a04a45f2abc28b89dca38f008c8e38e489b3b36746e182af1c01399e23e8d548723399c1c84c639f221cf4631813299131e4c6444d0f837a343c793522d806200dc6505229975213545d15223815e488605f8028a43b02bc05f921183f61e0445d520fa1a218d2578c33513a528365788b5306762832601cc030259482e225844901ba4c1a68bcfc92346154447d49b391b20b8468b49a9936626a2904cc0b1d21155e0ed81d3036d132e7da86fd09950c9e16e82df064e155c0f5520386ce0da41024f69868e480a6b1d28f1ed12d7685582af2142358c1198d9c93cb27946e14881a31622024f2cdbf0cbe371a102cb5d13ca009c102499588b211944ca4b5d804e2d744f25203867a274a7e7c9b70c3642d2587cb0f1f9d21fe06c887e969f2bb4504833b169d47fe0c48d38926b116449a412d825a0c3a46bc08311ad47ce453896ca3e312242508df0a3df37ac24a8df880e701cc14e515993060a22813d2090ace409a829cd9d1ac608cc65341a98352067c0f54ebda4ba44ac7894c899fba13a4644853a9cd70ce48444e699cd2414c6cd4e699cd239aa74bc60d21c50c9e0f5832722f93a4616982ee9d1b1a7ca224b8b81d2335229dc7931f91123e247853a963b3af41444b17963a140c58b4b65a4722e2c19a8b64891f3a4424784a71d19123e748848f1d2d2c9e27f850f164d414e829849b093a3752736c279051139a6734849b093a39b2734ce81094e39a27c0c1fb22b13a9ea028f13061d3a8e58a8f81213d132e0a084cb186f1ba461b4b8389aa2e0a74dced907a514ee751853b1d3612247534e6b9cfa3a142508e6aa2c305e427a4d9fa2c2367a8e9c6a1111130de37886f9186d471e0de81750f01466e31c82a102760572895d12b259145660df8d0f23d144ae8cf8f949b37366c6e04d9f844e31746cf8530a15732ec70082331af1428665d82af194d375e96491fb1f29365669c82b91c0135b66b68d951bae1cc46f04d9b9b3637f284acdbf20a737e41578d98a0931bc437c86fd186d298653082a0a04b42a476c91c28817337c6e6840b1bc53e8631a906b0ca60bba75ed1c31db23af2746c4911d19238e471912a97a33e148244885910a2f427c2c45f28393d4e9ea8c349e9326dc4b69053068e3f5a79ed0471db20f32798c1ab0342211a5e2cbc50b8d23e611385310d4223e2648c5470a9e15448f48c9091f3084c60b8227044a3174298801b003a23e211ac2351bf53c8e52789d1066e294271bce3711193b5e42c84fa976f2a7c5db80aa85f70bec54b4d218cc619946904ea187da300a73acd011eb622aa2e2c70f0ccd170e2e185c50181396618b86d09caf013c0f5808f005138f616780629c77300c7ad480b9016172271bc0bf015e0b3c7e64e358a220f6a0f4c1e916a122de04788b69c5f3b0c3bd40c18b864252058c0c101620b3a715c1090f6130e62a78c389c271fec750486f850a08742eb85d910dd384638f8285043a18ac31685150be91ab619286ac9a0f4e9429248f78e3e0a1410e88f70f6133ce0d88fa09983251ca18895698e34b1496b893097d716bc8c14bc59e460e725a8c45b16a1271e871919f138d29560188ca89283295422d89409773076c0314a8984fe162207ec0fd07ad2a163cf80c694f309fc11449199232396250ac7a9002a14fa4e2c79308f9104e2098ed691a736441558dd4900b32ec1558ca68e733a0473484951ced19163e184d71429171612782168b57341c39c43958aca17141cf43758b560dd207ec28304fe0a142d085a502c203f440283950c8a45ac81c88d311563dcc9e5838b1a05234e14281610506169407e8805072a19148b5827f079e16248e98f728c8b0a0c2d280fd100a058413f88d300861912469c3950506169407e880502c2168413f8285043a0f3c2c488ab027e4004176902502124a7243bc43108250e560b085a1072a40e42d280fd072a21dc2f890411e060a0c4028285079e23448a284111ee521de141827f279622aa1cac2830b4a03f41ca88059d9e22aa1cac39502c209fc02180fd0b4a0a0c322c8ab026604fc00e8109210e0b9a317c30311a510c622d862f09ae13445e2441389ae13444e2439581fa16942d085f1050609fc142821d079e10cc21785890c8a22aa07ec1610b3616942d085f10be60a0c2c680fd08620e546799039050a0f3c4028413151a29e44a48711206e1e5440b845b150a0edc544864109aa)) (q (ReplayFast.packedGroup 6 0x804056815d00861ee47c8908702660094015867f02163a9c53e80ef01aa034408382f1051e2d1412e909925dd0a3e069859d002e0f2c7e282010ad602b40ae8043026600947c8908714fa03bc06a87b920720ffc08c828525ee0a041e2833304ae05ec1ae884f269a201c27e8427051e3a8c1d584d1161a116458f43ab87b61f32147c3ab0b6217a429b92c320b61e543cb877f0eae0a3c51489e1072627da147c28f0e6a2d7a2f4c4d10a6e28a42f48169051e2d9a2f4cb8d08b22dea1d5ceb50756134443e43ab87564b3a015d3d11805005e03d820111660a0410080ad02ba35ac10080d3079e17a4056815d0cfe19dc2be8285253a3a9c085801725c64bf44144017840203d406880c91efe17a406985a30cfe19dc7e283cf0afa0a143cd8411002e2b645298b0515663dac5764017850a034c1e785e9040203d47bf867701a2168c2be867f0f36104498b80ad02ba4a74753810b026600ac00b8fc51e7242047ac872504ae4bbc4868eed1cd11c96208908102ca168c2be8285185a09741ae86af070a4a2c9248fdd0b52136c3928f251972339446b8de68e4b05946e48dd3119a36022f4c20101a60f3c056815d233a17a468a80f48bd30804056815d1f220c3c14293d10afa3d640ed80d501de23442f490f71d4e19643c192c91e760a14178872521f20d44828823f17661b5c52484fd262e51c409492309a87350c6a2465785ce195c7e140d380f6034a63ac56f18e935ae0778d1481a7080406988b3815a058a069c20107ae02b40ae804325d60f5413e8589015a080407a80d31efe0f5c0ae804301a212fc87b9081050204cc187810b282e3a9c6b592bb0a8e153c2a887a9255a2fcc31b90970d8222ca956d0212392232c95640ad827604f405692e4a5ef058c33e81371eb14bd6343942d0c6d4bce45c86c108d94ab6956825ca43f466492a8233243e42aa978d1f1227d43de92e90f707854bbe2ce92f508dd24360118fcb121a3962345c0490d154bae077873c9167097421a91d11166455a1d5c45907554ba62938d04a0a314748284adb95b60bfc17a8b34a5731a845d04c81a572380a0b2cc8102c94b76106806100514b667f48a50a5af467c68b8528a59f29fc80989daa5971b5c8029300a5872de422c8b86846b08d46d741378a8e04da925c69f249531061388c40a57f3fa457b52b18c0a482a73fc30720023d6c37486091cfe0e0a957c32316f923fe20488fe80e31cfc03851b585e60c045a6491d923a2b72345d1b500621a2a950d4111b854a762be8d6aa52f081497f477398fa50ca056c77301594a563329296a527157c6ff85631c01157e2af855d1c051836306919aa5231bdc368409383d61f74049528d83b20d74198820f25130934167528583c2045c43f4bb989f62ee45fa4c3b987638aa8ced08f233932965708ca49c3f387c1e74485907e25820ebc1d724be12124d9cf3b05be4e92169c21d05a626cc1774ae195c202aa93cc5f317ed2e4e4cd8503134128465088b92a4ef01e4014523b8e1e2722617c5d9185d0c466628310a4571204247514da12a18e45ae4defa29a36da6b7c3b71aa126564ca84652455241691d890496172c2c22d896e828f1be492e82ef028e501a658cdef1ade32c2938c08701c149be3c991bc96d730b41ae498f96d611944c7526da11a324488a526b80ee22ea934c4d5134d40ce33e9032902700644258812a467045c0e7815ea0bb008454982548e0b122469946b78e0a1ada076c1f520ba03b2478c329181623c24d6c45308c226b28d0c1fb117544c67d68bcca1b704bc2124afd88b62bf213ac27517a93a0646883ce9cef40d481544999d0239dc24c8d4a973b116c26a8b9ca173118449e4235846a32d25aaced70a5124a613c892911b52c9e1dc8fd0949f293c52f833914a1283e507833b16a92c5e3bd8dbe8a272c9c58b45018a02144c5eb50a3939647a47615031a146272a775d1452465271e77b89c68127024c818417b804a05ea235c41d08d5037606e90da877b19541de4edd86ce3b7268bc34d226105160a290b8897f084425f4913843a0a144894895843a0a1444a4ceb90b233aa23cc54b08f131e637c8c78919300fc464485f866a217a401c1f11005314e26b8eea98530d9c6144c1985e23062520ca4123413086629846518412f9651e8c64948f345c2a58fc8947f2f945238503147d3f5e4e586391d8528f61dd923e925f24bc2328a02926b3f5c23289351fad24e651e851109fe24e2933d30b1fa5496e42881bc97cb145c2828be49d2f042431c8e97053931a69ee8c68a227444c8e14b7396e64b2a634cfad07a64414634520b85420a7c0888fbca09347a431c813f10493da62a88653251139ee03b88529ce7053403b87ad051110961098c170849272e73982b5856a272c69542b5856a0acc69e4e739b4636d415c8d289cdf01e4723c0770051390e374904894ef3da453b833b13bd385e12391e88eb71d6c1eb4e0983ee49aa6b1c2a115260a7a5e5ce471c852f2672f8e550cbe396a5e1c2d5051125f618282fd12f92df63ee829c96bb36fc93c8d3494574924263499196ba4bfa1dec3bd098d24f696c92cf13220cdc49e44639ac602aa22bc46308ae2f2c515834516f92b065608df1091a34f2580ce6f1ce6385c0428e088bc70ee42f1844890f303a443c409982ea) (q (ReplayFast.packedGroup 6 0x27f419a89e895c70cdc1a08ae2968b3ee4a10906e898f30dc2634b0d824e16ac182920c95b70c1c144453781d214da4e8c9d1068e0d1452849d193a20d0c4ea487d861e30f4406cf9524b91dd6374872302591d6e46c93628b3f00dc01a8ccc83ff09a414441fda1c2162496641dd8d3a1dd205cc0b91e6106a607e8288815b02b40d4856d101906a60d480ad0ada0d6c011887d037e155c7cc87a904ba004c01e91e103fe20941ad81fd03ba06fc363825d0b3e21f402280230c7e21844d4463f8ed249f22cfc6050bfe2d04136927c83ff15b4781844d0fbe49f43028b40835302b42b6804506b6008c81a8043018a148c31f90b31d8a3b440d48b41086a09742dd809722ae09a40ff83c70b3e38f48e8459fa06a148c62a93a925aa42da0ffc44f0b1647449d48fe48353181482440ad86b61b5c7a6875b2072152402181ff04ba4c3c0228861035207840f38a6d16820424056859e83530d6c36b8f4d0eb640e42a381ff04ba478498780451e0606a40a688e180be0f520d4c6d703523b1c948475b86b64c3c0ff8f4d04ba155c36b91e1008a3c0c430857d802e26a20ffc35b0dae06c47a680b9008a34649878f4f101a15247a889a901ff112478183c7212101d609790c0808b0d6c0228075034a03fc05c80bf0afa454405780c50046237416792f680eb0d6c02280bf0afa02bc01180750cfa248203ac35b01fe01d402280b90afa45442b4802327a24a047fc88e103fe1d6a2efc5df1eb907fe05f835b004607fc0dd807710a107fe05c81d303fe295e12c8e6c8afb0d6c07f8045017202fc36b81b1004602bc167883f018a3d3c9e88f51261e4ebc1e4857c93ef1ba4866457d889226a2022c017008a0d6c2be85690dae09742a480ff004645442cf81a913ee092409882ce93ef01141ad857d0ad21b5c07f91510a9209742cf81a90512053c1ac459f84d6295a022c35b008a07ec03c8e7a808b0d6c2be85491f3209742a38075008a2f340bb8023039e2144793826902d6387a2bec59f0afa055c07f857d0b3e005c1ad802306b239ca2bec0ff13ee169c2be8075079d295e5368d17051127de07f801722a20d6c01189f706b60974011862b2351292656d8a568b3f0d6c2cf883f0cfa245241fc02313ed167e1ad8f990aae40f443e807501fe008c2d38ff901a2167c2be804500c621445e6459f8792005c9e885a70da615ec5a28fd107ea10447f141dd83ba3f6203ac56b101a0f2c2cf835901fe0d6c1e2825d00ea0a241258249215220fc44648e18d8e1b042ff91c4907f15ac406835b004640e402185231e9a10d447091d1216e315203ac07503fa148c8a0459f86b6008c2cf87190cfa213c368459f8ad620341ad859f04b9203606280bf0f51167e07f83cb06b6096406886ad228244c207fc35b00461c6c41f86d51fde167c07f9135079644c207fc35b004620fc7f785a10b4a434c141871b06b6008c07f8a4918ae0c3a2cfc71b06b6008c586883f0daa3fbc2d085a525b60a0c81c81b104ba17c413f859f16be20341e4844896bf3b941b5830f01f92c362918b0c968b493c7334b0d86b6008c38d883f0da91d3e0ee874f01362f32406c3cb211e0a0c38d828506b603fc797830f14920dac0fd813f02ae3fc441481eb101a1bc432990cf1fdd292607f8283050a0d6c01186f90e02177446b930f0bb6175c2ec8019061e04fc0fd8a49034202fc0578f3105a600748e6825921f129260fd813f06b6177438086f30df203fc12e91fd0df640ac92840ff8e364b6c141828506b6008c58687010c7e177446b930f0bb6175c2ec932b09fa00645a2825d047e10447b98a4901fe353c09485aa968b0a140d581a1017e02bc07e882918012c3643085a110c21c6c141835b0046166c18b8b4518ae2c325a2c71b06b6008c430859b1cb216948694b0d8e36008c72c80191dca22ac6114b058a9e152486989248d3727145f441c9a2363f7434d86ce832b0724072819495b300ec0af47059b5e4cbc6fd4665a81a19943318e00892b1fec2474327864e2982239c54b0a8e31ba1d0c3a109461c121d0cdcb091a34b2001c5f9001a000c24a847307412ace79c90ff2095294e0a78f98825705bc80340f98bf603e40954a298e26495a50bce8107ad13b627684331ebe0eb24fbc84f1741278687286730cf22fda486c68525010a1e01a8287213523ae76a8e391c9e122472a48d78dd63b6a468c62727dd22ce30c928324a522561d682df1111223e3fd8fc9021e057a43ec523037d20a602880e08e6b076c942472585c6089a37bc3db14fd1ab629186d6872b360c1ca45f79b160bba0c6c5f7031a344a2fbcd4b19fa062c73e45e98e324c3c8e98ba08b0b3d9483241fd83fa4dfa2c0c58125f914de2f78a1688b3376c6ba8d87010a3792147d2390a49080637686ad075903d63678ff5176901ee7508d8a805713142c286070cb5005e03d8017017200aa077c78102bd034e0ce83b281a31b4c86740cf9682341a056c1b30bee06a2015c017005604bc09882011efe23ac067889508b2223a015c0170172080484880f4802f01ec0158201002e078c0f3828501ea096c97b86ef0dee1b44613402b80f6005c0f3820101ea478c9ee802b223202f473b402b802e45948f14025a5e247bc89f401784fa034c00b83cb040202b40b180d3050a005c2b583cb0502) (ReplayFast.packedGroup 6 0x3172280c50110cd231616082bd02324572161c2c505860bc44624d8386d619642994d81862e1b525a7c6f324264a6c8fa46298c0a18a2241c4830f52004c00a90ec9547005c46e4a3d8806379248dc25b1a3111e62aa847891931bf446447b3a2d22a8a31fc023169d159e1c687b28a1316d448d40038ace000a107c20f0c7d04ae284812a8a1b080c73f401f803e28f2280c50d0a01237637e88dc95c71be45714d7580b24f826b9c34d27ad30be2cd8c2e84eb016413a41f983f2005c7044d6b83f6471a6afc5692311352e8c88fc09a8b008c904485d80722172440c58711012f162b28bc48863083c72b40e381c610c2060c0230181170e01185c299230da46b94c7f8ada31fa63dcc7b1abd11e62ac8478947b004451e45538aa6324268dc0231cb12d6e0118b5a9a2715a48f24d078d26140c26f4cfda73225dc1f18e430b423402552c51f018a3f1a541c21707ce321a538c02303f6496a534c4d514d22a943bb8a7094bf1cfc435449380863b8a248cded092234f42498df0892312442558d3293bf3ab46d149d193a22a0c52f834113bd22be0fd88ae999b1a24390828898df1c7c8b64c698506298a62ac17907c223ec1dc88c28fff3ee4a1085bc8f5700cc092c39d0f4e1d44143800d024910f62f7843d22aa0a443ff472d80ca05821d7d27921cd0a462b987ab0e5a0ebc26a8590801f0a440074c3d8ad63c5a60bc52d0a52109c039cf39048a02dc0394b298426305c8a2805900ba2ca261bc0e9196930b603188f2984f076c0e981b88f67082c8b345e18f66486a0eec5e103b91bf637e8c0186da0d9c5f446fd9a1a169468693490796478c8b48c1704261bf41b3812c97d3005c14448d19aba085a3a7c31109010e8600b821d2439033e00b939a80eb0e841ad80b103f6510c9ea80751faa48649d7407581620c3400b82890742095c8a880cf06b64ed49ea874f010e07eca2191272386234403a8e21152707ec00b821d00f201dc0a881a3115d01d600b821d03c2424406d80d700ea49da468c08703f6005c10e89ab18d201e403b8151115e068c1398bf309d244f23a7c25b0743005c0fd80b1043a3fc4044829b226a031405f82cf0e9e2ca44d4817f802e0c340bf429b83f6005c10e8bcd21de39bc7d641bf92d2119457b408983f6005c10e81bb037e3eb404481730072391a0f3c3a1284d02c600b821d03f6057c0b08079059e3fc40fd815f02c2033c34394212886005c10e8079059e07841aa80af04ae0a6c4168f3d01623ba2067c017043a07ec0f3867d02be058403c83cb0b3a510c91e81e3019e2a4c48a91f706aa095c14491c3105a23444b68fd3132a308417f8d429527005c10e81fb03ce19f40af816100f202bc16741e7802e08740f393af027a48740f393af02c217341868017051220940fd80cf2886021c9ee8b7d0cee4ec42d1821d23ee453c37987690c221edc484c51f135120968e185e704b2453a0f3c0cf03f6510c82381e7002e087448481fb00ee01e4677868527a60a6e00b8289049209e20f3c017043a01e403b885103f605448a881ea819f005c647830d019e05fe06f8288819f07ec0ed81e72122014c00b821d00f2021ca218c8f061a033c01481e107924d1433f859d0b460384139846f10b21a6a067c0d70511021e0fd8017043a0da40bb80872886033c14d815d104a057c02985a50b4632142ce807908de2a4c16a802910fe1884945817e95270d3c54940b1802e0874058842723ed0a6e043829a819f07ec04380cf0b33057c14dc1fb002e08741a792511fe202fc16740cf8536005c0fd8087019e0544412859902ee0d3c5f48d0703750a6e00b81fb010e033c0bb836900a60874600829b069e49447f8922098030d3c0fd808702ee06dc600902122f530060fd8177010e27ec067801728860a840dd802102a220942cc8be91802467c2924c0186d20c941238bf3105222a622383cc8b330da410e871906a61a8484e808f0da241845f988431051033e04393af027a07ec00b821d243a4942043c0cf010e053c0988017043a04bc0bb882505aa0c341a78599065a22a414449c79e56020c891459986160c340ab81fb002e466c76986090d021c7c14440cf810e053c4128131025e0b541868369002e087433b82890b321bea043c131025e05dc1b481fb019e094c4e38703010e0d3c76249c7907a3b3c1a78328907b07ec1b48177025e04c41268253802e087430a883c819f04c40978177002e08740d989c7019e0ca4600832d1da61a141298be5184d094e0d881b3026204bc0bb836903f6005c10e82d504a648dc41e4c2783660ca409881fb002e087460592890db1302e00b9041011e20a2600c3690de63ee4a2a86a525e50ca60bb8e970651271e098812f02ee0da40fd8017043a4d5476788e711b20b5443f8bd5211e3ee487140cf836604c409781fb002e0874067887f0db20b3c60581b306d23b4c1508e970d0a15442a58609012e3002067c21d03660da44e380cf1da60a8474b86850aa2152c3048c01870a3002477ced311dd300679c832522c52fa61a78ffe976b346c6d24bb38516406a48dc26d0af120ee19382dd123620ea193c6ed064d2d9e2f78db096bf272c0554b4f91e63ef2392c6f10dd214c43924ae38dd20b7c48249c98e220c144e449fd802e119449948718e3221c24f4cb4f15c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53c0aa879e967f03c477540b98356068402980b895c31a545ab4051967e005c0288bf90b4a01441aa825b15c23dca5fcc35505112b86570923480a32cfc178801715c22fe41e4807900a2237474c4bf9967e005c10e82f103f62fe47b9915b06b20e0c36986e90dce0f2403c807719862cb446e8c0114e2241c7e4916297f30bc47aa8bf9167f005c17881fb167e237448a825d029a22dc6c048dd91ba02fc6004b3f95c20bc459f8ae1030e0bc412d9309176a37446c0807d050d36061788017043a330e03c80770f02248259fc25b158525fe4bf8465167d3256057892095c30f2c99b803d002e0f1c1788051135234047878f5b165a049c18182fd15c211844b24051843a01dc42880511fc21c0c14483551801308e81986c91845322e661841d193d2b5e669841d1b6512666958ad70931274e4e98d2a95b30a74645829e95a332541d641b784ae096481181b6959f415c9d74acd8022006c9354acb83f6005c10e8ff1117526be22a84d3135d2b1e00b821d05aa09245634ac9979a05d414d40ef802e0874098814d09c501460fd8017043a078402880d901dd2b1e16781ea958739ec5da495f828207ec2718ad91ec5105e5668417002e257ca2e845b158d292e2d285451ca5105e5668417002e257c5618d81002e40dc3cb87e91496257c0fa8acd159e146422d8ac70bb633f4564864109aa374c4e484fd0b1a17d44308ae915a2140c5654d81959a105c6c08ace959b2b3400b846512bd361e48388629b030c145254bef96322fbc5ec4a27926e116c51346698e2219a46c3458ba166162c6c0490598ae241273bc5631b692ade2ed8ab69ba339dc6694bb5976a374273dd40f1cee108c6ffcdff046235da73bcce30462333a32dc65b07590b8667191ff1b8507560ea82e0943f075450f42a583aa0a92129c1d504a52a4e0ea8a92875f07541d7483b83aa20ea517c1d5145d241e0ea89069ce7075492340b983aa02e245bc1d5116d1a6e0ea869a93c307544f044ed83aa13b2263c1d5098d2d160ea8b448eb707543ad4a1583aa28522f4c1d50bd122560ea8894864f07541934e7183aa483a069c1d501a5317e0ea8c5e9cdb07549574a7d83aa29f268ac1d51a2931060ea8c4096fb07545be4c3b83aa30ea733c1d524dd075e0ea81d685a70754169409383aa024a542c1d5150939660ea91ba8a77075429d4c8983aa3222631c1d518c538ae0ea8e2a938b07544e2443183aa10c263fc1d518fd395e0ea8ef29cab07548f54e4f83aa46f2723c1d52279357e0ea8d5e98cf07546334e3d83aa45f2689c1d51a250fee0ea83fa8fbb07543ee41a383aa068a71cc1d520b130560ea8c148f3707543cd4bf783aa2fda70fc1d521a1385e0ea906e9c1307548ba4cef83aa33ba362c1d50d8931160ea8c4497e707545f94c5d83aa317256ac1d515a929760ea8a5c91b3075446c404f83aa013a434c1d510d118860ea8620913f075444f489983aa2262444c1d51111211e0ea884690830754420453f83aa14fa3f6c1d50fd91ede0ea87b68f6307543d8479f83aa1e7a3c9c1d50f2517fe0ea85fe95f3075457c473d83aa1cf23e0c1d50f811c0e0ea87028dff075437f46fb83aa1bea376c1d50dd9189e0ea86268c2b075430a405383aa014a299c1d50a6511be0ea846e870b07541c2446d83aa11b2207c1d5081d0ece0ea83b2820b075408243ad83aa0eb20f5c1d503d53806135929e9bf709c49924bd784fe423a520c52908562fd2254ca410a0a144428b8bd6894f12a42534d0d83aa22dc12a4c83a4164012621c0131df930ae01d87b891ef075451792d084030554615825711ee075433f846f1c561a840ea810915c61ecc71589b3040123de615867f1886055c12c825702122b8c47b85091efe4562615c10915c630ac00b8c8318862b6c0ea85f124061bea641c0170be60e043698e17051130ae6158381061d23de0ea85f111ed310e0ea824704da38aa615c6390f6617c43694c2383aa320c36190329327005c4c944e383aa07ec2714c1b937e11945ec49b5a20226d2600c017043a3a4a55fc4a1094634f24fdc85113f5290e0fd88528f571ddc52144218842062c3d54a639f021ee252bce7121191c062b2840922961faa37ec1d51dc9129e2538d3c8ddf15ac3d4448384e2421a159c2a70566349a22bc56b20a9105e1418abe86cf19947578dac817b02f4102833306ce097205ec417017a3d2220bcb77002e115c6384369802e031a1b3c247049e15e20f1d15f04b907561b386fd06d2078c0ea9133082d0dae00b8a5686cf0da438086ef06ce0f141e3917686cf120c1b5836707aa45cc2d2830f23c5120e1b483cb082f3434600436d884e120a1b4c01706d21c0437785f522a10da61b6836717f2306c611841726920da41b5836d06ce48d412e8ea514c5306e1b5836d06ce0c3c5fcc017223d105e615934917f2105c01a836d06ce005c14482570bd6306c6218df18b5e2f126f6d1492329379e36086c70a6137962bf91b89bb7083428a85dd1ed23c1a46ac71f211521ae43f844a8e7f0124435865f0e7e08cc46a4dd389aa4cca47fc56511fd372e9878860820317bc07481009b9314a421a4d8783e230c2603cc05180e28dc2548eaa93a73ebc252849f1d0910f62ae843c8e83274c7d48a0280d703a401687410e8e3ccc03542e185c2) (ReplayFast.packedGroup 6 0x235c2248d5a93a7008c12e88b700523c4482e8b0904d204b2452c07702ae0f1c00b83cb007a2f1c4e988a4981b0a0c18749d39b9630344538bd112da2c541d189d3074e4c3c07f4c0d8e9e126461090a905120e041838d171e8e22225e3c0ab114e2d74188874f0826126460d90df08c214d4a248ba9084e3702452c8a51a022cb45e388a7162d2f1e6808b2d0e9e12646df8dc70ef6186c44248a585d6229c5ae83110e9e1264989888485d7008c5e8896d162a0e8c900849913a63c5c1d38029148630346a8421980ee0f1c1e5803d0432340478782eb0ada18d4319860510c2376c71642eb80462f1c5af8153029a350c0148133015e22dc12e421980ee0f1c00b83cb007a008c10c8e53114a26a41d18e7921a604dc31a81c11faa4fec30282ea9cf32f1c85a48a580ee0f1c00b83cb007a42a44528a569ca73a2c7298b0f114b008c90090a900520b3c14488a5040618cc0af8bc71a85086603b83c7002e0f2c01e8687130615b477482892152394c3438b4504d21ba438c825d25ea4f5405982191fa9394e7458fd29c5b3a2c6808b2d071636fa6adc017126a39e46104b5f978e1a1c5af4d4b87c635426a1c10927c534d650e868699d334ac6d182a91b1d24560b08023122a00e44904c9388e63fe2635c13f24093196496897912ce498c4584b0984f642b2413c07700f223ca3d2c63324c634f23b4c6e90de21be487187b0833308743b481988a6f00b42ae85368ed70d741028da2834f09a46be825f1b66090c3b587a5104e36941e58fbb195106960d2825d033a069c0f54b03806e485a576caed161238b45814be79df60f7a57dd1f71f99273e388870b17cd1ebe25287ae8c33186430f8afa92bb25744e74c2389e647e430b4c15822649ca18fc3ad063e1ec25fdce5313950ae615c8d3a9447162498c497da3be25f45114baf8c323aaa3cdd0a920bd004638f85f50bb234044b08fbf23260f5c1ea8ee90ada40d44d580110026010480b879b18de1814a01916303b207440dc88ca96af092c1444a2392aa267c17c898681df03bc5214a21a77a3ca250ec3cb02c1286e20a8df0943349ec6494a099d2633da459c4d711650b96172852c93fb19d4749862b0c5a1da24ebc67317ee36024e4c03500623272499c6c10d8e0eb21bcc9fd1446286c4eb8379143a19041428933144228245ab845b1432176c1ed81f7139216344308a2494370de450e8a2309a6286a5abc9fd175e2d5c5114baf850628221bcca2106f1288e4fe8baf143251745114baf850a116c49943799412005c499814106f2275c22d8a192702288c0948a1a94430a0c4fe466f84060c3478d8c6a86f3275c1bc82f1060a288c39989fc86f3005c49981f50282116c50c938112ee1c5c511863b06f21e5440b84650a6a2884337858d1a012d5e18289d693fb27f45104a5187b62942487c1cf121d271691484d709a22eba0a1c47f1ef6271400e8143260e0bba59cc25723852cc63cf825c960b080c09f918c8e7f08cc39f4af189ee3c2c9ea885891c740d402186050f72148c9f946298c52238a464cc151aa91f663ec8603249d06960d288c894df089c6a58ce88d071a0c598864f1cc9294e749863293ab34d42568df891bb05bc0e64421850a08746324407807e2d5a172cb390a510b7667591aa83533c8c0d489d5067629ba0d4c34115e106663ef8828821b06a430283510546043400e8021053e0d5c0cc86c90d86084417286f9260a0bb416e83d7219e226461142dd802e0b7450f42e584b618141a882a300420a7c7ca86cd288e473c1ab86c90d8608443c68e931cfe225458282e520764c2421b84071ee6350c54387051ba22ed42108d288353096c3668605042215b41a882a3053e511c00a80210c6a3ba40d484348f5b10d43d4469d87d610d2298c96d216a0c044ca45198a6208a20d4c6c90d861e3442190a682e70d6c30281a9053e0a8c0a18173003a00848e781fb11ce06ec36386c123aa07ec0af82dd912a09cc14485db01c106a60bb909d0a3215b430282110d3a042416e835903f64124047826b0c2a06a216ec69d02123b4c0bb909d0a3215b42b4815502ae0b74098843107a51a760bb909d04b22f3228cc06320d51456142821d0a290fee774801522e10f06027941680c70d6c03141dd84be14643b44063810e018c0ee83c11229083e107825c8783077403180230c5a09740fd812f02620f0442590b304a2067c12943c180c60114315862d25e90776031862b0c5a07740d890b3008a4bd20eec06303ba088e0118e3683bb018c07880c511b9018e33e86750e323d5c011801700c602fc05780c51c22096416783fb273607745fd80190d823e5c3d68d5a80c707ec00b867514a6018c9cd85331a1a0972031ca53015a07ec00b86750e323d5c011862b0c5a1da413f83ad070a1b0434e886d1d8a06f40ab87ad02ea088c031903b078210dc4d4427784ee04b23d6c14f0f593a4e36486c307593a0601e8ee89cff11b437e4d5b971e138a646c4bf1ef1301e09884e284ef09dc72b4c05a08e323251bc13f09c5129e51b8c05180e129c6ad46e38b1e314a1b1c13906c61f9c3f187cf0e6e49943714e7b829e05544644e53864e229a6c0c5690bfe085a60fc2032209300656a813110fd298e8e786050f72298c1a980870c652fe62ae8c1e8ac315841cf4b57818e)) (q (ReplayFast.packedGroup 6 0x7ec16a92e11066239c3528a60884b0d3c097883d04ba0ca42128768973b40a47ad4b4198220bb24dfcaf706722b9a488c96f137e0c044cb4769825e40043b48f5a82d704bc0988017043a21fc0b584e2831f063c60c8dac91ef177446d48e38676238a354c6a9122110862ed842084470d6c111414982924772078c0f111ed07560ec81d4952f151c54b44798ca211e21a9c3531681273e69f8bc68e2b1c544e746718ada19c2284c5f10a112a060ed8a80803f007400f4727850a1c9a541c01704391ab635692ca85a70b4c7bc44e789ce2a0a5ccc3ff25d12c9e1088c3a83af1e4c0eb4aaf82ae49b2555ced11ad52aa628f8c54953b11845ce4a2b8df228aa478cdff1b6506560f781948caf04fc32b4023804623c254bc551164d2a363298d4481a705540694a81839e39b253ac1891ba10ade15582b71a4d27ee1f089c2846334a469c82311a450aa669e8da10552313a279c4f30951277613f911492ab2d9c6d9489783a2078471e46ff8406017c0b1433786f60b4666989fb19cd0a061688337245e2abc4ee86ff05022a0466e8bbb1a322aa2140c28112aa11941418aaa8dff2a342308cd6866f337416889dd153a14441418a81050a25542308337151916f62e188271f450b461688aaf002e25545cc846115562a341418a81153a143c2de86fe85a30b4413f8aab04fa2e62168c01703f6011444b82890e360b4454684531f7e2a5a44bc2830e3a2aac168845f15191bfe54e850f19f916f619b8aaf068602aa19bccfd06661c6c1428955112e116c54b84850bb63efc36a8fef0dfe148c6c089dd07c60cdc2de824f14e933f67f4828512aa116c54b889719fa0e2a5ddc16f0e2e0a144aa81f7068a1c2c7f48bbb094a2a7268cc28512aa346455783451fd2116c54b85db07c211241db838a9a330a144aa851d0d3e2adc22d8a9699bb2aac2328cd7802e25525a0cb41050a05cc76f44cf99ae0a0c7b98dad19ae33741e283c715120a144e2930b099d337614283670ad60f2c8eb4c69a0823f821b3c3d5078e335c1b38d01165a271466b8d011b5a31a46fd85f50e463dca634cdad19ae3d6c634436799ae41b474083668fff2d5c3ff4cd79a32337481a856d19ae058268cccdd206a287266ecd3500861bbc343418d831a0de266bc3c7102133463788e7f13ed333612d8092995b36b42518d289823400432991e8923b247459b8af705ee2e5248ed1b512390dde1bb9063139d146636186c9188a310428c45b58b6a16e423749fb85563342409c7190d8618b440949c99a2e3b4c9dc488f87460f32435c59b1de1182630486fa8fb30ccc8628204834f069c66946379a8236b22fcc5f11b01035606a8447043a17fc1c2863688e317e424584b908e11d2695a821d10d51a064e48cad005a335a175c7491b9d04861f1884b1999043e43f802913f63c0a019c5470aa2192c97a400180023e7a003c60318b5000669f8bc702423ae41e586870ada350c1e38d2f0ae6005c10e80010cba353c340855d0bde001c3018591202e1fd43948ef9076a10ec25b91710902043c9e482eb06da34c40198cda85d7308417580b1111e24d47e9820311ea0be44ca41219a7e2f1c75c865d079604841e38f9f0d0300046a18cdd1a9e34bc25c855d0bde15cc60883b482433ae469f8bc7078e34cc75c8d3f178e34643ec8681002e0484854939a824325b461089b70242188c69e4d339d7234fc5e383cb1a321f648e4864d0a8a1a0423e83c7002e1c649cd90a9100e26a23eccbf30cea26ac1e3869f0fb23a3268cc6811a7e2f1c75c83cb24b215b4301874d802e07749cd46819a7e2f1c75c83cb050a087468c8d330bae1a0492c801913551a0669986f90e3e34fc5e38eb907961d343408ccf8ada181428a474d9d7234fc5e383c71a5e337469f8bc71d720f2c6a1830b1a323f542f5865d0ae61d346918f9f0e761ca43fa8d4f0aba16423a6ceb9061634647ea803319a2333c3a68cde9a9f33940198d3a9a673ae469f8bc70e3e0f2c2fa4cdd9a6600cc66e4d439a7200cc6714d2f99b200cc6974d19850a08742a38551202d2f1e66b80331a592e862ee85d90bb63d8495146698c7634042c686689603421c98385f494c7440c4fdc09503d526b64d68d4e8e4f17742ed925e8e171c2c9ce872691c705b476448a58b124c8c2274731889221ac084900a893f238c5314487890e1cc2175c4d1169508666a8844b0c06181439a40938432229418583c7002e0f2c01e802302ae056403b8093093e021c04489fb085a464c8108ad91742229c175449f80ee00f40118017012628bc014815902a222941e383cb150a185c12c83ff085a127c68c871f0bea25845328bfd13a712a4580449f82ae34ac4c181590616005c1448b1d093e09bc4e9449f9602127c6df4093914a260c03b815902a2055c1e38017079600f40118a4301260a245e388c704ba00a4134826b16ae09b457c8d5d0a52439483c8ba0812705640a8830b07961c7ca2e88d500ee005c011825d0bea25846a18bd501260cb48fe4d43904e4af25e3c077007a055c5218d2b114a260c0ac83c7002e008c14488c704ba42a4014826b13a7189c6ad449f893e3082463c621145e0972452c157114a15b483580230c6604dc18b90d3038200f40ac807713f60f1c0a888c70ce23ba469589d3078e0f2c214842d1a32) (q (ReplayFast.packedGroup 6 0x2c3a097cd3b1a4a34ac6938d31062623fa069c71d01a6096484e869a82071b645be4099802207ec1aa8ff11229011e00881fb02ba2b2c05f8f988023011c00b821d025e04c404c887f00220a0c06289a881a71c7496d4047802e08740978131013221fc008835505063b144848047013200441aa825d14da15540fd8017043a04bc0ed808f0aee16e42a7813105aa07848fe887f24223f741298017043a0c1c1c0890b0cb50266008827b01a607640d28017043a04c4069885102f205d40cf8047002202642868cff06aa0a0c2bb8259257a3c9c84c855527a2434c7c9810302ae0e0455581491c9d040e76185130e0a2edc5268e5f1b420b2470740d3808e004404c850d19fe15dc1aa8703081e2b541ac86331d861dec4508102813300441aa8047025e04c40fd90db04ba09ec04c902304ea095204cc54f044e0c1c74f86e90705004602381fb002e08740bb801121b60264069826904ae2abc768816281a707ec098812f008e004404c80d3034a07640a6813f1db21d6c1ea40d383b60b542ad855318b9026604c814f002204bc0988017178607fc0d2409982ae0044097813103f602640ed82d51bda46c204cc017029e055c02381fb043a07ac60381a502ea0184134872521321bec1ea401182d604bc09881fb002e0874008825d0336488c0628aa3009e026437783ce813305ac00b801104ba0314551819b03f6087409783292445004604c817706b6004406985a5033a50149bd8733135640aa0cec5a50e3e04bc0ce91f9216e4964633419d8de64d7a069c19d008e05dc09780111e2a026400b821d01a606bc1c581bd049a09dc8fc86f10b6e1a8c096886b261509de3fd860b0aaa152c3038c030df64c2a126ca4722c106f60988017043a39cc13b8a471c0d06be0ce804702ee04bc0088f150132005c09881fb043a49743e09011061e410443a827717fe1eec84140d3833a011c0bb812f00223c540b58131013223dc0fd81af01a649741878f6281a705ac098812f013223dc0ce804702ee004478a81af01a60d6c00b821d148e1fec27886070df609320d7c1570cae01a2069c19d02ee004404c8017043a13d48fc85b70d4621ac4b04011825e02641ad81af002e05dc0238011037a4d7c21c843504ee034c2f983c51c5614fc86582eb19be32cc43c8df285d718cc2098325084a0bac61b8ce0884b32e40748ce4864b36846738c3701d232bc663848719790bae24e86b31109034e0bb81af037a026421a827706b600449af80d284ef06740d7812f03f6005c10e8907113d034e0ce801703f608741ea824d009e1e0404880d315aa4c2c1c541bd82d604c4097809906b606740d7801702ee061c10e8277037a21fca2e8c0101a62104985838b049909de2f585a50dde34143198aff02ca219c70d8d1f1d660bac51041bd837a0fd41fb8549120e40e41eb41bd826205ac00b821d035e20b4008812f01320d6c1998177008e07ec2fa937d0c6606f40ab8b9d19fe22ac13b41bd82c60f5c3ba92df0f5100460b58131025e026447b835b035e0ccc00b8177008e08742f885d90bae176c0de882d086a0c940084329809e0f52008c0990be21bcc37586f9026204bc1ad819d008e07ec0084325886a1be40ab8e4d1e1e33fc455863304ef326c4338aff289a2bb2008c017043a0f5c0b180110f524b7c13b41bd802e08741fe801b120e02444708c068133005c144801702d604bc098821d05aa09e48e181a50bca053409e814f02820b3c02f83d52446285c04c80450ad61bbc1f4890d0c263f4c4b68c21132a26dc17f8f4b2382116c8d68bc082d705dc097813103f6005c10e81bd158e092c0ec819b02f2214413f807702d650cc21a89a8837b095c0de42af871636b20dec25903f605dc02391570262005c68781bd1da215242aa8b570b72305478493b5055e055c0b587ad0872123c4d642af83f605dc0de813114e201dc7d14275958e22dc09f8c5c82ef06cc0cf812f13ce04c40fd8017043a0974563817711b231743c0813f116d05de00b812f13ce06cc0fd819f026209745638289008e08740bb85d704a216e43c082cf0c2a013c0f5887f04ea0abc5f990d2855f15548f4825d0b72005c14485d709fa3fbc1578325065226442da887d06a7038c2094329a6be21f41c54325864a16d48c9432590fa1dea157c2f1212a29445cf8ebf0b6a02ac30c8df884eb005c10e812f0262067c0fd81b313ce09740bb8251059e07ac43f8ac7181505de00b812f13ce06cc0fd819f02620974563828909fa011c53687ed081e239c56a80fd015a09d481881771142293c96c42758c664fcc3248f0e82ef40c43bd85a50d0d01a64558dac808f005c10e812f026205dc212840f10fe0d3c02390db04ea0972023c087002e011c352828906a61094187812f026205dc0a78157069e41ec0fd8a8d00d23f243198017043a21ac126838b25fe4c5485586b5110a122c658424d8c663afc081cbb71bf101a666284311d79011e1a78425060e0ca40fd8131025e05dc83d86a505061da4192824d04b2021c3508633029e10c437884cd0d56468c00b821d081e21fc4808bd5008e31740ab9241002e36841058df90ef60e2c2098ce71b8e42841578d791bbe37a439d8069071a040c3954769860e005c10e840f10fe055c196919b0a964a2c1c089048d4b0d3c0bb812f0262) (ReplayFast.packedGroup 6 0x23f40548b9b0baa09fc20b40a986de02a44e28141032f0edc83890cb061e3e2a054c5db032e02a216cc229002e26942898465174e005c4d6871b175226940fa8c310f2a205c47e9327138a2e8c1ed912909fa184c24286ce8587005c4d6425380223922114c017135a51747f140ef80ee01e407742118bda1ac4417408f811e025c2284059844a01644524123816610d2066c72104a5002e39080cc800b1d440028037103a002c2518d98801b2a0c435400b8ea2001424b84a31bd6002c16c80370ea2048c07b800d000a509426d84a302322fb49f78cb31bc60b0c6fb400b85b200dc3a8812301ee002c006800509461d1c3b68119072e0d2c5f893ef04220e5c66f840b213508469f79171042200e41da805500524044045822904be378c3f58d84876b45c4222803927de509426d82111bc635c46fa8575076a2cb402b8029256e28bc87043b5896e13146ec8df7076a10245f344458ad20f246628b2d0c5219547be434b8ea2001424b84a31bd50b6601b8751024600340028119072e355496484db095a380c01b8c3f27f237a420483df1e021e747c742c3881217841ef404f809e111c1e1423b9dd64c42028c01713520f24854823b043a0f2c03c807700a20bc40a882d90da64f444e68a1f01b20b0c2088d05240e11149f884c905120e041838ad08587005c4d48051079242a41a580f080a3005c03b83c91352087402882c304760f2c91a4051802e2c3c03b807913520f24854908f047608741e580111242008442e805126690d2e04c828885b3005c4d483c9215208ec1e580cf00ee087405893350587461442e423b802e26a41e490a9211e01e458782c3002e2c3c1a5897f13520f2485484b3042a0874032858d04761d8c3be82d90a42156c86581411f1641c22adcbad08ca269a290c01713520f2485480cf002e2c3c1a5897f13520f2485484b3042a423c8368d7109ae3f8a259cac508ca256a1a5c01713520f24854834b15b642a48479355198a27146d6434b802e0d2c587449d86fe0c9a1a6c011272d0d2e00b83cb13520f24854919d00f20b0e4d490a905e2087414482c312fe04fc8008b051c9a042491f42c385ea2f420ddc2c313b60d340dd835b155906ee1a6833303762a9c16189db1536005c4a98693069620c453f84b305010d3654d81bb154e005c4a9834d14fe127455686930a420a04418834314b5148624e8aad069a29fc0dd8aa70586276c54d84b381620bc452d86232359127600b82c313b6127414080631e9a2c3a24ec2c313b60d340fd80111fe22a6c0dd8aa709fe135c37b82f112290d36161809913b506ee00b82c313b605e40dd81ff0a3e2c3a0ddc2c313b600440fd81bb155a0ccc1a5834d14fd0d2e1998a9b0586276c00b8953069629cc34a883105020c34058434d95360b0c4ed8017002207ec0dd8aad0a1e254c7f4846109a22a2c7e98c4b154106ee0bc852103750b0e54d801712a607bc1a68281058629cc28888370fca1d5434c8a5a85870d341408a9b14b6187c08f82c31542134c00b895303de061c5148511106e491406987e714fe0bdc3e48a6b096646fc23384690aee2a9a1a6ca5b069a2a6c1618aa109a2061c00b8953093a2ab4826855b154e119c2bbc1830d5613dc05b852d07c22a5224ec34d15360b0c55084d10a22240c2db434d95360b0c55084d10a22005c4a981ef14e6296c08f9287093a1d5453f87e5061a3e2499c8aac8587005c4a981ef153614441618aad14b615dc2f28281145220dc30f92450fce1f9453f88170eaa1c74101928714e60d348df838314d60bc490a45e58aee296c3378a9b0a2216de53f83411fd10b0e1618a5a8aef2a6c0a0801709ae15da161c141002e0b0c2bbc28127023f4a2adcf890f8e3e32161ca9b0c46047c1a38511002e254c0f786df106e0bdc3f38a6b0ef2196416141e5802207922a9c349130502c600880b08a7f0d6c0444513950e0c145d4450d95220c145df44f18c92184224ed00f1eca4062245c66d1ffa20da243c01706a5109626b84d114750e461c8873886b301e403b8017043a0b3c431815e8653411c5a24075802201d2192ceff26e10c4e32b911485d70a045348a58831f063c343828085ab0e9423c92d4859317cc365871d002e1bd414442b7a34a24da154c109002204ca14dc6951cd50a3e4da8fd084ef0dec66a4275989e0adc154425390961a22126cfbf01c107fe008889a83770d6c0dd41e3802238da0dec515052e47f20d7c249166106963548216833f3ed486583c51a01067600b821d059e01dc41484e2817f005c10e80af017e0b3c0cdc011275d05de3af89be82eb04245718b2681ab03541e1416b9b163a420b1c0212499034e26a90f11ffa374a05cc017043a2b3204cc27b00220d540fd8ff1053602fc023809902a202240d081eb050615dc05c816306aa00440fd8ff105360314141801715e605ac008835503f63fc414d8099008e054404480b9017e005c10e8077005206840f580c5060e0a0c2bb8f3901a64f4402286d302ea1492069c1a1018a02fc1e6856f076e110c22383b901a60a3a0b5c09906aa0c1c00881fb1fe20a6c0628089050602b478b8f190a4a15240b58175853e091412c81e282d7004400b8af282c70c1c0088017043a44d435f80d10e3a05cc36083cd0e6a0edc2238e668293005c5e84131802e)))) (q (q (ReplayFast.packedGroup 6 0x2442063c017015642ec18281be818708342a58549116a005c2d0853080bb031c061805c818f152c0b8930f13ee15fc6ba86d7008a428c07982a31f2a00740639087230e09fc13e825d1f6a10ac6a9844f12d903ce0b8854b214627dc6f2827f04fa3f0c76c90a912d9030e134827d04fe03cc239825d0ad60114061840715e5030e10680c3016600a496e8055079d03ce079847304d2097413e827f0dae0114063842b138605548f940f388e61734134825d04fa09fc2bf8d750dae01140798105018e229c21589c312d903ce3cf81eb0dae1ab46798af280bb152c0b886d70a92421c00d801d04aa0a8c12e805d1bda1ab400b8b2880bb27dc2a58171210e152400d825504ba4c3c02e80f3032b1684144405d8afe011413d8edd210e3f0472c801d00ba0dfc58340c7802a008400e9087230e09f4063825c82e3152c1a881710dae0b2412c801706a21a8436b81711d96345c8bf828915ea0d44350832b01861d6464141718d420d443684139850a087426e846c826b3e5409640cb990a3ee2050c983000e02841ab8465138102860038553014211944c640a184f6001c2328695082e17443838721129a25bc33789b90f12260417a8b24800f028400381bb02722c6400b89bd026a28cc0f784610152154c13d8b61082e05b40658c210c1627ec5e79355168e0a3417a826081432f64003824117b62fbc319827b026a28cc58c8347000e080c0dd83030272136c00b89bd02e20c1c718825704b6398c70a8cfb1cee02042d780a10b8e02a43fe8f0107be392c1f0845b177905c620b813514662c641a38139000e06ec5a38777042a2d841a4818318ba383209cc139048204e49ab800682732f4c09a8bdb0a5204e40038721163206ec0b882f5168e09ec3c44171800e1c8458c866f179e154c13d8b610f121e1c5a34139826a28cc5ed850b16320d1c00381bb17b22fbc31983031cbe0dec7424007802e26f409a8a3303de2e1c58c834103760bfc1b887970eae1e441af8913184205c45ed800717a614140b78241032a239417487370baa2d1a003c17117b6005c4de813514662e1c58c834118421184054835f189627ec56f9075179e059c003813882e3005c4de8135146607bc5c38b19068206ec17f83710f2e1abc0d98bd910ca06b45e7817117a5001e27e80070483005c4de846105aa02a20d9c135072628ca0d6c017137a04d451981ef0a0a05bc3148c2082e3005c4de84610c1602a209ac017137a11840548135018a14fa09ac017137a11840548503018a147c1998bd3002e26f423080a9184207dc27e8523035a06cc5ed870906aa49445c38b6116320d7c0b8824107b2113420b80cb244e1c2c7f4879717de1e3c0e69275026a12ec27a453f80222b22281c50301322e1a281c017137a140c23080a88a0717e45ed8717002e26f40fb81fb1842178429f8bd30a0640fc5b045038a062f6400b89bd03ee05c431487970e5d178600880c5275904e638b8017137a07dc20b80cb244e3fa43cb84d5039a2f6409c85e08b6f1e5c913439397b60d1428b81870e12005c4de84610152308458c82e9179e16dc2949075082e489c3ca877f037627ec1c985e1a6aa2d1a2dbc3450e12005c4de8461015230842db8b4720360a2c30a87970f2217843c28bd321f641cc5b04615802e489c4de45e1868a1fa43ab9019032a200a2dbc34506be005c4de8461015230840fb88bf221e04e43cb8b610eae41cc0ca88dd17a514fe5ed81fb0022021c058944316c22c641868b470d2a2e1c062885f23ee13d69c08bce800f005c4de846101523084489800717b6140c28b8bd3146605e483e8ff715d20f8403a84f50de21bcc7044007802e26f423080a9184214fc38c8a330a0a2f4c34f860b07c2001c8c742d58bf228cc16a85050bc10b565ec8017184216dc2fc8a330c2a2e1c4de81ef0c321e5c3f490191ba60b549cc8bce8c332f642fc8a330c2a18645c345b78bf228cc30a8b87002e26f40f784fd0a3a2f4c0b78c210b6e2f6431487970c3118a63f4878f1ba62f3c1db939921960f6423384e08b6f005c61085f9146626f430a8b870e2e13f428e8bd302de0d7c0f78913163223941748341168e2f3c45f82f302721e442db90c88c334c0c0dd461596321c7400b8c2106ae260c5ec86150daa35cc859869f16c225dc5e9900d179d185600b89bd04f6105c0659339060e2d1c1ab898317b2308438e851d17a63a545e783b712ee4e4c9cc86f906da33441e645f98a4617e22f0c5e117a5182e00b8c4b184117e600885e5818a21b22f0c017137a11842f080a885ab0f8c1f2891309aa2f3c0a083b705aa3ec49a98c7b079a1bc42b486ce8a7f004429f45e1802e17841f08c208bc314748c7869f002e26f422d8bbd18962ba4003c007100d175609c8bce8b6f039439b4577876e0f84461455b80223f32290c289210e4c1c4304513851212de1bd825c8967129c68280a8895b0c2c81280ce8927004452144518022124a222c2050125102e479832e881324ac28b8956876b1abc3d2434b8be617e216cc351103108a612391c2832f05040cd40a981522dc400b82831fc502a611480170a260dbc47e89ad01520f6c4e28141264e065a054c0a909fa2894433801103f605e4a3593ac8153005c7f182d9167a08a45d48017134a07d42898c310f221dbc3ca8817150e) (ReplayFast.packedGroup 6 0x440aa8c6282d3005c10e8e211f5a07ec5aa404b893e15ac33b83cb0616005c10e85a50b3a0b24025846f070a21640b4801b0456033c120c021002609020b4c017043a14941d291a10a51012e1e285a5002e012c1d28ae5084a127a025c49f07960b2484883c5276616942b581a70cee0c2c00b804b03f6021c5be80cf0de642a40ee86111352147c3db404b8ad60e9c025409da152033a025c49f07960b248488fad078a4ecc2d2856b034e0c341788017043a112c17c87a909023c5c1ff8001184224d44ca896d02d2047c6c99199190234f4067850904e20e2402585630c46097c4398d7b01ee0824466809d19b50be624f83cb0592005c1e29091089616940d3856918410b262ce83c5093e15ac0d38677002e0874021801102aa40e49f384510f7204cc7c883a70e7a1cc491c925f0a5220fc17c83170591127e00b821d093e16942b583c50b3a0f2c05893b302c23e8c02183a700be1a14a2a84fb203631342408b5489f7127c1e5904102c215ac02183a71f46005c2d2859d016208742288d5f1f2230a476b822b0a52224c41f449f8d0e13ec2b685e1226a127c80d942126be010c1d385cd0ba917863438017043a260c06686cd2769175600b904107aa3c0c76c92668b9b508427d86870ada4d7c02183a700223ee400b821d00ee0f1c9d98449216e24d44ca8bf52396024c1a0896c89f71a1c2b68fb9121e058401e8e81074e173428e89ab09f51736a1086870ada05849be80b1007a0e9c00b821d239614a44c1854500661ffc10b45c794262bdc5ac8b3713e22e422b4cac122f10ca66aa874f06510e4e1c989d51b9906de71c81b68ab315442bf91b28a630d741028d2a8a270d4495c450d8c3e02a226cd1ed0fa61362285ceef0fee327a27ac52d09e9140e33f86770b6a382227aca252631127e021849e89db10b40d8852c894b3e44137822480c3015403083d4892b216448b448388860d3c3cd447380860aa222bc011119d05ae00b821d02d5114e33b837b1c4622641ae41bf834e1bcc2f8900b0a1218440ee851282d7096c0d3856b0796010c1e29153002e05ac0848ae304ae0c7c94088db0a2505ae1bd814f00220554021812d18061bc437c81bf08a63fd41d3825702d5114e465835d03b630b2222cfc123023da43fd431f8be217cc18f4441802e144a212c5a5019d106e16d837f0702367a20cd37d199e464a200c32d06950f7e16d91148763445400b8b05051102ee1bd8982813b020405d8242805f326c64583ff07660db401790391a5100be017809d19e233b425c804b08a6118463083b087670ecc20e841b1cb90ece67c841919e9027620e8e41013a39421c9cabf1a5a12946ea434b86ba1112166c2cd1b650cae455830f0c6d0ca69b48abf18650be633b86c508690b5698e8db4859318440ee428d84f60dfc423427d8b761b6a130cd99055637e2124c63521a6180c2634245a8e61602120c24911b50836200808d266907f62f8928081a32d0c17c8b7e8187244422d80c280bf017c06840bd84ae2daa02fc6730cf216942ce820d0022005c10e81a70ad202f40289035079e017c5fb89d70de611047c88e55142d017e02f9035079e3e8c0088017043a07f429685270c560e144729339048a09820fed03508223e8c00b821d11f6446c87a9355161e02a45e8897f05ea23aa02fd035079e004400b821d007e247c8b59145051211340fe8a1700be14b4a018e19223502f62d2859d041a005c0d382411f4609f4059891f04b60a242b48017043a19cc0fe801104b200fc1ff8f911abe04cc9da88b90de6120c2f3810b09964aec5a780bd148248e44e9427d802e0874106859d0cf219cc0d3824120823e8c2d280110ad23e446af848326aa3b4c1308203267209ec53e88b9205e387a130c6f3043a0a240fe826d11960972120c6730cf216942ce8011002e087403b83cb0076054c12084330872275c4f089070fda09cc1f084ec8483005c10e81a70166247c677828904e6357a106c017043a069c2b4816100ee0f2c068859d0b4a19e433980b100a2083419484830f1a275c1c28e33085d08360d3816101a2169402880b10b3a01e41e483cb00ee243c6478017043a08341018cef2402090413d8f5f123e10ca120c21d1abd083633985a50b3a08742b48289215207f41068d1304f108360d385690de614240ee86030c0a31dc10288cb1a5633a46df885b0eb907f631581dd070907d6212888a83df42e44f441bfa84622dc1d980950bed06ce39a8fe0835b15541f18d6e834f19f4068c56901a204dc31a90d30ab20d2a0cac1f503e224ea0b8cb031a5903ce00b90b4818714345bc405d80ba030c1ab80170329030e02e80c306ae15ac2a58549041a22d42d0830f05c605c413886c5002e014412d8d05079e02a407983b7135105c6138805d01860d5c106854b0a9222d418782e30d8a115c02e40f3892a123c08584a6818701741ab85a117d205c42a5805d01e647a4061856b0afe011412d81a71f2208ac7908fc9123103ce02e825b01e6030c2b58637034d03ce06185a10a9601741ab81710ad601142c490871f8207f400e80f305463f0c13a86f905124e2c84f40f3803a3e4470940c7887202a2061c05d04b60d5c0b885a1002e0a24106854b0a9222d400b85a10ad6030c854934b079205848f48fc9018e0b44402802501d2)) (q (ReplayFast.packedGroup 6 0xa1410e807910a207ec0088c8f11ce2772057c30500ee0a1410e807910a206641a9807d07120f0438d8cc31b5a0bac10683cb11e210740578dd0878301dc1a9807d07fe0a1410e8cc3004208341e58fbf241a488c6e8841d11e10e260fd8011191e239a03ec07d06a70d4c182828311550d4e0fd801121a90cc629185e480fb01f4142821d00ee01e40cc8cc31b5a0c14010842106a501f618281fb00220cc49288285043a330c010807700f2214464788e7053a01f46d68a4306b622bc27e81990506133c0c38ca505d63cf413a805f261237441438bb4866300e40088285043a3252182c5a50ea50bf65c0845b13410bee589845b12f10666008807703310b2617d80d181a20bf41828b328567266422d8b7a85433534054429f8b4a2352108cde7211906de0088afa834b00449d64199991e257a0c2d041271905a6548845b1299048610e8855090d035667480cb856634a41568d8c817b02740a98155008607ec10181d3039e012c00b821d017a15b481a87b908a2501457880d501960cb41988259086a47442dd8a970032232a06ac05f1f2240d42b6821d07aa00cc1e1828f0c5612a41ae82051b8102f604e815500961a1c1e28017039e07eca2a856b043a167449381d30d0a113c021845109ee12a44b687b92899027604e812101121144a0281570022010c18681692036005c1ea8ed9017a15b433a867b0e7a3e4406a83b910d24f5484b893512da3f4c4ca812386824bfa05ec12102d2406c04e808902ae0f5476c845100220c340258017043a408492c934d09e202f422b8c7d09524c645878fd3074644042f181a4817b02f498c85351d7d02f685d89d91b35027609080890096005c10e81a70ad6167449380bd02420f1404e40bd8022005c49a8c2112da26dc311851b1bf9025e207810503090226090830d02d2012c00b821d0172025c1e3803d017a022404980cf2152045c4798832822f4acc4b6899508ca4b4a05ec0bd002e048412b84ad135102f605c8097007a012c12d8121078e4ecc0a883cb02d2406c1d18435019e095c2568857017a153c2aa85b307ce45bc6ba847d125102f600b821d005205443a283fd143e045c23d819904de234204bc0b902420c340b4901b0096005c10e81b7012e010430b88bb0246022c58e89a8812f02e48829091024205a480d8017043a02f42b681a70cf60f5476c8097019e445c5f985ff04f216e410b83b91351025e0908169203602f40d383d51db244148488fad0172012c00b821d074a10d445d809720ee097406792bb112102f60ae813b1f5a04841868169002e0a7c05e825d0512084457940bd8b3a048400b821d009615ac33f8925017206dc7d6830d02d202f214fc04b017206dc7d68121061a05a400b9021269a0a7c4658af2853f02e40db815d002e08741d2843511764a3414dc09704b908461d28ac6836f0e841294121836e04840b0803d0172012c1e58017043a1a1c6478cef02463ba20dbc12102c200f405c83cb1f72005c10e815f028204ec3439171191e33bc48780b102d2406c30b80970662097404b83c72842113c343856d007a08740db911522de09ec409834a836f025ca10821d12520a2406683eb135104860588043036e005c1088687206a0a6c10e8077006605a480d890719de31440258fb91b0e245c1e3856d053e42a4090429f9fa6308449c87048537410439e421181620f2c8208a7c836f02c4021873d20820f1c1e59421089202c400b81b7123e24d44b68995068233320dbc3cb0d0e40d40bfc04b086905a62398017288605a42b6860502fe4adc8759127233600840cc90af17e505fe0b4860518d6057a0b4cd352886012c1868f39092205a400b817f184105a60258017000e1c4c79c9405156608745308b7d0aa2152c043892703f212a44f590c708ca26ec4e08997130226e435d870b210a0d7c32387990421012e0db849f02d211cc185804b061a0bc427e80170542021c89382c9053e0ccc1c484270a3e496407f896d184226544db862321120a6c349898e8713127c18581690542021c56c429f82d2127c18582a1010e0a7c2a581fb16fa11cc78b855685930d6c2f442a1836e05a4025849f06160b242a2829f0542044489c80ce8593127c0b4830b182d06de0b4804b083105a6025849f002e08740b4820f26fa06da107c6750cf615b449985ff276a4f5410b41b782d2012c24f830b002e08740db82c901fe109c1b68b0f17a2083c1ea844f007a1cd2164c65d135225b47e983ff24aa32042af85ef041e364c2b985910ff2200445382571e5235ea107c3c71db2487a0dbc04b2042127c185830d002e010c008815702aa04cc1ea81071db206dc4b68fd3078226448e488ca836f127c021801102aa05fc39e4059a15201620b4c04b24b205a4379804b093e0c3400b821d0ada06dc213820f00ea0b244d593d50a5202dc5fa8ed706960be67c88fac859315143a6420f874a06de2b6913502d2012c81c8e811dd201d47d680130a5a15143668fcb041d05a600b821d0dd61be48a386f30bae15b472a849f06163c1c2ee85d90bb617ac025816910224bb47744169802e087400c856d093e26ac89a804b07fe109c1d2822b000205a403b83c702b248e48728187036e11642d882c91bc234c42468d6c85930b2466c8ddd0aba271a164c43d1b1202146bb422b802e) (q (ReplayFast.packedGroup 6 0x43a303c6070df507a63ad81e91e39228638d908b1601227e1388be88b17235c2c54171a45a05c23d5c9f9148a27bc3d58a02841b2a0c7374017802e083244dc01716750bee00b82fa85fb005c17e42b3802e0aca08bc017022d140e5418502841f2a0c1074169802e05a2090c0170241065600b8194892b2a0c24a4899950643f2146c017051909265418248835b2a0c0d641ef802e07ba0dfca83002e06fa229ca8308a506ce54181b28187005c061405b802e016a11dc0170475033654180cc8143005c050400b9506002a204c0170811148600b852082c72a0c0b142b7802e0ada449ca831ad11cc6541873084332a0c10c488b950631d21b3c01706cd221e5418d4a821f2a0c08745bd950616f243fc01724bd21e600b8c64904f2a0c4134877802e308a43ac01716ad21ce5418d86880f005c2034871950627f216eca8305b921b600b927090d72a0c9114867950629ba432ca831495162e541858a81eb2a0c07a41e39506078a431ca83146d217e00b90de90bb005c4d7485b802e289a42cc0171c01215e00b8c1a89c72a0c271428f95060a3a42aca831481214600b8b0c909f2a0c479484d950622ba425ca8315511e065418780898f2a0c2634829802e20a22fbca830bed2126541900a908f2a0c492407b950601ea422ca83124d210e00b8b929083005c934483d95062ee20ebc01703ad20e600b89409063005c58542d3802e0b4a417c017125d20b600b8994903b2a0c5fe481995062f92409ca8317e9200e54189168fff005c5b94455802e11523fec01716d91fe600b8a848fef2a0c42a47df9506300a3e9ca83247d1f1e54192388f8b005c96847bb950621fa3dcc0171f09132e54184ca8f6f005c7e747ad802e318a3d2ca831c851e6600b8bd48f13005c6604787950644023bec01712f91dd600b88768edb2a0c71d476995063b5a3b1c01718e11d1654187448ebf005c4ae4127802e049a3aec01724191d6e00b893c8eb3005c4434757802e26da3a9c017218d1d4600b90b08e7f005c4b6473b9506315a39cc01712691cde5418c788e6b2a0c675472f802e3082395c0171fb51c2e5418c7a85972a0c16545ab802e16aa384ca831b151bde54189228dbb2a0c47646db950633ba36cc01716291b3e54188fa8d972a0c5ff46bb95063212358c0171fa51ab654189208d532a0c52e46a595062392351ca83202d1a6e00b946e8d33005c42340199506006230bc0170c2d19fe54192d48cfb2a0c42c41819506060233cca8310a10d8600b83608ceb2a0c42746739506213226eca8309b919be541884a8cb72a0c4214655950620b2324c01725a5191e00b92c48c7f005c94f4637802e4512314ca830db9188e54187de8c33005c8c24615802e442a1c2ca830709070654181c0862f2a0c18b42cf95060b3a070c01701c1184600b88488c17005c42245e9802e25ba2f2c01712cd178600b89788bbb005c4b445d5802e25922e6c01712e100a654180288b67005c4a74599802e24fa2cbc0171291157e00b89428aaf005c495454b802e251a2a2c01712f514de00b898a8a6b005c4a242179506085a284c01712b113ee00b895a89e3005c4a544ed802e2532256c0171301127e00b89968827005c209448d802e2672242c017134511f600b897488f7005c4b54471802e24b222cc01712ad115e00b8988884b005c4984419802e261a1f5c01713090f0e00b89628783005c4cc439b802e267a1cac01713410c0600b897285ab005c4a84285802e266a126c05f0d1108c671a80a880bb017c02e4223a616017c16a8cba843b220c20e9314836b042c1a641b18c1e2baa0d5c5ef1435068602f8d0081170a1410e848480a7022c02f80528117014c12d8bb080a7246c38d8fbf050a014c906805307ae00e438d8fbf04fe0f04142821d0a3a02cc680886104b6250412c85d9261e0f0c61a8fb708f20b2c60692b11fba0352029c3d70e363efc13f83c100a60ffc28e80b310c2096c14185d91bf64c3c1e189611a0200e4142821d079a30d402b8fb708f20b2c014820d181a449c4558fdd01ee08c45da80d5195a0e6a029c3d700721c6c13f80530d5e0a148c2914501e23bac968808b1546096c31f81a1062629943d841a18bd6228c1188bb511e200dc251839482e70bfc180828080a70f040d081ab0e360a140b980af00a628bc022827f049a287a0b9c71b078206d40d081b103560a14022828304fe088c1e183eb0d8205cc72b840b9a0204b21f5c3c1036a01146e543c39c22372a1e0d14304b6017c766438984b61b52144c55d1b89040686986331f96095207dc467220d01c62548529263101ae6e2809300d60f5407d806b1b8615746df809319562e2c2f781011b463a3c0388596820301ac6e180fb19aa024c65585371ace107416b802d0aba04046dd842715124e1414440fb80d6024c1ea82d7226a10b44f280fb036213b46e5887106a7005c83642d79b7e14d46e040fb9b8e370c6df8093195634ac5af873f1072359c7ba8d8e80d70f141a98dc1187a36e46df8093195633545c582d7084e0db48a08dbd1a5603ec02f8dc700d61f1423842d7805a36ec51c82d686a714d46df4005800a1e9a191c11f01510bae0ac8a1f064638f2144c25d04d20a2420d901c841b087401c825908150666430805f22fd02be0fd80af00221662057c0af00ee) (ReplayFast.packedGroup 6 0x12c1eb411b8336069c008830f05ce01dc03c83c90796218c19693d117d2014406290a901ae046a196c04505da440c13f882885db0e4c16142e780222b3c0cdc1fb00220c2c2d2809d019e02e460282e72762066c4128a1685cf16940fd809d034e00441e490a907261cba172c831008a1b62165c011159d0a6613f80e0852700440b0428f88d20f02130c2611b5908ee6078d210cc108d65e492951d62198c75441ef8ed214a202cced900b1077e59588bd118227bc1498ae683a701ac6db41b394aa3692058c3050161063e30090f282f707745f44029877e0b2c590802882c742a4358402fa66a0f14017410f985e1ccc12c8617021e049c64b8664821f01041d180b308f2321a06cc0450eba34747da407b815e03f2033c5a100ce01ec07e8451033d01ee03b83c902a6432c59687f706b221cc128873680cf09fc9e582830b421ccc6478161121e2b541e48b2d0fee1bc403383111195019e83d88ab0ed50116033945d01b205ec022807b02c606ca03dc141212241c2022c18f0b42166c0bd80d9021e0a0ca2e8317008a1bec02f8ff513ee01ec07e41b3831e036408780fd034e05ec141806728ba06cc023852d144a37ca0d9c25b1a0602a42538acf0a59063e06c810f07ad05ee06c810f07ae036403381610b4251742ed801f03be03640bd85550b420a0ca2e85db0fbe17cc376417b8b42019c848828e81b30a0c033945d0bb601e40bd85a117ae0f247f094490fa6323c06c83e3001a0c3c14c87de81b3019c0bd83c91fc2323c0d385a10b360a0ca2e85db01b22ec438d831706b6211c1d6807b861e095c03d852681b3043c033817b07923f8464781a70bb601e43e980d90c3214b425940d980ce05ec1e48fe1191e01e42ed80d928922f5c2d0828328ba007c0c7853f109a120c18793f10a4a01ec37d418f87923f8406c85a10506517412d8b8f27e214941f6800d0c121f7a0c6ca751d1505ee68089770bb6218403c810f0506019ca2e801f02f608343dd881906364e3436e83ef143e149423f80af03660a847b98dac82f7176c680897710c201e4087828300ce517400f813b02f6063478181d302be063c0f7825b0c661044219812d1c0a02a20f7c13b03a6057c4b08d01171e214c7ff825922c6438c09a418f8bb625846808861031e14b4817885504b6005c09a418f8bb621842178a25036607ba0c6c13b004234044bb85db10c201e4087828300ce517400f818f0886138c17281b3031a415451281ef938a37ca0d9c3ff047634120c6c9610bb621840c687c5002e0f842548df30c8a37020c6d02f138a06320c7c10f079905ee13f810f0b120f32087c0670bb603fc087807907960f1c3e988611a0209fc7f08c8f02f60f840c78d7507be15447c181b2831f0f1c7f083a31d6e0a0ca2e830f025a0a541a5417b80ce043c1e38fe1191e0bc41e585db00f24e8443080ff050651744088ee90a9205ec078825b0bbe13f41b6818f1bf2058e0b189c4831f063c0b1856908c21caa0c7c9c5031d05ee03c8ee902f6271457f8df8831f0f6c5ba417b82f610740b18df682f7337c0b1c4610825043e2ed801f00ce03fc0b1828328ba058484882f11fc20edc1e2886115122b3c0bd842707c212a498c838b021d05eea2e80670506176c8488fe1078a2b3c5448861076e058417884f507162a3c2308788821f3afc66f810f0f11058e1d08616821f03a465941078766133a063cb7708c21d8a04aca8905d9019e2ed801f00ce1c6c083816328ba1c8c04a80c700221b9c5128dc103de213c154832c820f043ca2e80670e361c8c04a80c700221b9c2ed801f0842041c084832d040a01aa087d45d00ce1c6c3918095018e004437385db003e043c210810702160424817832d10aa081455b84a91b81043ea2e80670e361c8c04a80c70022176c0b1810f26e60da20b1c0110a59043e033871b0e4602540088d0516ee0b5a063c011007e010c8178a250a5a18cc6828aff16ee3a1204ac0c7021e095c03387230e361b9c2ed801f02c603649c685db003e019c373871b0e46095ca2e816326e600440638095120e41dc1f7852b00da03f40bd84cf206a08d41d9818f0502107460e4163802212fc01481072549043e01d804301f9031e03387230e361b9c2ed801f0022053c0aa835d018e043c42781091195031e02185f32055019ea2e85db003e17d42cd85a100be019c0b1803f0076010c14180fd079e095c0ba83b7181a00440a7853b03be1f7c2fb83e307da149c5cc848f0151019e2ed85f500be16842cd945d003e2ec414181df00ce00440bd85bd01fa05341028b411156368a033c5db0bea16842cd8175003e055ca2e81df04fe0a0c02f8bb10022053c063803f008609748178c0d0fbe16ec12785b903de32642a685551e06316c03340c782aa053c00885db0bea16842cd8175003e055ca2e81df0506017c5d8810f114a041c08585c3181a08143ef812d0aaa1bc403383c5110e40e2033c3cf0722110c9ca85f700ce14a412c80c682c751742ed85f5003e16840ef859b04ae058c0ab814f02aa05d40b583cf181a229422185f682c7176c2fa816302f70f2c1e28c6882c7004412d8257050651742ed85f5003e16840ef805f0b3617ac07e814d079230ac1a682e70216058c0bd88ab06ba24646d693350d5e1dec6d282d1006a202c6d948a5820a))))) (q (q (q (ReplayFast.packedGroup 6 0x1541e38dad079601640a08cc509923cd41b680cb03ca05041e384c906da133432886f9198a3cd41e580770cfe21cc1f183e70b76323c358827901e501661e3865d007a0f2c2438f9b2152016452b80ca80b30f1c8548077007a0f2c21383e107c60f941d181e501e60164846852f191a323c9c840f38e0a2fa499c84a8819704c41b3841d1ba101566d68c9b00aa032c2b683c70cba0924740856d078e197401e8487089a178c3a48449043248041b48be90de60abc9218b0881970f1c32e803d0796258468080af099e2cb421a8077019644bc4098528819702bc1e588610d9a333c3bd80970196024a02acdad07961992004cdb3195200246d48055008a0f2c6808593078e36b442f8b2d0ee90156153805501e6109c0258455056d03ce0f280f30e7202f447a4055878e42a401e83cb17d202641019339013a0a041a9842707c20f9451f82cf0e0a057c02a84bf06250a9e01e82a708520b3659f808d07dd0a9e0048da88523340478782a6801336b41e585ad080625546d8855d078e0f641c78da70ae60a442c887b50fea0f7439480090fc10ade2679470855f40d41478434854f0114093428f80963e72133c22917d1093e1eb81a71aa9093626780fc839f073c4c9420b8122287a0e7cb6f008a1ffa0e4c5a52325056e019934d0cea425a09ec01103ca309c07782528273177422d846515de011457b4123802207ec0ad813d027621aa08bc42508b611945058045142504262e78266820b1dec1c581730c5d025e319871b012e054c1a681050e4e1bf443040978506434c309809701fa15b433881c10eda22ac1118fb5055d025e7c8813714f1018e1d58b9e8067006441f89f72391006602f8019061a025c01981608033045c2418033021218b4031871900321b5409191e707a9048e35887390e7e048c4164019822e120c38c86c3027221a400c81cf1e1a21d46a38be8827300cc1ea41178cb6025c019811717e6058208bc0330c5a0c5c1dc83d4812f120c08480630e3204e40aa830b039e235c36a81170d421a7c06782410392037c04b41c980c604e42418109039e02f401987190daa1a7c0e494051f22285a0e7c30d090621c45f4413982121c647dc86d506ae018c7c88fb90e32042436a810d203631140198483208250844488be8822f3e4411286f504de3452019c033039e00cc315862d0a2a1d32050c159013900ce084862d00c61c6402f803317e60c2c36186a10142024c1e3858b011601644c181168143017c0198bf302ae02843398e8d03cd00ce430862d0c56042497a8fb91e1a00cc105813921660434337824f007a3ba405e869d049a0832127c1090c5618b497a8139087215f4316862b02124bd47dc8f0d0066082c337864f1faa42cc086831b041a01dc12682cd22264b1c5f4424d827648ca105c66f18b645c47448015094e0fb47748c348273042412d90b2821318ac3168139021107668968dbe839f017ca1041098d821b3438c81cf02121b3405084791b7d073e025898300be0f341eb902b02a622b43f68c2517d104263668983021105ee1478284821318ac31681090a2a05ea084c6cd130618b436087190d9a093c3608719075a1934084806313da11b43c684fd014213440e787cd0a3a18520e7c0a100c60ecc23288612551042631686c10e320eb43268bf30f1a1b34050806302120cd41a0824f140227d417981ce82131b0438c83ad0c962fcc3c686cd0c5618b46b180cb0d822fcc03180a10e321e3431686cd049e0eb4325862b1ac61934507804b1f9204240e7c4d11b5904261538d991b2212246cb40d5839e07640ed815f0fda3e8a050c62d00c61c64050824d09ba139c10586cd01aa15341278a0c81ab082c366862d049a1c6427383ad0142192c2368bf30f1a137431580630212358c06a41098c9a29246d6865d02123f247c88e1d1c4e1f4471294171f7e3b04003420b849a1c6427380a10f1a2924316824d09ce2fcc38c83ad0c96018c326820b0c563f247c882cd056e36ba166c4f7092a00ec7d142b780c6139c23f82b68417018c26e824d0e32139c3c68bf3075a193436a810d08da18b435783fb1d1219bc2d4864b1b5e36ac40f83ff02c20e346c685fd04160b346d8855d1faa35942ba8f2c87f7018c126871909ce2fcc1d6864d121e0584315862d094e492c27b80a9167e0fec53d454d849e12ca273c62b0c5a1454311872e849f1e341d68c91049e19ba26ec4830db1129e32693d90cdd120e315862d0273145409c8860849b09342f486f308ff11949af8006849b1a840508063049a11c62598a0c849b028403181f9049a1e143c88471000e418c232849e849b0934050c2830141093634f86a10d1a018c241847f0499120e5068b53170a120c7a08bb3166911fe03186c10d3e1a8436181a708fe001c36c84a709670cd41a089fe894f370c25385ef1d05129e23282b68907238c7f58a3088ff069c4b0447189ba2582126c6f10e3209321d9c471202a1792069c70f01a5067603c819c81df0ecc077447980d644da027c1db009d108608692b0880f004444643ef80221ab216cc6a105b10da62a4836883ab004420341d183a207521efc01117990efe2bf88668213042447742b18cfa139a07cc2b101f10ece0ab8a928743445486c4391900a32a21b4c555110d0d66008884c85cf094c08d8011159e) (ReplayFast.packedGroup 6 0x4c2c3ae401384fe0a0c00b8179181a04fc009811b1ede00440fd81b903d6024402d863f07f206742a483a707a1004e09483f507ee3bd42a480130036024450f802100a5065e00b85eb1af64664640861d020603aa029c7a9142d00861418179181a04a41fa8ef507ee024450f8021002e3bdc12e80531d4e497432c8cc51b062894a09831f14461d72094c1790506005c77b825d00a6065c1a881270b561d74094869f1e6e511c0d0812c825313f409482c2832f0a0c0bc8c0d002e3bdc12e805306ba400c18e829505be0c7c3ae84f50317082c10641798506005c77b825d061605e40c5886506ba400c2968ab28317005c77b825d02f2114c38f932b0be905e600b8ef704ba066c1ad8f6f002207ec0dc804b22765014292871f1ea6222c1f9819d07ad048e8508caa80a73bdc00b825d050609fc7b3872503a2014c16d8c6d0246153c2998d7506ba068c0d2412384fe3d9c77b805305b631b4141801704ba2e841fc801300360244843886310c20d72060cea7142d00be00b802e811b1694428402f805e36b2029c2271872089201cc5eb00b2009c8c18db2804f32b402c4017811a00e40298045002e1c7c14f85a50bea34042eb8077228e3c3c4368a2f0d7e287c0ac815109c60834413817d0e8a1fe41a58529085d005e12d8283011a01dc00b859b0b42009c057804500a617c402f85f304b2048c48789cb018204e441c82051dc2368a091c1230119005e12d802702f20a0c0468077015e014c4b08017040a18cc5af4179811a01dc02281238072054c0a6879f04fe20a436d410f88562cfa013c0530c66043c12d8c0d12c2023402980770506055c03981390246005c13f80270f062c5a091c08d008a28bc13f819c821f096c04681a7079601140ab839310620a0c039408d8506065c0bc810f0246062c2cd85a1008a014c0ff8fad0476093c0f7842f113202348fa84a90be6096c2e187c31b8107be21581ee8477062c0cb8123008a014c11d852909d20a7450b801d0c0e1fea14ec19700a6048c0c5823b0a5213a414e83ce847705e40c583cf021e048c2d2859b0b420114217808d0dee08ec14ec4c50df508ee0468a17203e120400e90bf07ce1f7a0ffc18b079e065c08781230b4a166c0228c0d007e39ec75d822b1eee042c7894197818a05e6087825b0246014c08d81790a5a031c6e0418b824616942cd85a1021e303408d86170316096c0ea82590c3218dc7d685f10be609fc3848b0101821ec4096418b8246043c08d86170082166c2d08053085a062c25486cb05f21b3a0c5c42d021e048c0d385a5078a3034662804500a6062c17280ab05f61dec5d7418b821e048c2d2811b03f20f146068cc5008a16341788053031627ac3b1846301c6187c245418b885a043c09185a5078a30346628045090e096c73e4185901a3c4a0bcc4fd144a14040bc81fe82b701143ae41238246464c14180530596056c296825b018e0b5a0adc15b05060b2c7d6805312c20f5c1d18f1704b2096c197820505ad056e0878283007e39ec0ed82a902b60c3c0ea80b302aa340413f804505a5048e0878053024618cc0adc03f0e3e09fc7df822a8247014c319810f0506014c38f830b0bea25847838fad04b2096c1978047040a4bfc4ec83d7226a3702087c30500a6096c12c8283021e048c07e896103c6185c0c28fa3065e07a4035412381fa17cc2f8810f050609fc12c825b0ad622ac09186170e123d6c2bf85bd077d043e12d805301fa01040b0810f00be36b403382a91c5d043e1ea827f0b124c2c07e89611b5a0e2c0cb8045021d038604880e081f3062c35980f8826300640ad4103883a0c5207bd0bd073503b651e840519c501ce45389cb02a20564039874f0c1e3e54964811522563d141e386ab01ee4dd417584311fde40b442c8443205e174a039c8a7139601cc463820c80e7040c78989cb05be0c2c0ac806516ba0ad414a81110fba0324039856916ca11c41ef81310826026c029833501da001c3868b6280e7040c78980728207272c79c830f1d4e00cc039856913d6021c5b240f7a3f62fa2039c8a7139608ec081823b0932272c153830b1b8200cc0398d2b114e012c0b280f71b6d01ce453852d0a5201cc1f0872e81ef061c0438d5901ee0a72081c03309fa0abc7ef8b8f061607ec08142af89fa12a41858ab2854f072411dc49916ba0796209814181c61194022800682632e247da8b82820f134426b841308ca2f8205acdb3072e00d499a80b50a7a2f12079c3e72591032e048805a806b00d466940598012369201ec7a50c5100266548db3007a002202ac6651b5900f66d6805500b210a421680cb020e10b421483c7079600f409880c501e504c60628130820f0f1c6d683cb020e3912079c65d090e3e6c22689c301e504c621683c7165a1ba43788389095100f632e803d11860e8c243814126d601dc36540cb80aa01642168429078e36b41e58961015e014c0658107095213e443b8451121d041e72d843d1c7d032e32e8bcb1c8a44bc27940598796015402c83c706ce100c6d44059807a0b3202ac03d0796015402c80cb099e041c20e8f6d0475032e1e3865d00aa0f2c02c8d01165a02bc4b08dad007a109c03b80451f3607d406588a10c6608ec11a818b095234a44398802819702bc0fa803d07963744382818b1a5209fc0a987ac80b3)) (q (ReplayFast.packedGroup 6 0x14cc6e4408d802600e4045c3a5008a023203ec067001a00e42d2859b0b42004c00b867d07ce1bec21983a5078a0f2c03e814f0116220441e408b80ce01f40098017001a0f9c228843280fb004c00b8067001a0f9c21983cb078a0e942d0859b0cfa1bec31d82b10072069c03d828303f20bc42d2858d21223eb403e824b04ae094404587251125022e23b8115114e02ac09c877b2475019e2aa80390b4a166c2d080670cfa17cc2f8873b181901f633e84f7084e1da2033c55500720a0c2d285a1008a019c1fe801b04fe421c2f985f10dda1f7a033c0390026169403d8017086a14a40458c0d0ca61bea01cc0ed002600e406a80c700f612a42138df300720f14141806700fa33142d280450eea030a076c01300720354213859b0b421c6c02f884681ab00e41e2828300ce01f4662813f04fe0f2c7d1816100260e942cd85a100f6005c21a80d50a52022c071800d190e14cc12b805f13ed038e1548f6881ab1da439a85551431019e01c83cb1f4605841e280130b36168400b80ed086a038c06a851d0cfa019c30382dc81c700e46d685a5008a038a076c039079636b40b083c50b4a011406380d501c7067c24340d5a3464db47ee40c7802600e4213827f07963e8c8208161078a0e942cd85a111320fa41f3810b24f61114449403984fe004c07e807700be0a0c00b843908661694022919d01c203543818039200209d419582e48073005c00980fd00be0a0c022843300ee038421c80d50e06273c1e480650be217cc2d283ff0622381437680c3001a16a401c407d8b4a01143be845b059101ee00983ff018e01f403d83a5002e101c2ad81b7084e095c32a40c7850603b4680807b002e031c09e804b05ce0f1c5968413008a038a063c07b002e031c07b828f027903de00b853e818f005c29f82f1008a031c3ac80f709fa0f6a07bc0170279031e0768d01228e005c09e801304fe30341a7835b06660bc427e851f1f6e0f6c02282fd01ee0acc36f8ae1057e19043b8828480f7031c03d80ed8506046a063c3d70026005c03d8433008a07ec03b80ef02a2298c14c4015802a4c5205ac829143d02be02187ac80a7005c029408d84fe08aa029c27f1fe60972023c35d252d005635a90aa8027014c057808d008e00647408671181a005400983d510c2469c6678146808f02d40578283002e011c049853f018d011e05780b50506011c063806a816b023413f825700a602bc2b68015002602d400c810d181a04fc38485f71d26162453283d4816b005c0468053015e0a3c09e827f04ae15b481a828306ba03b409380b5104e3ecc3514127811a0a0c02980af206a15b413f8257002e0a3c09e835d01da0c2c38f818f1cc903b678f8cf70c6244743ef8c77211a3eb2057c013002e104404682830252005c2f580af02ae05640a88077008a273c13f812701da09743108799041a287c57c8627104e0a844f4852b1b8a36dc6a486af101503b613f80af008a01dc03c808d02b2055c02982830252004c076871b0032146408686cd0d86303409682a1103a0c6437c81d681db023414181cf05e202bc09381f906660dc43ca8779008a014c309801506ba03b4413896111960a2c15e4127811a0a0c13f80af008a01dc03c81cf02b6014c00a801701de124c1ad834f019221fc19991cd024e0c2c4b0808d17e6173c3af889b042a098a093c045002a02346068cf7063230d2057c01507ad014e0ad8015015e049c029817595120f52093c0af050600548c982cb008a0de4076812702ea04a400a83d7011a464c60684511e2627120bac3231a79049e07680152326143409340ed95fa11ea057c08d025200540ab8151008a02bc1e38d012326133409380ed153a2102076c129002a004c00b80ed0cbe380c20e84031a2104a60948013002e342a094c08d05e20a0c0e7801707b613f409e823106f102d600a871f1f7e13d43ae40158b4a0054046814f0022055c60680b5228217cc2f880450b42166c1e7852d062e05d47c886fb175643da05ac015228202d400a85f30be202340d380450586123c3c9800d1fba1a9c37d84c502ae0f3a05ac0150be617c404681a7008a0b0c29d848e802b02d42f985f1011a004c09486ef002a05e40cd8c6705063eb408d8ba4833702342d28129078a3314606417982520114161856b016a17cc2f8808d034e004c2488793142a00343538fad09f104a604681a7015d02d604681a7079602be02282ec811b0a0c0468d01025202bc05a8045060a21441618dad00f2019401389c51dc63ed2046c129015e07e4022875d00ca02d40e7858d0b4a02340938091186104a605a824c81cb095c64340b5808a004c00b8c9b060a2142009c0450025016e0ed88ca80a7005c10e402f846a0a02010c0170bd602d46d84013805e004c029802100b5014e0178d0100a6004c14181f901ca3c3c09440e5850616ac13f875f0eba019402c839705220f3438880171dee097419983710f2e1ef41cb9335006a0f642f583a9151210fc6e888f1090a03946f88375178900be0098ef7002e16342d28129005e01941e5875d024e4cd412e82830666073c74380918f2a1d9411e402f80261694094802e80a7004c02985a5012204a61418850812302bc017c0fd0b4200bc2674053802602bc029805b802e4df42fa872310a203f456b84ce80a7004c05780219742) (q (ReplayFast.packedGroup 6 0x6486986cd23b63d441ef852680130024083423b80121eaa0efc00903bd08d600482668143002405042318012227a0b1c00902c502f600480bc813b002404e408980120222115c0090b8d06560048194843b0024122421780120ec2003c009000d014600480508417002422041bb801206ea0bbc00902ed07fe004837683df002448e41eb80121c520f4c00910e9075e004885c83a3002442b41cf80121d0203ac00900e90726004836a837b00242bc41b9801228a20dbc009257d06a60048e70834b002441741a3801220b20d0c0090ffd067e00487fc833b00242c0419b801228aa0a4c0090291066600487b8832f00243a9418b80121eda0bcc0090ead05d6004875082d300242be415b80121cfa0a5c009254d051e0048738828b0024369414380121cba09ec0090d6104a600493d0824f00241f8410d80124aca07ec0091ff103de00485a681eb00244f740f380122b72076c00915cd039e0048ab481cb00245b440e380122d2a070c00909190366004847c81ab002450940d180122c7a067c009166d032e0048b94818f00245c840c380120faa060c009078502de0048b2e815f002455d409780122caa04ac009169902360048b8c81170024562407d80122e5a03dc00917c501a60048b2280cf0e2c56189c480c3228c0d48dbe80ab00245f4405386ae1c742c540459a2e1c74183888880733bbc3d088010f4e1d1c3ce8eff0846158c41a89b1081a27cc9e080e7209d00d60048c92805f15d40248a5f0b2900a600480ce80432814055401b806e4b0200bcfab0c69004e3a4810b0e61003600481bb08ca16ca004c02910ca00240108029001a004c141871b10c217646808533002e22841eb840b074649ec0cf916d07a9005e0148013001a218401c871b005e008400d8035074617644238671002e10d47148fad113100e6014800d0026008428e83d5002e00a400682830e3621840048c0d21163edc00d8035004201142c4840b199e00e40b4885f1d7e42ac441865f082603a465b40398052003438d8009181a422c7db8d01028600bc2b4403580521c6c0068013002e10e428e9108805f0024014800d0e36422c03d804520560554057400980420034009802905061c6c43085d921163404299886f01fa0e941d18217001222ac0718160801300340148861004203f4437807b005e025c004402f801a00a4141871b211600bc0308520805f0034014802110c221bc9858055050100860068039005e004c014806500b239844308a650d5e0ffc00b85eb006a0e743d08801004217244784039801a00a4430802f10de29941418e74805f0034014886114ca0a0c0ac807900ee2194205802f00520034009871b10ca30348458045002e10cc1e680cb107500be0148013001a0a0c38d886114ca21942058ccf078e0e8c07a8427181a05648458151037a3404299870b008a121c009800d0052218453283ff0b6100a6141807b0026005c0148439181200346808fb5086614a427783e9005e01141eb83cd00ee4f34637803900ce01142438dac8073003468082f11eb6022a017c02f0392004c00b8029087210cc0068d0100f60114604852902d200e41f483d71aaa01e403b902b191a01a201cc013002e10cc03d84390a520fa41f3800d1a0203641c5402f8026005c01484390866003403d80450a5213bc319935f0bb20c141eb8c35028a062a014c03900f600bc29480530052467c0358645011900a6029807d00f6004c0178529084e00a49d1407d80a601f4035808d807200bc27e807b008a07a43ad83db16a101f6009803900f600bc294842700524e8c322806a805301ec009802f0a520e8c1d2800d1a0240440cf8b2d08ea00a4128821680a701ec017805321d10026396800880a701ec009802f0a52109c1d1800d12c2305c1ae8257016e0a5c6439011090100e6025802f80260e8c00689611a0201ec0228017086a00bc01c871f26be1a8c5fb8ccf0c06014c3b988ca807318cc017c27f0072004c1d282a9001a01f46808fc300fa00e40e4800d00f602340a983a126162764017408d802600e41d2807b008a1eb2045c0450efa116c068407d8072022c0094039801a34048a3800d12c2340403d804500720bc4061807d078e243c2488b2d0902232c200407d80720bc40b04039802e004c21a8039011a01f4022800d07aa407c4b08d0100f604fc7d682ef0902124427b807102d102361cb807b008a019402c8077069609fc41380e1143d01f601c807d078e331203ec0390296003468083d5012a00e40a58fed1e2600340098017086a0e8c680807d025a03cc94c407d801a05d201cc39700720194606805880cf09fc05a4039981a0582006c5a100ce14540068039034e004c1ff80170bd617cc03e83c902ae0f2c0ac89cf11be0234194832d064e35ec6408beb26d1023601c81a700fa0f2c0ab8045072620c203ec03900f601f400980c10a52005c21a808d1f5a031c37882830b4a011460682df1196014a060c0390182004c06386f10be6168403381a70b36211c5d8842701c90306063807d00ce0f3c5ef80390b42069c03d807d0026005c21c852900ce003446f808d018e1bc42f9851505060bc42d280451aaa1d6442d885f033219a444a81971061023603e806700720a0c03d80451fba02347c880c0818f01f4033800d002600e403d8017075e) (ReplayFast.packedGroup 6 0x21c0ad8149264e02ac07a8099002207ec06281390662494404b90dd01d902ae0c38087000e135c052815b0292036406880ab00d20f849d181df015b028c28e8ae88157021c32080070f161f8c3eb876f0fce1f3c28884d701b2116c0cc815b025640247f384690dc20f6441084c1089a072c13280e6810f029405580ff0156021c05580a50066042404b40a582b60ccc06e80ad014a02ac098800709fa0ba40db84d101a1029606e81390e2e0ccc06c85b7015a0d6c05280f4815b037419980d903ee025c08e80ab02da1e5c3f480ac82db07fc09c411d812e037409c83330213056c174905b01a21e5c3f4808901ea3e242688006811300440fd807501120e4c00340dd82b6052406c834906ae0d540ef80dd0156080c48f809d205d02963f480a481ff260c09c40dd89ae001a043c36f066600cc04b834502ee021c07a40ad913a001a052c78b000d028e1f08adf100e14748c7817d0aee45c204dc0bd07ad02160138ca880c700a4058400588ca17a400280ab00c6178400c8719026205240ad88070a461c4c180819f010a0ba42e6408589a23fec3f387cf208a1a942ea406380c60c0400280ab0292056c1f080852702078483440858292018c180815b0a1e0f842e684d1010a026c2f283492745026e03183010292056c1f0850f0b9a134404287070d5e00140558aa5033e0cfc0b68ccb013605fc817408582723fa4199833927461792031c0050156136c283815b05d21734268904d033e02c404382f1061a0c2c031400588ca0524386865d0bd2135c06e830109fe00141cb83a3010a178434992630146173432084690ee212bc35b87cb0bde206c2e240a382b605241db81ad0f4a2cb2042c14907460e5c2f484ff09ae06640ad80ad033e1e2c0b781f30fce1f8c3f287c90fae1d540c083d9010a31640c8833302324e6407f85cd261e11a430984ae810b0f642f1878b0fce1f2427f84d70106028c0c4808509621bac2348449076e1732051c78b0fca1d543f187d703e605bc27f843b032604749cc80a30b9a1d0c2348f010d2d02160f983330312346c30984b4800b05242328085000a178406293fe800b001404284650bd2197400883b4800b04241ec8085030e119406e83010bd2135c0cc81490c22182c386865d04164ffc31985e10d26498c10d85ef0bda17042df800518e634243f8863d0149001608c859f000a3e3a10dc69309fe3a7435b849710561e3c683420b810a03140a44109810a44940a4408588ca17a406e830109fe135c0cc815b033e1e2c0f987e70fc61f3c3b787d703020f6422685090ba24e642e6864108d212f426083a903961124084808504c906060b784ff02b63f9c27085cd08ce4eaa06ec4650bd2135c0ad81490e1a19741f080dd085e147c28e819f0bc221e43c587e70fca205c40793990b9a4e8c199820a81bb056c0a483e101ba178c26b865d072e0e941d1818110961b3c3e38691033e13f423385e10f16498c3f387c9095d082e32086bd24c6134c2f7866683a3470c105406f8436012403741b5967201520c6c79f0f8901663c3842e804f019402c8db3082a07440da8d29006e009c2b2839f0f4220041cb805f12aa0f340c682571e5235f20c6c1bb1b66019402c81b51a5200dc013824b04b24e1c669818d0249092e6d98df11af907460da8c8f1a52009c03280591b5a36d42b88d8d03a20f2418880070496119420941d1804e36b4343866503a1049601b8565024906d66d9802700ca09340da805f12aa001a126c41500b106d60da806500b2159401383990f4220043d188090f3a1efc6da8077007636b455885cb1b5215044398625055236ac3328d8d224212e41e48da6836b36d46d686af0d6a368c0da824d0d0e1994055424d804e019402c839700a2096c008902f028506d66da86b31b5e1abc03280590aca009c1cc87a30faa00441cb8dad0c3606d41e48da7083e36ac6238c08836b36d435a8da300ca01642b283990f4220046d8825b04ae334c2358d7c804f019401380591b5a12240da8daa84971a1c34283c9089e050a10ac0070b1e02ac5a48bdd146a08541a385ef1c15008632e8033040a260c01042459ac21d2c6be421d889a0152082c105028508462da812881f3158c07c41c182360a4a0cec27104de3f543258320820f097c02a4105828e146c0bc4061823e051a006c061016204f402b82e9001a06ec232854b08b200cc0ba833309a2404a030c0b103760184232854a80c306ec09e82e9001a015c1a2906700c21e5a033d07500a901863f481bb1f12119426884ec80af06ec23285568013017c033842707ae070402b8067003210ac28e86c10d8e1b34004819d0bfe09748e89157076e393c083915700f21fca004c0670032148c21584270a3a1b0436386cd09fa097437a827b23a209b4123934b18be084444a80610ef6041400484711b45084680082f12056084420980090281084679f83db0271070603384270799041e413854280cf017c36386cd020e3d5c0339135167e0f5a033c019020e13bc36680671f96181431a856d22721b1c360805f0536070410883cd0c0a434c1fc821d076e393c4d98f870419070630286350ada0f5a033c0190d9a1b1c36081071eae017c14d825d21a60fe4277879b04aa29b410e826904f624cc2ff81c10ada0edc72788e707ae05640338060820f)))) (q (q (ReplayFast.packedGroup 6 0xec1128ebe8077015400f809900d200a41bd8005005600240ab8307082e3e44112804125fe0d1c01d84d715a5010626b89e28077105c0ab8005060e0bc4101833b007627240ed8a7d07ad00ee02080ae80130154034808b0d7e0c1c014803b011e449c83584211ae615b412c80090865023e02a8099040601a41c0830701161afc47c86af0052434c09b8417005600141bd803b003e023c338856d25423cfc0d484cb062e10ec0fa8413258e0e9408f842d084e086466483c701d24c545fc8ca2811f015404c820300d20e04183808b0d7e23e401490d3082e00ac002837b003e4a8479f808f012e34b40028f3f09361abc0f38d231a6e21ec1198009194204bc0a88d0c812f128c1568d90811f0764695408b882e01540348005060e0dec2b48f39114d00ae02f801300d200ac0ab8393082d00ae0348029028a017c0098055040600ac8488c1f1192105a015c0690052051402a8203060e466c02f8013000a0e041bd914d00561bcc1e784171bde39a464491f0805701a4014814500aa080c183919b000a0dec02f80131bde453401d812907020264368808b075a0f3c01591f1082d022e00981bd079e111c73d902e80d30154028800500d2007c045800b011e009a045c05500a201a40b0800b0026015402f81651f82007c9908005011e05140d98cbf1fae18e41ce825704b60cdc3ce81c31af901a602a820300d2022c88a8fa318b9022e00f80050116023c00f80272615023e18182f51571022e02a8203003e1c844c1891f013a3ee412b8e651ba22ed44788eef0f3a3bfc121824480d30154028c13f0406057c7a18657013230aa020c6e3157900ee27d84650115007e0798598801700ec005801e807701044c1803b0016017c02a8033012e1bd43ec89df00190106005829280770584005c05f0b46004c1e480510016001401d8329028500ee002803b00ee054c0a680410866096c3cf84bf1d85010643980250285002e1b490a90016015200fc013079e41042ce816100be1a1400f825b20821bfc0b4805520aa10cc4488ed9279a06c480d401f80be1a14034825b0b3a168c058801307763c0c00f80410e324d5c3548e1704fa0152020c2e9000a02c4512852d1a0a513491580a8803f0f8c354902e802715ac02080f7028a007c00983cb00be096c002808f0692031c068839105a2098422880e9077a104a047c3c5002601042b580050252018c02a8173215204846d6404180260f2c020401f8796004c00f8041817a058200fc56b01fa017c00983c50796007c02190411892010425f80d880830f2c009856b01fa07f482081290eda051402f80ad04060e0c76582a501b1007e50e8013834e15ac1e58013003e0dec05d81fd212202aa00fc01300820f140d3856b07960154854801f1f5a070404782472272097400280cb0096051c0bc8b110285032e07e81fd1121023e00f83c500aa42a400981a70ad6001404780fd03fa21f4448848716b9023e00283cb038215ac2ce804b028e21140a1811f0a61007e00983cb2121004e020801f04ba0804009401f817a15ac07e816a80271144002804300820f140d3856b04ba425406590a9002621243cd801f011e015480e84272006345c3c084a91b35032e22883c50ad6010412e8211098e02f42434041878a069c2b5804104b60014065801127ce185c36b8013055204146cd40cb878a069c002825904b615ac453912b019600a485481431e2e1242065c1a70796096c00288a70ad603f40fe909101ce0722063c57b112e1562056c24100a9029613d8c5c802b005497f409784b600fc15480d8811b09a4985408986c24b1a03ed1c321ed019e03181730009018e03180a500fa001c2688067011901f6232806300fa0f04268849e80fb0294033c2e90345018e052806300660d6c0fc81a30342045c056806708ca001c1a886a50455019e019833301c20a1424f87131ff616140024063824e018c0fc8067142214e43f187d70346045c03e8465072a0424142407d8346018c08b812703f2019c50885390fc61f5c03e8109018d018e03380a5030e068c04483951086127c03182850d261134854934b07b20ea41e0817b038e137c0e2809681131194044811680cf068c03381a080bb017407e40a581ea068c07f80e1019607dc38780a501aa0014181800709ae1e2c288861f0fce034c40b808d0cd60edc31d8b2c814b03fc06580050342001c07081f709ae17e403e92530fce205c0d180f50606410c05280cf264e023207fc0f508ca06841cd858f01fe001424f84d718a6187c212866d018a205440785f9072a22cc0f6801124a214dc34a833d0d7103fe232839b01fe03d208ed40100a9042683f83d9043903fe181800481f72d1447840f58a9603ce23281ba81db1bd402a40e78702127206ec8d31b4903667618004819b151c2a7857f0b06161c0668a0881a309d400240ab81560e041bf8bfb000902ae4e58004814b1904269927e812f4b9c3ed40699f72017ca2a4005800a01a2043c7e70f9e130c1d4844b08920324379836280d305240ad80a5010e02ac0798007012e03d4288878b01a21f8c625939927561f5c03483d901f5025e00380ab01e6021c32e80d903ee026406e81ef244a025a068c0d1000e135c06c81870f161f9c3e79045098601a41d483e12746230c28e81de81bb17e40a440ab800e) (ReplayFast.packedGroup 6 0x3ac9b48c811af6108c960400180020c3400a800107020dfc00c801f07ae434c09b845118fe29f40cd804f07a9007e13d80008033000400a837b0032001413d80690086264200ac001061a00041c0837f06f600640029091060e307c00a90eb003e021a00ac15d02763eb48488005114e2d745fd8f390c1a4c3c2b4826d00d2005444240018002026c000811900aa097c0318019000a0bc4187814f005e016c1a08057206e1e543bc881700d6184c160828b025a497416c863b03ea4aac03d85c480d70bc4002801900aa015c0318119061e053c01789f7025a010e23983d6805f0ccc12b8b39011e1e543bc82bb0516030c1ea4001803200bc000805504be42447d6805b008e0082000c02f0002006400282f100c60ccc04787950ef20154848889124b2184c36682bd051643a2017c05504be018c00c800521223eb4017805b008e04342328648805f00141788063206e1e543bc830f027e424402a80190666095c59c889121261be414582bd0c26062c1a88135019d0006000830d00020e041bd830704f601a4017944f11ae31fc1eb402f803200143198991156601c200fd2ff2542414c15680d48003000400f805504be018c00c800500b60d0c1a08043004204c4114814b005e191a021c05500ae1b5c85988d70c2604b402180a9239d016e97f81d3195600c4037405780c60d0c1a0814b0c8e281c114802f88ba28b2000c01f00aa006400290911f5a000402b865d02620c2c0239127005d011e02a8247065e1bcc08e402f90664a842988205008e0a24655802f1acd015e3098fad00aa0014319804385e2018c81b87950ef242cc89c812d05160af419a834103490006848801f00aa097c00c80050dae010c92c81c9023a00043ec804700dd010e02192ff13ca0a02021c063251e052c6ca858f13a1007e02a806300320014178833304ae023c3ca8779003e046416282bb0c260a2c02b814f0085015e09892592042016c13c404384ae0154187812d1fea032200fc2f100c60ccc04787950ef2015400c800521223eb444886f90de6007c30982bd051604b409888ca803f1be419982f124b24764187812d06ba0a2c14b82bb03ba4f7c2b783a309ea05d200cc019003e0f5c1bf8307094a29f200fc0570032007c02180ec803f311c0ea918b003d010e05e805504de08c4187815511ce0b8c11086c506ba213c02183d68033029402b8005046201ac00c80d701c2229a00cc06b01da00147b8801880d70154134823100ae096c03580d70182038610783d681af3dd402583d28183015412f800501ae4662035c23100ae3dc418782e30d8a43a202bc0c100ae0c2486b405781820e04035825b000a015c05240c181c20302069cdc51afe1c046dd40c180aa09bc035825b000a3dc473d8019914e00641eb407b866a0d040e740198c2e00648d3406b81a603b418680d301da0e0400280e300af03047a18ed907a611448c58057218618ca02bc06b1b3a425436b8d9b0952355c53b8a050b1e135411d805700f5038e06980ed014b0dfc7d68307014902f605e830b1d35034e06980e18616435a069c37b01a605541eb805504de29f2069c37b000a0c3c1718f7100aa097c118825714a6320406980d781d632047dd8d7a81ab32841198d2281a73ae465d8ca1193a329c65a84ab01f1033e2b48142815f02bc02a40cd83a637142118cd480df370c655806f1acd03160628168819740940b440c986ba424c609805a818f15fc6ba8d148187424c06d90f6812b0c3c31986c9031e310404a40c187020b6c20d82710f6502de8358033236d02c60058144815f097c03740198ce200644d540ad8dca320203ec07d079902ae0dd833305e20dec03191af0f2a1dfc0ab830b05163ce4a028d5514ce2c6c54c400d810e0032054c1db0239027e1358a81143d01de03b851904de287c077882706b902761878075003219ec02a815102b2095c1ae819d104e08d463693f7143e035c1fe8529086e05a204bc1571bf644547ea826f026e2fea04acfa1061d007e00f842b1aa5023e1b891af0329022e13d8008810f09ec020403b8116096c199827b011e021c12b824501020df4002809d26122b0c5da803b050d023e028911481171c8413d930b0d064984066822680770d2412d827b00124d5c390802700764984343868905ea030c2a286130c76115c2e887130a2e208a01dc27b004e01dc101804100a2022c88a8721007603ec4c1809d1ba2107412b8bb5013e09142328df081170014028830305ea02262328094810f09dc6e840698082015202bc51703e6186c02b80e5016e0bdc06940578c361ddc45884d501c5010604c805700d202240dd87130012174404c80410e42154c014800b0d0e1a24309863b08ca116420488230a6901060f981bb0e26174404c820306ca0a0407984590812157c22f86430b2e01043f1876f22221fbc29a869306920b548cf8183047e099485280c909e21f041f085b30d36021a044c30700a101a699c830705e24d5c0dc828106ae1c7400481bb0ba202641b280f30aae157c0f9864300d201043f387e3102e1fbc34686d109da184c26b8ee680d313f42828088808320dc0ba403d8032144a01dc0bb00150026004803b08c2030201dc45f001100ae1db83cd06d2223c1d2803c803f10b41e6400980aa007c04c8069060e00ac00481571f22)) (q (ReplayFast.packedGroup 6 0x1cf40918def16b600cc018802108de1bdc0694003801a00040d38015001220fc32e8063020e001c178801304ba1a0402d8201008632ac6e28dc703a6359c0478cd51b1e36fc066850308de4434250820700921e5c2fd8dbd0d1a1e743c790270ace01fc359800301061392006c0010012167400a800701da35d473d40098002041c00a8007002605541878017001209640298f91001900260008007002a00140aa8107002e004c0d3816504ba08040918def212a04b44fb80091b8e359c2508b8b0d15005e06380ec802b001c0088007002a096c000867706660464178800500c6023c3ca877905760a2c2d18017037e042c08380330616103c6218019007a13ac09840199886041c01683330232018c04787950ef20aec145825b04ae0004009835d200647d42198068802f168c2ce8677070a11bc35d835c802b0ccc003811905e200140008063011e1e543bc82bb0516041c12b801322a6053c00a8059008a497401b8a16802b0ccc08c8063011e1e543bc82c50eca1634109805d04722a7a003c0010236001a006cebd142d001e00081a7001a005441f800500c6004c453828b16ba0e4c0b2865d05e20c2c00389eb235e32ac69581d30f2a13643bf8b1b08ca12b200ac001002600340b880050052095c12d81a7002600541c9830b1e0a11bc0168142801b0014000800d21223eb40d38013114e0e4c5ae803505160514187806305e216340838047206e0a8c7ca81850f2a00741c587650ef212cc2098239047a0af415d8dbd0f5e36e402681c91715003619980050002018c0d382f10026041c12b825b206e05c400a879505163dc43bc80590031000600b80230002260c01d800c8047008c00080170057009c002808b00a2010418182f501121062011c0170002022c020930b002e022ca0483d4802f008c000801700560012004c057001101a606580088083097c020405184be0142014c25f005101860b1800880b71f6400440599672002202ac25f1a19014e8e18008809f097c3d6404da22e0022025c25f045901168498008808709b4004403781b60022019c273001100be1238008805b179c004402380ce005e00b8001004e36c46d980231b4a096452a81ab1af9005e02a825f0002005c01381e31b6236cc01182590c2e35f46d483250fd5008e0008db100aa009c654801704ba1bd4669808d1aca00b40574017802e00040138005004600ae03182ff0019008e00280170002009c00dc17300c5005e00b825704b600140008063001a0bfc00d401f80c601540b9825f1b6635f466993351b4a090c3b3850a803732a46d88db31afa334c5b3855d0205005e12b825b000a0154000825f00c605cc6548db31afa3eec6694001802e026400b80050002055c02a815902a202e403c825f09c609bc06f826b018a14fc1ac925106b6006c0a1839300ea3e7200dc53f066601e40ab815901720d6433c806305e20f1c050828f10fa07ac1b987950ef2006c145818b1189006e94980ad1af630cc64080eb000e075c05340178036000400f801701e228bc13d825907020dfc1bd800502ae0544183830d0172083401186bf08423cfc01780a30056104c74481e7028100be14681430226079a011c8a70ade04443ee869911521bb444483cd25ae016200dc0170002007c517827b02ae085c078842d07460f1c1bd820d0036014c35f401f8002005c1bd801f04ba008c18690d30d7e1884106830707020dec13d8b09104e1a8450f80b5020222a408a93ab18bd008e000801706f60dfc1c08005003e0c1c186809702ae0974310820d114e0e4c04f8a810fba002402080b5115201140cb821505c1007e00b84b7000218841e3837b02ae0544186820d003615b412490d3016e3c44584401b8002024c0028157114e365401781150bde15a40034017800a00040ab806300aa05640a880b900f2097c00f8a2f04b6063412c820d00e6005c00d8dd7016e1f74753854701be30d200dc3ff00c64a840118fa7003600cc0108037021e0b5a00dc63300f61abc6958dc5003635fa00bc093014215b419a8341002e069200fc00102a2056402a8063000a055c00f86f5035e0974025820d04d6091c3ee86272542010c0f3401f80020154002801f009a013c03b81b50279013e0dd8157139e095c1c98015015613b47b8845d036a2a42026c01f05e200040318333011e1e543bc876504ae00140ab81590172054402a8065046e084c0278613057a0a2c026404f85e2018c199808f0f2a1d940328237042606d40ab83930285013603e809c803f0bc400080630666023c3ca876504ae015412f8151000a055c1e380a121520c3c02683ff07460254949804f037602b414582db003d013e032823d028615a43a78c811af603ac2f780a6809b01541e390a902d100de0118fa7140e14c401b80d2809700040a8815900aa06bc1068157000a01cc12f806304ba07a4135826d048e287c3ee862715f2059c9508043139e3e9c2b0879d0ec21efc02580331c8d012e9508f3f00c60d7c178830f00f60b1c0668d8f19aa34ac6b38dc51b7a023c092821f224212ec3cb81f1009a0732021c093014201ea000c04301320002021c001017e0f5c000825300960b2a017c2b91c05007e178806303a2023c3ca877900330aec0308142802b03ac9b48c811af6005477786af0f3a0d7477f9196802b) (q (ReplayFast.packedGroup 4 0xac000805f000a000c00080b1000e022c00480511fad0026003808b001a001400180010162004c1a4825704b647a419b839101ba00040098681001a001408c80070006012c02082232642002411782ab00723582006c003000202c400382030d1e23a453080d0800f0004001800b000e019c0134007800600140b080070006000402f80d90016004c031801b0162041c6d98da31b4a47a41a18a55082a00bc79285af1af900263408165010a36b46d98da51b6a4cd46698d7d0a163594250838704123e9401c80810f4e01240074007800a0004001800b0026006c6d9805f04ae096c73b801e8007000c05d800702ae002400080070792069c0098393000a2d74453831103c900261bd8002800f000c05d8003000e00140008013034e05141bf837b01160c1c04c914d001200fc099804f02164eac01281e48013000400981a70012000c1bd837f000e0514183919b0116053c04c812904ba015468b90030a5210e2004c007000a00040948001034e0754001837b01160974100837f0132053c02a8d17200614ac0368d9a800f0014001837b0002069c453814506fe0c1c8cd40038002000c1e4806505e216340318107206e02440304003800e00440008015000e0024002800d000609640ea80b3020e014c01f81a70b46167400981550552) (ReplayFast.packedGroup 0 0x4001800b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33788 : (runProg 6 (evenMask 217) (s33788,get4 s33788 0) p33788).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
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
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h40 h48 h76 h82 h84 h86 h88 h90 h100 h104 h106 h108 h112 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s33788 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3813,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z5132,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u40 Z1925 40),Z6068,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2943 113),(R (R Z7291 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4186,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5266 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2133 u106 106),(R Z6612 u108 108),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3118 u108 108),(R Z7726 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u1 Z424 1),Z4618,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1407,(R Z5553 u90 90),Z1407,Z1407⟩,⟨(R u48 Z2350 48),Z6993,(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z659 79),(R Z4831 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u88 Z1650 88),Z5731,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2632 113),(R (R Z7192 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z960,Z5162,Z960,Z960⟩,⟨Z1942,(R (R Z6184 u18 18) u82 82),Z1942,Z1942⟩,⟨Z2983,Z7585,Z2983,Z2983⟩⟩,⟨⟨Z262,Z4326,Z262,Z262⟩,⟨(R Z1285 u90 90),(R Z5300 u84 84),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2150,(R (R Z6731 u18 18) u82 82),Z2150,Z2150⟩,⟨(R u127 Z3154 127),(R Z7815 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z479,Z4690,Z479,Z479⟩,⟨Z1483,(R Z5575 u90 90),Z1483,Z1483⟩,⟨Z2384,Z7035,Z2384,Z2384⟩,(R u127 Z3297 127)⟩,⟨⟨Z706,Z4858,Z706,Z706⟩,⟨Z1737,Z5794,Z1737,Z1737⟩,⟨(R u100 Z2685 100),(R (R Z7226 u18 18) u82 82),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3982 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1037,Z5186,Z1037,Z1037⟩,⟨Z2015,(R (R Z6224 u18 18) u82 82),Z2015,Z2015⟩,⟨(R u63 Z3024 63),(R Z7658 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z291,(R Z4411 u90 90),Z291,Z291⟩,⟨(R Z1312 u18 18),Z5473,(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨(R Z2212 u47 47),(R Z6824 u108 108),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3209⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4770 u84 84) u90 90),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1512,Z5623,Z1512,Z1512⟩,⟨(R u49 Z2518 49),Z7108,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3359⟩,⟨⟨Z723,(R Z4888 u106 106),Z723,Z723⟩,⟨Z1810,Z5823,Z1810,Z1810⟩,⟨Z2764,(R (R Z7244 u18 18) u82 82),Z2764,Z2764⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4038,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1141,(R Z5236 u84 84),Z1141,Z1141⟩,⟨(R u48 (R u40 Z2045 40) 48),Z6428,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨Z3086,(R Z7685 u118 118),Z3086,Z3086⟩⟩,⟨⟨Z349,(R Z4486 u106 106),Z349,Z349⟩,⟨Z1375,(R Z5521 u90 90),Z1375,Z1375⟩,⟨(R Z2317 u47 47),(R (R Z6913 u18 18) u82 82),(R Z2317 u47 47),(R Z2317 u47 47)⟩,(R u63 Z3238 63)⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4808,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5690 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),(R (R Z7173 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3498⟩,⟨⟨(R u79 Z751 79),(R Z5095 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1899,Z5860,Z1899,Z1899⟩,⟨(R u127 Z2847 127),(R (R Z7266 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3823,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5139,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1930,(R Z6096 u118 118),Z1930,Z1930⟩,⟨(R u113 Z2953 113),Z7349,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4206 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5279 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2138,(R Z6656 u108 108),Z2138,Z2138⟩,⟨(R Z3122 u108 108),Z7744,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z440 65),Z4646,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1427,(R Z5558 u90 90),Z1427,Z1427⟩,⟨Z2355,Z7000,Z2355,Z2355⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨Z688,Z4837,Z688,Z688⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5736 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),(R (R (R Z7200 u18 18) u82 82) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),Z5166,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1957,(R (R Z6192 u18 18) u82 82),Z1957,Z1957⟩,⟨Z2990,(R Z7638 u108 108),Z2990,Z2990⟩⟩,⟨⟨(R Z273 u22 22),Z4350,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1291,(R Z5305 u84 84),Z1291,Z1291⟩,⟨Z2154,(R (R Z6752 u18 18) u82 82),Z2154,Z2154⟩,⟨(R u127 Z3165 127),(R Z7843 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4730,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1494,(R Z5584 u90 90),Z1494,Z1494⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z7041 u18 18) u82 82),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3318⟩,⟨⟨Z710,Z4873,Z710,Z710⟩,⟨Z1765,(R Z5800 u106 106),Z1765,Z1765⟩,⟨Z2700,(R (R Z7230 u18 18) u82 82),Z2700,Z2700⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3995 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1052 86),(R Z5213 u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2024 u104 104),(R (R Z6232 u18 18) u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3045 127),(R Z7665 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z300,Z4422,Z300,Z300⟩,⟨Z1343,(R Z5488 u106 106),Z1343,Z1343⟩,⟨(R Z2237 u108 108),(R (R Z6884 u18 18) u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3216⟩,⟨⟨(R u79 Z556 79),(R Z4775 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u86 Z1528 86),(R Z5636 u106 106),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2526 113),Z7122,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3393⟩,⟨⟨(R u15 Z732 15),Z4896,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1854 100),Z5835,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2777 u22 22),(R (R Z7249 u18 18) u82 82),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3710⟩⟩,⟨⟨⟨Z153,Z4130,Z153,Z153⟩,⟨(R u88 Z1156 88),(R Z5241 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2084,Z6540,Z2084,Z2084⟩,⟨Z3093,(R Z7692 u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u40 Z366 40),Z4510,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1389,(R Z5530 u90 90),Z1389,Z1389⟩,⟨Z2327,(R Z6969 u118 118),Z2327,Z2327⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z619 15),(R Z4815 u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5695,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2569 113),(R (R Z7178 u18 18) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3521⟩,⟨⟨(R u79 Z755 79),(R Z5106 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1906,(R (R Z5886 u18 18) u82 82),Z1906,Z1906⟩,⟨Z2855,(R (R Z7271 u18 18) u82 82),Z2855,Z2855⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3848,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5143,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1934,(R Z6152 u108 108),Z1934,Z1934⟩,⟨Z2961,Z7426,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4226 u84 84) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1241,(R (R Z5285 u84 84) u106 106),Z1241,Z1241⟩,⟨Z2142,(R Z6676 u108 108),Z2142,Z2142⟩,⟨(R u63 Z3126 63),Z7758,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4654 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1447,(R Z5564 u90 90),Z1447,Z1447⟩,⟨(R u48 Z2361 48),Z7015,(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u63 Z3271 63)⟩,⟨⟨Z693,Z4848,Z693,Z693⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5744,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2668 u36 36),(R (R Z7217 u18 18) u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z979,(R Z5173 u106 106),Z979,Z979⟩,⟨(R Z1972 u104 104),(R (R Z6202 u18 18) u82 82),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z3013 u90 90),Z7642,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z282,(R Z4370 u90 90),Z282,Z282⟩,⟨Z1298,(R Z5419 u90 90),Z1298,Z1298⟩,⟨Z2158,(R (R Z6758 u18 18) u82 82),Z2158,Z2158⟩,⟨Z3182,Z7850,Z3182,Z3182⟩⟩,⟨⟨(R u76 Z496 76),Z4757,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1499,Z5599,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7045 u18 18) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3324⟩,⟨⟨Z715,Z4878,Z715,Z715⟩,⟨(R Z1787 u36 36),Z5808,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2719 49),(R (R Z7235 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4014,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1059 86),(R (R Z5224 u84 84) u90 90),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2029,(R Z6276 u108 108),Z2029,Z2029⟩,⟨(R u127 Z3056 127),(R Z7676 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4442 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1361,(R Z5493 u106 106),Z1361,Z1361⟩,⟨(R u48 Z2243 48),(R (R Z6904 u18 18) u82 82),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R Z3225 u118 118)⟩,⟨⟨(R u76 Z599 76),(R Z4779 u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u86 Z1535 86),Z5655,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2531 113),Z7133,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3420⟩,⟨⟨(R u79 Z743 79),(R (R Z5059 u84 84) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5842 u106 106),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u63 Z2815 63),(R (R Z7254 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3725⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4146,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u88 Z1162 88),(R Z5252 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2107,(R Z6564 u118 118),Z2107,Z2107⟩,⟨Z3097,(R Z7707 u108 108),Z3097,Z3097⟩⟩,⟨⟨(R u88 Z391 88),Z4530,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1394,(R (R Z5535 u90 90) u106 106),Z1394,Z1394⟩,⟨Z2338,Z6976,Z2338,Z2338⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z634 15),(R Z4820 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1627 u24 24),(R Z5718 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2594,(R (R (R Z7183 u18 18) u82 82) u108 108),Z2594,Z2594⟩,Z3540⟩,⟨⟨(R u15 Z761 15),(R Z5113 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1913,Z6008,Z1913,Z1913⟩,⟨(R u88 Z2892 88),(R (R Z7282 u18 18) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z924,Z5157,Z924,Z924⟩,⟨(R u40 Z1938 40),(R (R Z6172 u18 18) u82 82),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2977,Z7441,Z2977,Z2977⟩⟩,⟨⟨Z244,(R Z4250 u84 84),Z244,Z244⟩,⟨Z1277,(R (R Z5292 u84 84) u106 106),Z1277,Z1277⟩,⟨Z2146,Z6700,Z2146,Z2146⟩,⟨(R u63 Z3140 63),(R Z7764 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z459,(R Z4668 u106 106),Z459,Z459⟩,⟨Z1470,(R (R Z5569 u90 90) u106 106),Z1470,Z1470⟩,⟨Z2366,(R Z7030 u108 108),Z2366,Z2366⟩,(R u127 Z3291 127)⟩,⟨⟨Z697,Z4853,Z697,Z697⟩,⟨(R Z1733 u36 36),Z5752,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2678,(R (R (R Z7222 u18 18) u82 82) u108 108),Z2678,Z2678⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z992 u18 18) u24 24),Z5180,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R (R Z6214 u18 18) u82 82) u108 108),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R (R Z3017 u90 90) u106 106),Z7648,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4390 u90 90),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1307,Z5441,Z1307,Z1307⟩,⟨Z2191,(R (R (R Z6762 u18 18) u82 82) u118 118),Z2191,Z2191⟩,Z3200⟩,⟨⟨(R u15 Z531 15),Z4763,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1504,Z5606,Z1504,Z1504⟩,⟨(R u48 (R Z2477 u47 47) 48),(R (R Z7050 u18 18) u82 82),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3351⟩,⟨⟨Z719,(R Z4883 u106 106),Z719,Z719⟩,⟨(R u100 Z1797 100),(R Z5817 u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2744 113),(R (R Z7239 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4026,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5229 u84 84) u90 90),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u48 (R u40 Z2038 40) 48),Z6292,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u127 Z3063 127),(R Z7681 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4466,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1366,(R Z5512 u90 90),Z1366,Z1366⟩,⟨(R (R Z2266 u12 12) u36 36),(R (R Z6908 u18 18) u82 82),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,(R Z3229 u118 118)⟩,⟨⟨(R u76 Z608 76),(R Z4799 u90 90),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1542,Z5660,Z1542,Z1542⟩,⟨(R u113 Z2538 113),Z7162,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3458⟩,⟨⟨(R u79 Z747 79),(R (R Z5066 u84 84) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1871,(R Z5850 u106 106),Z1871,Z1871⟩,⟨(R u127 Z2837 127),(R (R (R Z7260 u18 18) u82 82) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3735⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4166,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1181,(R Z5259 u84 84),Z1181,Z1181⟩,⟨Z2125,(R Z6584 u108 108),Z2125,Z2125⟩,⟨Z3108,Z7719,Z3108,Z3108⟩⟩,⟨⟨(R u1 Z414 1),Z4550,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1399,(R Z5540 u90 90),Z1399,Z1399⟩,⟨Z2345,(R Z6980 u118 118),Z2345,Z2345⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z648 79),(R Z4825 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1631 u24 24),(R Z5725 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2621 113),(R (R Z7187 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3566⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5124,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1920,(R (R Z6034 u18 18) u82 82),Z1920,Z1920⟩,⟨(R u49 Z2920 49),(R (R (R Z7286 u18 18) u82 82) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3814,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 (R u76 Z790 76) 79),Z5135,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u40 Z1927 40),Z6072,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2946 113),(R (R (R Z7292 u18 18) u82 82) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4194 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5267 u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2134 u106 106),Z6616,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3119,(R Z7728 u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u1 Z426 1),Z4628,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1409,(R Z5554 u90 90),Z1409,Z1409⟩,⟨(R u48 Z2351 48),(R Z6996 u108 108),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z660 79),Z4833,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1655,(R Z5732 u106 106),Z1655,Z1655⟩,⟨(R u113 Z2633 113),(R (R Z7194 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3873,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z962,Z5163,Z962,Z962⟩,⟨Z1943,(R (R Z6186 u18 18) u82 82),Z1943,Z1943⟩,⟨Z2984,Z7631,Z2984,Z2984⟩⟩,⟨⟨(R Z270 u22 22),Z4334,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1286 u90 90),(R Z5301 u84 84),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2151,Z6740,Z2151,Z2151⟩,⟨(R u127 Z3162 127),(R Z7833 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z480 u12 12),Z4706,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1490,(R Z5578 u90 90),Z1490,Z1490⟩,⟨Z2394,(R (R Z7037 u18 18) u82 82),Z2394,Z2394⟩,(R u127 Z3299 127)⟩,⟨⟨Z707,Z4868,Z707,Z707⟩,⟨(R u100 Z1750 100),(R Z5796 u106 106),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u100 Z2687 100),(R (R Z7227 u18 18) u82 82),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3990,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1046 u22 22),Z5190,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2016,(R (R (R Z6226 u18 18) u82 82) u118 118),Z2016,Z2016⟩,⟨(R u63 Z3025 63),(R Z7662 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4414 u90 90),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R Z1313 u18 18),(R Z5474 u106 106),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R Z2214 u47 47),(R Z6827 u118 118),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3210⟩,⟨⟨(R u79 Z550 79),(R Z4771 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1513,Z5630,Z1513,Z1513⟩,⟨(R u49 Z2522 49),Z7112,(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3372⟩,⟨⟨(R u15 Z726 15),Z4891,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1817,Z5825,Z1817,Z1817⟩,⟨Z2774,(R (R Z7245 u18 18) u82 82),Z2774,Z2774⟩,Z3704⟩⟩,⟨⟨⟨Z139,Z4042,Z139,Z139⟩,⟨Z1142,(R Z5238 u84 84),Z1142,Z1142⟩,⟨(R u40 Z2046 40),Z6456,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z3087,(R Z7687 u118 118),Z3087,Z3087⟩⟩,⟨⟨Z353,Z4490,Z353,Z353⟩,⟨Z1376,(R Z5523 u90 90),Z1376,Z1376⟩,⟨(R Z2318 u47 47),(R (R Z6914 u18 18) u82 82),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u63 Z3241 63)⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4810,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5691 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),(R (R Z7175 u18 18) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3508⟩,⟨⟨(R u79 Z752 79),Z5100,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1900,Z5861,Z1900,Z1900⟩,⟨(R u127 Z2849 127),(R (R (R Z7267 u18 18) u82 82) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5140,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1931,(R (R Z6102 u18 18) u82 82),Z1931,Z1931⟩,⟨(R u113 Z2955 113),(R Z7351 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4210 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1235,(R Z5282 u84 84),Z1235,Z1235⟩,⟨Z2139,Z6660,Z2139,Z2139⟩,⟨(R Z3123 u108 108),(R Z7746 u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4649 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u76 Z1430 76),(R (R Z5559 u90 90) u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2358,(R Z7011 u108 108),Z2358,Z2358⟩,(R u63 Z3268 63)⟩,⟨⟨Z689,Z4838,Z689,Z689⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5737 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2645,(R (R Z7201 u18 18) u82 82),Z2645,Z2645⟩,Z3595⟩⟩,⟨⟨⟨Z35,Z3878,Z35,Z35⟩,⟨(R Z967 u84 84),Z5169,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1959,(R (R Z6194 u18 18) u82 82),Z1959,Z1959⟩,⟨Z2992,Z7639,Z2992,Z2992⟩⟩,⟨⟨Z275,Z4358,Z275,Z275⟩,⟨Z1292,(R Z5310 u84 84),Z1292,Z1292⟩,⟨Z2155,(R (R Z6753 u18 18) u82 82),Z2155,Z2155⟩,⟨(R u127 Z3166 127),(R Z7845 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z484,(R Z4751 u84 84),Z484,Z484⟩,⟨Z1495,(R Z5585 u90 90),Z1495,Z1495⟩,⟨(R Z2398 u112 112),(R (R Z7042 u18 18) u82 82),(R Z2398 u112 112),(R Z2398 u112 112)⟩,Z3319⟩,⟨⟨Z712,Z4874,Z712,Z712⟩,⟨Z1782,(R Z5801 u106 106),Z1782,Z1782⟩,⟨(R u49 Z2701 49),(R (R Z7232 u18 18) u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3998,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1053 86),(R (R Z5215 u84 84) u106 106),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2025 u104 104),Z6246,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3049 127),Z7666,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4426,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1355,(R Z5489 u106 106),Z1355,Z1355⟩,⟨(R Z2238 u108 108),(R Z6896 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3219⟩,⟨⟨(R u79 Z557 79),(R Z4776 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1529,Z5640,Z1529,Z1529⟩,⟨(R u113 Z2527 113),(R Z7123 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3397⟩,⟨⟨(R u15 Z735 15),Z4897,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1860 100),Z5836,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2778 u22 22),(R (R Z7251 u18 18) u82 82),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3713⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4134 u90 90),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u88 Z1158 88),(R Z5244 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2093,Z6548,Z2093,Z2093⟩,⟨Z3094,Z7693,Z3094,Z3094⟩⟩,⟨⟨(R u40 Z368 40),Z4518,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1390,(R Z5531 u90 90),Z1390,Z1390⟩,⟨Z2328,Z6972,Z2328,Z2328⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z620 15),(R Z4817 u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5699,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2570 113),(R (R Z7179 u18 18) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3524⟩,⟨⟨(R u79 Z757 79),(R (R Z5108 u90 90) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1907,(R (R Z5962 u18 18) u82 82),Z1907,Z1907⟩,⟨Z2859,(R (R (R Z7278 u18 18) u82 82) u108 108),Z2859,Z2859⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,Z5145,Z917,Z917⟩,⟨(R u40 Z1935 40),Z6156,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2965,(R Z7429 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z237 65),(R Z4234 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1259,(R Z5286 u84 84),Z1259,Z1259⟩,⟨Z2143,(R (R Z6684 u108 108) u118 118),Z2143,Z2143⟩,⟨(R u63 Z3127 63),(R Z7759 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4662 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1452,(R Z5565 u90 90),Z1452,Z1452⟩,⟨(R u48 Z2362 48),(R Z7027 u108 108),(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z694,Z4850,Z694,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5746,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2670 u36 36),(R (R Z7218 u18 18) u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,(R Z5175 u106 106),Z980,Z980⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z6204 u18 18) u82 82),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R (R Z3014 u90 90) u106 106),Z7644,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u86 Z283 86),(R Z4374 u90 90),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1300,(R Z5422 u90 90),Z1300,Z1300⟩,⟨Z2159,(R (R (R Z6759 u18 18) u82 82) u108 108),Z2159,Z2159⟩,⟨Z3194,(R Z7851 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4759,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1500,Z5600,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7047 u18 18) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3325⟩,⟨⟨Z716,Z4880,Z716,Z716⟩,⟨(R Z1788 u36 36),Z5810,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2738 113),(R (R (R Z7236 u18 18) u82 82) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4018,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1063,(R (R Z5226 u84 84) u90 90),Z1063,Z1063⟩,⟨(R u48 (R u40 Z2032 40) 48),Z6280,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u127 Z3057 127),Z7677,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4450,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1362,Z5508,Z1362,Z1362⟩,⟨Z2245,(R (R Z6905 u18 18) u82 82),Z2245,Z2245⟩,Z3226⟩,⟨⟨(R u76 Z602 76),(R Z4781 u84 84),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1536,(R Z5656 u106 106),Z1536,Z1536⟩,⟨(R u113 Z2533 113),Z7136,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3451⟩,⟨⟨(R u79 Z744 79),(R Z5061 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5844 u106 106),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u63 Z2824 63),(R (R (R Z7255 u18 18) u82 82) u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3726⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z4154,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R u88 Z1165 88),(R Z5255 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2108,Z6565,Z2108,Z2108⟩,⟨Z3099,Z7708,Z3099,Z3099⟩⟩,⟨⟨(R u88 Z393 88),Z4534,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1395,(R Z5536 u90 90),Z1395,Z1395⟩,⟨Z2342,(R Z6977 u108 108),Z2342,Z2342⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z645 79),(R Z4821 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1628 u24 24),Z5722,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2597 49),(R (R Z7184 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3542⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5114 u90 90),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1917,(R Z6012 u108 108),Z1917,Z1917⟩,⟨(R u88 Z2903 88),(R (R (R Z7283 u18 18) u82 82) u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3863,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z940,(R Z5158 u106 106),Z940,Z940⟩,⟨(R u40 Z1939 40),(R (R Z6174 u18 18) u82 82),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2978,Z7485,Z2978,Z2978⟩⟩,⟨⟨Z247,(R Z4314 u90 90),Z247,Z247⟩,⟨Z1280,(R (R Z5295 u84 84) u106 106),Z1280,Z1280⟩,⟨Z2147,(R Z6712 u118 118),Z2147,Z2147⟩,⟨(R u127 Z3151 127),Z7765,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z476,Z4684,Z476,Z476⟩,⟨Z1471,(R (R Z5570 u90 90) u106 106),Z1471,Z1471⟩,⟨Z2367,Z7031,Z2367,Z2367⟩,(R u127 Z3292 127)⟩,⟨⟨Z702,Z4854,Z702,Z702⟩,⟨(R Z1734 u36 36),(R Z5789 u106 106),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u100 Z2679 100),(R (R Z7223 u18 18) u82 82),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3927,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z995 u24 24),Z5181,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1977,(R (R (R Z6216 u18 18) u82 82) u108 108),Z1977,Z1977⟩,⟨Z3018,(R Z7650 u118 118),Z3018,Z3018⟩⟩,⟨⟨Z288,(R Z4398 u90 90),Z288,Z288⟩,⟨(R Z1309 u18 18),Z5451,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2193,(R (R Z6763 u18 18) u82 82),Z2193,Z2193⟩,Z3201⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4765,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1506,Z5617,Z1506,Z1506⟩,⟨(R u49 Z2510 49),(R (R (R Z7051 u18 18) u82 82) u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3352⟩,⟨⟨Z720,(R Z4884 u106 106),Z720,Z720⟩,⟨(R u100 Z1798 100),(R Z5818 u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2745 113),(R (R Z7240 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4028,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z5232 u84 84) u90 90),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u48 (R u40 Z2039 40) 48),Z6312,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨Z3068,Z7682,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z343 79),Z4470,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1369,(R (R Z5514 u90 90) u106 106),Z1369,Z1369⟩,⟨Z2295,(R (R Z6909 u18 18) u82 82),Z2295,Z2295⟩,(R u63 Z3232 63)⟩,⟨⟨(R u76 Z612 76),Z4804,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u86 Z1546 86),Z5661,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2540 113),(R Z7163 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3460⟩,⟨⟨(R u79 Z748 79),(R Z5070 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1885,(R Z5851 u106 106),Z1885,Z1885⟩,⟨(R u127 Z2840 127),(R (R Z7262 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3737⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4170,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5260 u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2128,Z6588,Z2128,Z2128⟩,⟨Z3110,Z7722,Z3110,Z3110⟩⟩,⟨⟨(R u1 Z415 1),(R Z4593 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1401,(R Z5541 u90 90),Z1401,Z1401⟩,⟨Z2347,Z6981,Z2347,Z2347⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z656 79),Z4826,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u88 Z1643 88),Z5726,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2622 113),(R (R Z7189 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3569⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5127,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1922,(R (R Z6036 u18 18) u82 82),Z1922,Z1922⟩,⟨(R u49 Z2921 49),(R (R Z7287 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3816,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,Z5136,Z811,Z811⟩,⟨(R u40 Z1928 40),Z6080,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u113 Z2947 113),Z7294,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4198 u84 84) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5277 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2135,(R Z6624 u118 118),Z2135,Z2135⟩,⟨(R Z3120 u108 108),Z7729,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z434 65),Z4638,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1412,(R Z5556 u90 90),Z1412,Z1412⟩,⟨(R u48 Z2352 48),Z6997,(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u63 Z3265 63)⟩,⟨⟨Z669,Z4835,Z669,Z669⟩,⟨Z1659,(R Z5733 u106 106),Z1659,Z1659⟩,⟨(R u113 Z2634 113),(R (R (R Z7197 u18 18) u82 82) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z964 u84 84),Z5164,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1944,(R (R Z6188 u18 18) u82 82),Z1944,Z1944⟩,⟨Z2986,Z7634,Z2986,Z2986⟩⟩,⟨⟨(R Z271 u22 22),(R Z4342 u106 106),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1287,(R Z5302 u84 84),Z1287,Z1287⟩,⟨Z2152,(R (R Z6748 u18 18) u82 82),Z2152,Z2152⟩,⟨(R u127 Z3163 127),(R Z7836 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z481 u12 12),Z4722,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1491,(R Z5579 u90 90),Z1491,Z1491⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R Z7038 u18 18) u82 82),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,(R Z3316 u112 112)⟩,⟨⟨Z708,(R Z4869 u106 106),Z708,Z708⟩,⟨(R u100 Z1751 100),(R Z5797 u106 106),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u100 Z2690 100),(R (R Z7228 u18 18) u82 82),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3639⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z3993 u90 90),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1048 u22 22),Z5191,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2019,(R (R (R Z6228 u18 18) u82 82) u118 118),Z2019,Z2019⟩,⟨(R u63 Z3036 63),Z7663,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4416 u90 90),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R Z1314 u18 18),Z5478,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2229,Z6835,Z2229,Z2229⟩,Z3213⟩,⟨⟨(R u79 Z551 79),(R Z4772 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1516,(R Z5632 u106 106),Z1516,Z1516⟩,⟨(R u49 Z2524 49),(R Z7113 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3378⟩,⟨⟨(R u15 Z727 15),Z4892,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1847 100),Z5826,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2775 u22 22),(R (R (R Z7246 u18 18) u82 82) u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3706⟩⟩,⟨⟨⟨Z141,Z4046,Z141,Z141⟩,⟨(R Z1153 u24 24),(R Z5239 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z6476 u108 108),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨Z3091,Z7689,Z3091,Z3091⟩⟩,⟨⟨(R u40 Z357 40),Z4494,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1382,(R Z5526 u90 90),Z1382,Z1382⟩,⟨(R Z2319 u47 47),(R (R (R Z6915 u18 18) u82 82) u118 118),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R Z4813 u90 90),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5692 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),(R (R Z7176 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3510⟩,⟨⟨(R u79 Z753 79),(R Z5103 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1901,Z5868,Z1901,Z1901⟩,⟨(R u127 Z2850 127),(R (R Z7269 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3843,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5141 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1932,(R (R Z6104 u18 18) u82 82),Z1932,Z1932⟩,⟨(R u113 Z2956 113),Z7352,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4218 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1236,(R Z5283 u84 84),Z1236,Z1236⟩,⟨Z2140,(R Z6668 u118 118),Z2140,Z2140⟩,⟨Z3124,(R Z7754 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z446 65),(R Z4650 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1439 76),(R Z5560 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u48 Z2359 48),Z7012,(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u63 Z3269 63)⟩,⟨⟨Z690,(R Z4842 u106 106),Z690,Z690⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5740,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2647,(R (R Z7215 u18 18) u82 82),Z2647,Z2647⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,Z5171,Z969,Z969⟩,⟨Z1968,(R (R Z6196 u18 18) u82 82),Z1968,Z1968⟩,⟨Z3002,Z7640,Z3002,Z3002⟩⟩,⟨⟨(R u86 Z276 86),Z4362,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1294,(R Z5311 u84 84),Z1294,Z1294⟩,⟨Z2156,(R (R Z6754 u18 18) u82 82),Z2156,Z2156⟩,⟨Z3175,(R (R Z7846 u108 108) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R Z485 u12 12),(R Z4754 u90 90),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1496,(R Z5586 u90 90),Z1496,Z1496⟩,⟨(R (R Z2400 u106 106) u112 112),(R (R Z7043 u18 18) u82 82),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3320⟩,⟨⟨Z713,(R Z4876 u106 106),Z713,Z713⟩,⟨Z1783,Z5804,Z1783,Z1783⟩,⟨(R u49 Z2706 49),(R (R (R Z7233 u18 18) u82 82) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4002,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1057 86),(R (R Z5222 u84 84) u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2027 u104 104),Z6264,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3050 127),(R Z7673 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4434,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1356,(R Z5491 u106 106),Z1356,Z1356⟩,⟨(R Z2240 u108 108),Z6900,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3222⟩,⟨⟨(R u76 Z593 76),(R (R Z4777 u84 84) u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1530,Z5650,Z1530,Z1530⟩,⟨(R u113 Z2529 113),Z7131,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3417⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4901,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),(R Z5838 u106 106),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R Z2779 u22 22),(R (R (R Z7252 u18 18) u82 82) u108 108),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3718⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4138,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u88 Z1159 88),(R Z5245 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2095,(R Z6552 u108 108),Z2095,Z2095⟩,⟨Z3095,Z7696,Z3095,Z3095⟩⟩,⟨⟨(R Z374 u24 24),Z4522,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1392,(R Z5533 u90 90),Z1392,Z1392⟩,⟨Z2329,Z6973,Z2329,Z2329⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z621 15),(R Z4818 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5707,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2575 113),(R (R Z7180 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3525⟩,⟨⟨Z758,(R Z5109 u90 90),Z758,Z758⟩,⟨Z1911,(R (R Z5964 u18 18) u82 82),Z1911,Z1911⟩,⟨(R u40 Z2862 40),(R (R Z7279 u18 18) u82 82),(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z922,Z5146,Z922,Z922⟩,⟨(R u40 Z1936 40),Z6168,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2966,Z7433,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z238 65),(R Z4242 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1273,(R Z5289 u84 84),Z1273,Z1273⟩,⟨Z2144,(R Z6688 u108 108),Z2144,Z2144⟩,⟨(R u63 Z3128 63),(R (R Z7761 u108 108) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4664 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1464,(R (R Z5566 u90 90) u106 106),Z1464,Z1464⟩,⟨(R u48 Z2363 48),(R Z7028 u108 108),(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R u63 Z3273 63)⟩,⟨⟨Z695,Z4851,Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5750,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2671 u36 36),(R (R Z7219 u18 18) u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3884,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z990,(R Z5176 u106 106),Z990,Z990⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z6210 u18 18) u82 82),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R (R Z3015 u90 90) u106 106),Z7646,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z284,(R Z4378 u90 90),Z284,Z284⟩,⟨Z1301,(R Z5428 u90 90),Z1301,Z1301⟩,⟨Z2162,(R (R Z6760 u18 18) u82 82),Z2162,Z2162⟩,⟨Z3195,(R Z7852 u118 118),Z3195,Z3195⟩⟩,⟨⟨Z512,Z4760,Z512,Z512⟩,⟨Z1501,(R Z5601 u106 106),Z1501,Z1501⟩,⟨(R u48 (R u40 Z2465 40) 48),(R (R (R Z7048 u18 18) u82 82) u108 108),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,Z3326⟩,⟨⟨Z717,Z4881,Z717,Z717⟩,⟨(R Z1789 u36 36),Z5814,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2739 113),(R (R Z7237 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4022 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1075,(R (R Z5227 u84 84) u90 90),Z1075,Z1075⟩,⟨(R u40 Z2033 40),Z6284,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u127 Z3061 127),(R Z7678 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4458,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1363,(R Z5509 u90 90),Z1363,Z1363⟩,⟨(R u48 Z2248 48),(R (R Z6906 u18 18) u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3227 u118 118)⟩,⟨⟨(R u76 Z603 76),(R Z4782 u84 84),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u86 Z1540 86),Z5657,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2534 113),(R Z7158 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3452⟩,⟨⟨(R u79 Z745 79),(R Z5062 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R Z5845 u106 106),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u63 Z2826 63),(R (R Z7256 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3729⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4158,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1167,(R Z5256 u84 84),Z1167,Z1167⟩,⟨Z2121,Z6568,Z2121,Z2121⟩,⟨Z3101,(R Z7710 u118 118),Z3101,Z3101⟩⟩,⟨⟨(R Z401 u104 104),Z4542,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1396,(R Z5537 u90 90),Z1396,Z1396⟩,⟨Z2343,Z6978,Z2343,Z2343⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z646 79),(R Z4823 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1629,Z5723,Z1629,Z1629⟩,⟨(R u49 Z2598 49),(R (R Z7185 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3553⟩,⟨⟨(R u15 Z766 15),Z5115,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1918,Z6014,Z1918,Z1918⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R (R Z7284 u18 18) u82 82) u108 108),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z941,Z5159,Z941,Z941⟩,⟨(R u40 Z1940 40),(R (R Z6176 u18 18) u82 82),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2980,Z7567,Z2980,Z2980⟩⟩,⟨⟨Z249,Z4318,Z249,Z249⟩,⟨(R Z1282 u90 90),(R (R Z5296 u84 84) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2148,(R (R Z6714 u18 18) u82 82),Z2148,Z2148⟩,⟨(R u127 Z3152 127),(R Z7768 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z477,Z4686,Z477,Z477⟩,⟨Z1479,(R (R Z5571 u90 90) u106 106),Z1479,Z1479⟩,⟨Z2382,(R Z7032 u118 118),Z2382,Z2382⟩,(R u127 Z3294 127)⟩,⟨⟨Z703,Z4856,Z703,Z703⟩,⟨(R Z1735 u36 36),Z5790,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u100 Z2681 100),(R (R Z7224 u18 18) u82 82),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3939,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z996 u18 18) u24 24),Z5184,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u40 Z1978 40),(R (R Z6218 u18 18) u82 82),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z3019 63),Z7651,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u86 Z289 86),(R Z4409 u90 90),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R Z1310 u18 18),Z5452,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R Z2210 u47 47),Z6778,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3202⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4767,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1507,(R Z5618 u106 106),Z1507,Z1507⟩,⟨(R u49 Z2514 49),(R (R Z7052 u18 18) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3355⟩,⟨⟨Z721,(R Z4886 u106 106),Z721,Z721⟩,⟨(R u100 Z1799 100),(R Z5820 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2750 u118 118),(R (R Z7242 u18 18) u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4030,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R Z5233 u84 84) u90 90),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨(R u40 Z2040 40),(R Z6332 u108 108),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3071,(R Z7683 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z344 79),Z4478,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1370,(R Z5518 u90 90),Z1370,Z1370⟩,⟨Z2300,(R (R Z6911 u18 18) u82 82),Z2300,Z2300⟩,(R u63 Z3233 63)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4805,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R Z1549 u90 90),Z5662,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2542 49),(R Z7166 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3463⟩,⟨⟨(R u79 Z749 79),(R Z5071 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1894,(R Z5852 u106 106),Z1894,Z1894⟩,⟨(R u127 Z2841 127),(R (R (R Z7263 u18 18) u82 82) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3739⟩⟩,⟨⟨⟨Z194,Z4178,Z194,Z194⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5261 u84 84) u106 106),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2130 u106 106),Z6600,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3112,(R Z7723 u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u1 Z420 1),(R Z4594 u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1403,(R Z5551 u90 90),Z1403,Z1403⟩,⟨Z2348,(R Z6987 u108 108),Z2348,Z2348⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z657 79),Z4827,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u88 Z1646 88),Z5729,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2623 113),(R (R Z7190 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3572⟩,⟨⟨(R u79 Z786 79),Z5129,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1923,Z6040,Z1923,Z1923⟩,⟨(R u49 Z2932 49),(R (R Z7289 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3817,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5137,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1929,(R Z6084 u108 108),Z1929,Z1929⟩,⟨(R u113 Z2952 113),Z7331,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4202 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1228 88),(R (R Z5278 u84 84) u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2137,Z6628,Z2137,Z2137⟩,⟨(R Z3121 u108 108),Z7731,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z437 65),Z4642,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u76 Z1426 76),(R Z5557 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2354,(R Z6999 u118 118),Z2354,Z2354⟩,(R u63 Z3266 63)⟩,⟨⟨Z671,Z4836,Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5735 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),(R (R Z7199 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z965 u84 84),(R Z5165 u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1955,(R (R Z6190 u18 18) u82 82),Z1955,Z1955⟩,⟨Z2989,Z7637,Z2989,Z2989⟩⟩,⟨⟨(R Z272 u22 22),Z4346,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1289,(R Z5304 u84 84),Z1289,Z1289⟩,⟨Z2153,(R (R Z6751 u18 18) u82 82),Z2153,Z2153⟩,⟨(R u127 Z3164 127),Z7839,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z482 u12 12),Z4726,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1492,(R Z5580 u90 90),Z1492,Z1492⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R Z7040 u18 18) u82 82),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3317⟩,⟨⟨Z709,Z4870,Z709,Z709⟩,⟨(R Z1763 u106 106),(R Z5799 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2695 u84 84),(R (R Z7229 u18 18) u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3641⟩⟩,⟨⟨⟨Z88,(R Z3994 u90 90),Z88,Z88⟩,⟨(R u86 Z1051 86),Z5192,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2022,(R (R Z6230 u18 18) u82 82),Z2022,Z2022⟩,⟨(R u63 Z3037 63),Z7664,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z295,(R Z4418 u90 90),Z295,Z295⟩,⟨Z1341,(R Z5481 u106 106),Z1341,Z1341⟩,⟨(R Z2236 u108 108),Z6873,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3215⟩,⟨⟨(R u79 Z555 79),(R Z4773 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1519,(R Z5635 u106 106),Z1519,Z1519⟩,⟨(R u113 Z2525 113),Z7117,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3380⟩,⟨⟨(R u15 Z731 15),Z4895,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1848 100),Z5829,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2776 u22 22),(R (R Z7247 u18 18) u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3708⟩⟩,⟨⟨⟨Z147,(R Z4122 u84 84),Z147,Z147⟩,⟨(R Z1154 u24 24),(R (R Z5240 u84 84) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2083,Z6536,Z2083,Z2083⟩,⟨Z3092,Z7691,Z3092,Z3092⟩⟩,⟨⟨Z364,Z4502,Z364,Z364⟩,⟨Z1388,(R Z5529 u90 90),Z1388,Z1388⟩,⟨Z2326,(R (R Z6916 u18 18) u82 82),Z2326,Z2326⟩,(R u127 Z3248 127)⟩,⟨⟨Z618,(R Z4814 u90 90),Z618,Z618⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5693,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2549 49),(R (R Z7177 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3517⟩,⟨⟨(R u79 Z754 79),(R Z5104 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1905,Z5872,Z1905,Z1905⟩,⟨(R u127 Z2852 127),(R (R (R Z7270 u18 18) u82 82) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3847,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5142,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1933,Z6132,Z1933,Z1933⟩,⟨(R u113 Z2958 113),Z7394,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4222 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1238,(R Z5284 u84 84),Z1238,Z1238⟩,⟨Z2141,Z6672,Z2141,Z2141⟩,⟨(R u63 Z3125 63),Z7755,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4652 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5563 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u48 Z2360 48),(R Z7014 u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z691,Z4844,Z691,Z691⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5741,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2665,(R (R Z7216 u18 18) u82 82),Z2665,Z2665⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z978,(R Z5172 u106 106),Z978,Z978⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z6200 u18 18) u82 82),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R Z3012 u106 106),(R Z7641 u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u86 Z281 86),Z4366,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1295,(R Z5312 u84 84),Z1295,Z1295⟩,⟨Z2157,(R (R Z6755 u18 18) u82 82),Z2157,Z2157⟩,⟨Z3177,(R (R Z7848 u108 108) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u76 Z486 76),Z4756,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1497,Z5595,Z1497,Z1497⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7044 u18 18) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3321⟩,⟨⟨Z714,Z4877,Z714,Z714⟩,⟨(R Z1786 u36 36),Z5805,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2707 49),(R (R Z7234 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4006,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1058 86),(R (R Z5223 u84 84) u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2028 u104 104),Z6272,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3051 127),Z7674,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4438,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1357,(R Z5492 u106 106),Z1357,Z1357⟩,⟨Z2241,(R (R Z6901 u18 18) u82 82),Z2241,Z2241⟩,(R Z3224 u118 118)⟩,⟨⟨(R u76 Z594 76),(R Z4778 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u86 Z1534 86),Z5654,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2530 113),(R Z7132 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3418⟩,⟨⟨(R u79 Z742 79),Z4902,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R Z5840 u106 106),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨Z2806,(R (R Z7253 u18 18) u82 82),Z2806,Z2806⟩,Z3719⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4142,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u88 Z1161 88),(R Z5247 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2096,Z6556,Z2096,Z2096⟩,⟨Z3096,Z7701,Z3096,Z3096⟩⟩,⟨⟨(R u88 Z382 88),(R Z4526 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1393,(R Z5534 u90 90),Z1393,Z1393⟩,⟨Z2330,Z6974,Z2330,Z2330⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z622 15),(R (R Z4819 u90 90) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1606,Z5717,Z1606,Z1606⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z7182 u18 18) u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3536⟩,⟨⟨(R u15 Z760 15),(R Z5112 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1912,Z6000,Z1912,Z1912⟩,⟨(R u40 Z2871 40),(R (R Z7280 u18 18) u82 82),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z923,Z5147,Z923,Z923⟩,⟨(R u40 Z1937 40),(R (R Z6170 u18 18) u82 82),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2976,Z7440,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z239 65),(R Z4246 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1274,(R Z5290 u84 84),Z1274,Z1274⟩,⟨Z2145,(R Z6696 u118 118),Z2145,Z2145⟩,⟨(R u63 Z3138 63),(R Z7762 u108 108),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z455,(R Z4666 u106 106),Z455,Z455⟩,⟨Z1465,(R (R Z5567 u90 90) u106 106),Z1465,Z1465⟩,⟨(R u48 Z2364 48),(R (R Z7029 u108 108) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z696,(R Z4852 u106 106),Z696,Z696⟩,⟨Z1712,Z5751,Z1712,Z1712⟩,⟨(R Z2673 u36 36),(R (R Z7221 u18 18) u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z991 u18 18) u24 24),(R Z5177 u106 106),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R Z1975 u118 118),(R (R Z6212 u18 18) u82 82),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7647 u108 108),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4386 u90 90),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1304,(R Z5429 u90 90),Z1304,Z1304⟩,⟨Z2189,(R (R Z6761 u18 18) u82 82),Z2189,Z2189⟩,Z3198⟩,⟨⟨(R u15 Z524 15),(R Z4761 u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1503,Z5605,Z1503,Z1503⟩,⟨(R u48 (R u40 Z2471 40) 48),(R (R Z7049 u18 18) u82 82),(R u48 (R u40 Z2471 40) 48),(R u48 (R u40 Z2471 40) 48)⟩,Z3327⟩,⟨⟨Z718,Z4882,Z718,Z718⟩,⟨(R u100 Z1796 100),Z5816,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2743 113),(R (R Z7238 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4024 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R (R Z5228 u84 84) u90 90) u106 106),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u40 Z2034 40),(R Z6288 u118 118),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u127 Z3062 127),(R (R Z7680 u108 108) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4462,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1364,(R Z5510 u90 90),Z1364,Z1364⟩,⟨(R u48 Z2254 48),(R (R Z6907 u18 18) u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z3228 u118 118)⟩,⟨⟨(R u76 Z605 76),(R Z4783 u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u86 Z1541 86),Z5658,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2537 113),Z7159,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3456⟩,⟨⟨(R u79 Z746 79),(R Z5064 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R Z5846 u106 106),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u127 Z2834 127),(R (R Z7257 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3733⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),(R Z4162 u106 106),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1174,(R Z5257 u84 84),Z1174,Z1174⟩,⟨Z2122,Z6580,Z2122,Z2122⟩,⟨Z3106,(R Z7718 u108 108),Z3106,Z3106⟩⟩,⟨⟨Z406,Z4546,Z406,Z406⟩,⟨Z1398,(R Z5539 u90 90),Z1398,Z1398⟩,⟨Z2344,Z6979,Z2344,Z2344⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z647 79),(R Z4824 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1630 u24 24),Z5724,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2610 49),(R (R (R Z7186 u18 18) u82 82) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3563⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5120 u106 106),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1919,Z6016,Z1919,Z1919⟩,⟨Z2912,(R (R (R (R Z7285 u18 18) u82 82) u108 108) u118 118),Z2912,Z2912⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,Z5160,Z943,Z943⟩,⟨Z1941,(R (R Z6182 u18 18) u82 82),Z1941,Z1941⟩,⟨Z2981,Z7577,Z2981,Z2981⟩⟩,⟨⟨Z258,Z4322,Z258,Z258⟩,⟨(R Z1283 u90 90),(R (R Z5297 u84 84) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2149,Z6719,Z2149,Z2149⟩,⟨(R u127 Z3153 127),(R (R Z7810 u108 108) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z478,Z4688,Z478,Z478⟩,⟨Z1480,(R Z5574 u90 90),Z1480,Z1480⟩,⟨Z2383,Z7033,Z2383,Z2383⟩,(R u127 Z3295 127)⟩,⟨⟨Z704,Z4857,Z704,Z704⟩,⟨(R Z1736 u36 36),Z5793,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2684,(R (R (R Z7225 u18 18) u82 82) u118 118),Z2684,Z2684⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3978,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,Z5185,Z1023,Z1023⟩,⟨(R Z2003 u47 47),(R (R Z6220 u18 18) u82 82),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u63 Z3023 63),Z7656,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4410 u90 90),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1311,(R Z5457 u106 106),Z1311,Z1311⟩,⟨(R Z2211 u47 47),Z6819,(R Z2211 u47 47),(R Z2211 u47 47)⟩,Z3203⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4769 u84 84),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1510,Z5622,Z1510,Z1510⟩,⟨(R u49 Z2515 49),Z7064,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3357⟩,⟨⟨Z722,(R Z4887 u106 106),Z722,Z722⟩,⟨(R u100 Z1800 100),(R Z5821 u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2755,(R (R (R Z7243 u18 18) u82 82) u108 108),Z2755,Z2755⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4032,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1129,(R (R Z5234 u84 84) u90 90),Z1129,Z1129⟩,⟨(R u48 (R u40 Z2044 40) 48),Z6412,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨Z3085,Z7684,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z346 79),Z4482,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1371,(R Z5519 u90 90),Z1371,Z1371⟩,⟨(R Z2316 u47 47),(R (R (R Z6912 u18 18) u82 82) u108 108),(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R u63 Z3237 63)⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4806 u106 106),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5688 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2543 49),Z7169,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3465⟩,⟨⟨(R u79 Z750 79),(R Z5072 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1896,Z5856,Z1896,Z1896⟩,⟨(R u127 Z2846 127),(R (R Z7264 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4182,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5265 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2131 u106 106),Z6608,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3115,(R Z7724 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z421 1),Z4602,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1405,(R (R Z5552 u90 90) u106 106),Z1405,Z1405⟩,⟨(R u48 Z2349 48),Z6988,(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z658 79),Z4829,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u88 Z1649 88),Z5730,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2624 113),(R (R Z7191 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3575⟩,⟨⟨(R u79 Z787 79),(R Z5131 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1924,Z6064,Z1924,Z1924⟩,⟨(R u113 Z2940 113),(R (R (R Z7290 u18 18) u82 82) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3811⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33788 ok33788)
